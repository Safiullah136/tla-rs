//! Source-produced closed certificates. Raw CF replay is independent of the
//! model path; the concrete callsite proves equality before sealing a certificate.
use vstd::prelude::*;
use crate::protocol::TiKV::{model as m, safety};
use super::storage::{self, Physical, Modify};
use super::ghost_log::{self as log, Entry, Outcome, Reply, Request};

verus! {

pub enum Origin { Command { request: Request }, Client { input: Entry } }

pub struct Closed {
    pub origin: Origin,
    pub before: m::State,
    pub after: m::State,
    pub physical_before: Physical,
    pub physical_after: Physical,
    pub staged: Seq<Modify>,
    pub applied: bool,
    pub read: Seq<m::Read>,
    pub evidence: Seq<(int,Outcome)>,
    pub reply: Option<Reply>,
    pub states: Seq<m::State>,
    pub actions: Seq<m::Action>,
}

pub open spec fn client_input(e: Entry) -> bool {
    matches!(e,Entry::Begin { .. } | Entry::Snapshot { .. } | Entry::ReserveCommit { .. }
        | Entry::Cancel { .. } | Entry::Bypass { .. })
}

pub open spec fn add_reads(s: m::State, reads: Seq<m::Read>) -> m::State
    decreases reads.len(),
{
    if reads.len() == 0 { s } else {
        let prior = add_reads(s,reads.drop_last());
        m::State { reads: prior.reads.insert(reads.last()), ..prior }
    }
}

pub proof fn add_reads_push(s: m::State, reads: Seq<m::Read>, observation: m::Read)
    ensures add_reads(s,reads.push(observation)) == (m::State {
        reads: add_reads(s,reads).reads.insert(observation), ..add_reads(s,reads) }),
{
    reveal_with_fuel(add_reads,1);
    assert(reads.push(observation).drop_last() =~= reads);
}

pub open spec fn add_evidence(s: m::State, evidence: Seq<(int,Outcome)>) -> m::State
    decreases evidence.len(),
{
    if evidence.len() == 0 { s } else {
        let prior = add_evidence(s,evidence.drop_last());
        let (txn,outcome) = evidence.last();
        match outcome {
            Outcome::Committed { timestamp } => m::State {
                commit_auth: prior.commit_auth.insert(txn,timestamp), ..prior },
            Outcome::RolledBack => m::State { abort_auth: prior.abort_auth.insert(txn), ..prior },
        }
    }
}

pub open spec fn raw_after(c: m::Config, step: Closed) -> m::State {
    let r = log::Replay { physical: step.physical_before, projected: step.before,
        pending: Seq::empty(), request: None, observed: step.physical_before,
        submitted: false, boundary: step.before, responses: Seq::empty() };
    let base = match step.origin {
        Origin::Client { input } => log::apply_entry(c,r,input).projected,
        Origin::Command { .. } => step.before,
    };
    let written = if step.applied { log::project_modifies(c,base,step.staged) } else { base };
    add_evidence(add_reads(written,step.read),step.evidence)
}

pub open spec fn valid(c: m::Config, step: Closed) -> bool {
    &&& match step.origin {
        Origin::Client { input } => client_input(input) && step.staged.len() == 0
            && !step.applied && step.read.len() == 0 && step.evidence.len() == 0 && step.reply.is_none(),
        Origin::Command { .. } => true,
    }
    &&& step.physical_after == if step.applied {
        storage::edits(step.physical_before,step.staged)
    } else { step.physical_before }
    &&& step.after == raw_after(c,step)
    &&& log::path(c,step.states,step.actions)
    &&& step.states[0] == step.before && step.states.last() == step.after
}

/// Internal sealing interface: callers supply a path they have just derived
/// from real source observations, never an unproved `Next` engine contract.
pub proof fn command(c: m::Config, request: Request, before: m::State,
    physical_before: Physical, staged: Seq<Modify>, applied: bool,
    read: Seq<m::Read>, evidence: Seq<(int,Outcome)>, reply: Option<Reply>,
    states: Seq<m::State>, actions: Seq<m::Action>) -> (out: Closed)
    requires log::path(c,states,actions), states[0] == before,
        states.last() == raw_after(c,Closed {
            origin: Origin::Command { request }, before, after: states.last(), physical_before,
            physical_after: if applied { storage::edits(physical_before,staged) } else { physical_before },
            staged, applied, read, evidence, reply, states, actions }),
    ensures valid(c,out), out.before == before, out.after == states.last(),
        out.physical_before == physical_before,
        out.physical_after == if applied { storage::edits(physical_before,staged) } else { physical_before },
        out.staged == staged, out.applied == applied, out.read == read,
        out.evidence == evidence, out.reply == reply,
        out.states == states, out.actions == actions,
        out.origin == (Origin::Command { request }),
{
    Closed { origin: Origin::Command { request }, before, after: states.last(), physical_before,
        physical_after: if applied { storage::edits(physical_before,staged) } else { physical_before },
        staged, applied, read, evidence, reply, states, actions }
}

pub proof fn stage_all(c: m::Config, history: Seq<Entry>, mods: Seq<Modify>) -> (out: Seq<Entry>)
    requires log::log_ok(c,history), log::replay(c,history).request.is_some(),
        !log::replay(c,history).submitted,
    ensures log::log_ok(c,out), history.is_prefix_of(out),
        log::replay(c,out) == (log::Replay {
            pending: log::replay(c,history).pending + mods, ..log::replay(c,history) }),
    decreases mods.len(),
{
    if mods.len() == 0 { history } else {
        let prefix = stage_all(c,history,mods.drop_last());
        let e = Entry::Stage { modification: mods.last() };
        log::append_entry(c,prefix,e);
        log::replay_push(c,prefix,e);
        assert((log::replay(c,history).pending+mods.drop_last()).push(mods.last())
            =~= log::replay(c,history).pending+mods);
        prefix.push(e)
    }
}

pub proof fn emit_reads(c: m::Config, history: Seq<Entry>, reads: Seq<m::Read>) -> (out: Seq<Entry>)
    requires log::log_ok(c,history),
    ensures log::log_ok(c,out), history.is_prefix_of(out),
        log::replay(c,out) == (log::Replay {
            projected: add_reads(log::replay(c,history).projected,reads), ..log::replay(c,history) }),
    decreases reads.len(),
{
    if reads.len() == 0 { history } else {
        let prefix = emit_reads(c,history,reads.drop_last());
        let e = Entry::Read { observation: reads.last() };
        log::append_entry(c,prefix,e); log::replay_push(c,prefix,e);
        prefix.push(e)
    }
}

pub proof fn emit_evidence(c: m::Config, history: Seq<Entry>, evidence: Seq<(int,Outcome)>) -> (out: Seq<Entry>)
    requires log::log_ok(c,history),
    ensures log::log_ok(c,out), history.is_prefix_of(out),
        log::replay(c,out).projected == add_evidence(log::replay(c,history).projected,evidence),
        log::replay(c,out) == (log::Replay {
            projected: add_evidence(log::replay(c,history).projected,evidence), ..log::replay(c,history) }),
    decreases evidence.len(),
{
    if evidence.len() == 0 { history } else {
        let prefix = emit_evidence(c,history,evidence.drop_last());
        let e = Entry::Evidence { txn: evidence.last().0, outcome: evidence.last().1 };
        log::append_entry(c,prefix,e); log::replay_push(c,prefix,e);
        prefix.push(e)
    }
}

proof fn prefix_transitive<T>(a: Seq<T>, b: Seq<T>, c: Seq<T>)
    requires a.is_prefix_of(b), b.is_prefix_of(c),
    ensures a.is_prefix_of(c),
{
    assert(a =~= c.subrange(0,a.len() as int)) by {
        assert forall|i: int| 0 <= i < a.len() implies a[i] == c[i] by {
            assert(a[i] == b[i]);
            assert(b[i] == c[i]);
        }
    }
}

/// Emit the canonical linearization segment without ever applying the model in
/// its raw replay. Reply loss is represented by None, not by undoing application.
pub proof fn append_closed(c: m::Config, history: Seq<Entry>, step: Closed) -> (out: Seq<Entry>)
    requires valid(c,step), log::log_ok(c,history),
        log::replay(c,history).request.is_none(), log::replay(c,history).pending.len() == 0,
        !log::replay(c,history).submitted,
        log::replay(c,history).boundary == step.before,
        log::replay(c,history).projected == step.before,
        log::replay(c,history).physical == step.physical_before,
    ensures log::log_ok(c,out), history.is_prefix_of(out),
        log::replay(c,out).boundary == step.after,
        log::replay(c,out).projected == step.after,
        log::replay(c,out).physical == step.physical_after,
        log::replay(c,out).request.is_none(), log::replay(c,out).pending.len() == 0,
        !log::replay(c,out).submitted,
{
    let mut entries = history;
    match step.origin {
        Origin::Client { input } => {
            log::append_entry(c,entries,input);
            log::replay_push(c,entries,input);
            entries = entries.push(input);
        },
        Origin::Command { request } => {
            let open = Entry::Open { request, observed: step.physical_before };
            log::append_entry(c,entries,open);
            log::replay_push(c,entries,open);
            entries = entries.push(open);
            let opened = entries;
            entries = stage_all(c,entries,step.staged);
            prefix_transitive(history,opened,entries);
            if step.applied {
                log::append_entry(c,entries,Entry::Submit);
                log::replay_push(c,entries,Entry::Submit);
                entries = entries.push(Entry::Submit);
                log::append_entry(c,entries,Entry::Applied);
                log::replay_push(c,entries,Entry::Applied);
                entries = entries.push(Entry::Applied);
            } else {
                log::append_entry(c,entries,Entry::Discarded);
                log::replay_push(c,entries,Entry::Discarded);
                entries = entries.push(Entry::Discarded);
            }
            assert(history.is_prefix_of(entries));
            let before_reads = entries;
            entries = emit_reads(c,entries,step.read);
            prefix_transitive(history,before_reads,entries);
            let before_evidence = entries;
            entries = emit_evidence(c,entries,step.evidence);
            prefix_transitive(history,before_evidence,entries);
            if let Some(reply) = step.reply {
                let e = Entry::Respond { reply };
                log::append_entry(c,entries,e); log::replay_push(c,entries,e); entries = entries.push(e);
            }
        },
    }
    assert(log::replay(c,entries).projected == raw_after(c,step));
    let close = Entry::Close { states: step.states, actions: step.actions };
    log::append_entry(c,entries,close);
    log::replay_push(c,entries,close);
    entries.push(close)
}

pub open spec fn linked(c: m::Config, steps: Seq<Closed>) -> bool {
    forall|i: int| #![trigger steps[i]] 0 <= i < steps.len() ==> valid(c,steps[i])
        && steps[i].before == (if i == 0 { m::initial() } else { steps[i-1].after })
        && steps[i].physical_before == (if i == 0 { storage::empty() } else { steps[i-1].physical_after })
}

/// Parameterized implementation safety: all source-certified, applied prefixes
/// have the independent model's atomicity/conflict/snapshot invariants.
pub proof fn implementation_safety(c: m::Config, steps: Seq<Closed>, i: int)
    requires m::config_ok(c), linked(c,steps), 0 <= i < steps.len(),
    ensures m::inv(c,steps[i].after), m::snapshot_safe(c,steps[i].after),
    decreases i,
{
    assert(valid(c,steps[i]));
    assert(log::path(c,steps[i].states,steps[i].actions));
    assert(steps[i].states.len() > 0);
    if i == 0 { safety::init_safe(c); }
    else { implementation_safety(c,steps,i-1); }
    assert(m::inv(c,steps[i].before));
    assert(steps[i].states[0] == steps[i].before);
    log::path_safe(c,steps[i].states,steps[i].actions,steps[i].states.len() as int - 1);
}

pub proof fn lost_reply_keeps_application(c: m::Config, step: Closed)
    requires valid(c,step),
    ensures valid(c,Closed { reply: None, ..step }),
        raw_after(c,Closed { reply: None, ..step }) == step.after,
{}

pub proof fn discarded_is_not_a_commit(c: m::Config, step: Closed)
    requires valid(c,step), step.origin is Command, !step.applied,
        step.read.len() == 0, step.evidence.len() == 0,
    ensures step.physical_after == step.physical_before, step.after == step.before,
{}

} // verus!
