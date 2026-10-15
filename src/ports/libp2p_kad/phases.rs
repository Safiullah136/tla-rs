//! QueryInfo phase control from Behaviour::query_finished/query_timeout.
//! The public ID is retained across continuations; QueryPool allocates a fresh
//! internal generation. Bootstrap target generation is host-side best effort.
//! Closing a child through public finish follows the same outer transition as
//! exhaustion; it is NOT a certificate of normal closest-peer completion.
use vstd::prelude::*;
use super::correlation::{Allocator, Token, Kind};

verus! {
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stage {
    BootstrapStart, BootstrapRefresh { remaining: usize },
    Closest, GetRecord, GetProviders, PutDiscovery, PutStore,
    ProviderDiscovery, ProviderSend, Done,
}
pub open spec fn valid(stage: Stage) -> bool {
    match stage { Stage::BootstrapRefresh { remaining } => remaining < 256, _ => true }
}
pub open spec fn rank(stage: Stage) -> nat {
    match stage {
        Stage::BootstrapStart => 256,
        Stage::BootstrapRefresh { remaining } => remaining as nat + 1,
        Stage::PutDiscovery | Stage::ProviderDiscovery => 2,
        Stage::Done => 0,
        _ => 1,
    }
}
pub open spec fn kind(stage: Stage) -> Kind {
    match stage {
        Stage::BootstrapStart | Stage::BootstrapRefresh { .. } | Stage::Closest
        | Stage::PutDiscovery | Stage::ProviderDiscovery => Kind::FindNode,
        Stage::GetRecord => Kind::GetRecord,
        Stage::GetProviders => Kind::GetProviders,
        Stage::PutStore => Kind::PutRecord,
        Stage::ProviderSend => Kind::AddProvider,
        Stage::Done => Kind::Error,
    }
}
pub open spec fn advance(stage: Stage, timed_out: bool, refreshes: usize) -> Stage {
    match stage {
        Stage::BootstrapStart => if !timed_out && refreshes > 0 {
            Stage::BootstrapRefresh { remaining: (refreshes - 1) as usize }
        } else { Stage::Done },
        Stage::BootstrapRefresh { remaining } => if remaining > 0 {
            Stage::BootstrapRefresh { remaining: (remaining - 1) as usize }
        } else { Stage::Done },
        Stage::PutDiscovery => if timed_out { Stage::Done } else { Stage::PutStore },
        Stage::ProviderDiscovery => if timed_out { Stage::Done } else { Stage::ProviderSend },
        _ => Stage::Done,
    }
}
fn next_stage(stage: Stage, timed_out: bool, refreshes: usize) -> (next: Stage)
    requires valid(stage), stage != Stage::Done, refreshes < 256,
    ensures next == advance(stage, timed_out, refreshes), valid(next), rank(next) < rank(stage),
{
    match stage {
        Stage::BootstrapStart => if !timed_out && refreshes > 0 {
            Stage::BootstrapRefresh { remaining: refreshes - 1 }
        } else { Stage::Done },
        Stage::BootstrapRefresh { remaining } => if remaining > 0 {
            Stage::BootstrapRefresh { remaining: remaining - 1 }
        } else { Stage::Done },
        Stage::PutDiscovery => if timed_out { Stage::Done } else { Stage::PutStore },
        Stage::ProviderDiscovery => if timed_out { Stage::Done } else { Stage::ProviderSend },
        _ => Stage::Done,
    }
}

pub struct State { pub token: Token, pub stage: Stage }
pub enum Write { Token { token: Token }, Stage { stage: Stage } }
pub struct Segment { pub writes: Seq<Write>, pub timed_out: bool, pub refreshes: usize }
pub open spec fn apply(s: State, w: Write) -> State {
    match w { Write::Token { token } => State { token, ..s }, Write::Stage { stage } => State { stage, ..s } }
}
pub open spec fn writes(s: State, ws: Seq<Write>) -> State
    decreases ws.len(),
{
    if ws.len() == 0 { s } else { apply(writes(s, ws.drop_last()), ws.last()) }
}
pub open spec fn step(pre: State, post: State, timed_out: bool, refreshes: usize) -> bool {
    &&& valid(pre.stage) && valid(post.stage) && pre.stage != Stage::Done && refreshes < 256
    &&& post.stage == advance(pre.stage, timed_out, refreshes)
    &&& rank(post.stage) < rank(pre.stage)
    &&& post.token.query == pre.token.query
    &&& if post.stage == Stage::Done { post.token == pre.token }
        else { post.token.generation > pre.token.generation }
}
pub open spec fn replay(initial: State, log: Seq<Segment>) -> State
    decreases log.len(),
{
    if log.len() == 0 { initial } else { writes(replay(initial, log.drop_last()), log.last().writes) }
}
pub open spec fn log_wf(initial: State, log: Seq<Segment>) -> bool
    decreases log.len(),
{
    if log.len() == 0 { valid(initial.stage) } else {
        log_wf(initial, log.drop_last()) && step(replay(initial, log.drop_last()), replay(initial, log),
            log.last().timed_out, log.last().refreshes)
    }
}

pub struct Lifecycle {
    pub token: Token,
    pub stage: Stage,
    pub initial: Ghost<State>,
    pub log: Ghost<Seq<Segment>>,
}
impl Lifecycle {
    pub open spec fn state(&self) -> State { State { token: self.token, stage: self.stage } }
    pub open spec fn inv(&self) -> bool {
        valid(self.stage) && log_wf(self.initial@, self.log@) && replay(self.initial@, self.log@) == self.state()
    }
    pub fn new(pool: &mut Allocator, stage: Stage) -> (q: Self)
        requires old(pool).inv(), old(pool).next as int + 2 <= usize::MAX, valid(stage), stage != Stage::Done,
        ensures pool.inv(), q.inv(), q.stage == stage, q.log@.len() == 0,
            q.token.query == old(pool).next, q.token.generation == old(pool).next + 1,
            q.token.generation < pool.next,
    {
        let query = pool.allocate();
        let generation = pool.allocate();
        let token = Token { query, generation };
        Lifecycle { token, stage, initial: Ghost(State { token, stage }), log: Ghost(Seq::empty()) }
    }
    pub fn accepts(&self, token: Token) -> (yes: bool)
        ensures yes == (self.stage != Stage::Done && token == self.token),
    {
        !matches!(self.stage, Stage::Done) && token.query == self.token.query && token.generation == self.token.generation
    }
    /// A completed phase is removed or continued synchronously by Behaviour.
    /// `refreshes` is the source's <=255 generated target list, not route coverage.
    pub fn finish_phase(&mut self, pool: &mut Allocator, timed_out: bool, refreshes: usize) -> (continued: bool)
        requires old(self).inv(), old(self).stage != Stage::Done, old(pool).inv(), refreshes < 256,
            old(self).token.generation < old(pool).next,
            advance(old(self).stage, timed_out, refreshes) != Stage::Done ==> old(pool).next < usize::MAX,
        ensures self.inv(), pool.inv(), self.initial == old(self).initial,
            self.token.query == old(self).token.query,
            self.stage == advance(old(self).stage, timed_out, refreshes),
            rank(self.stage) < rank(old(self).stage),
            continued == (self.stage != Stage::Done),
            continued ==> self.token.generation > old(self).token.generation && self.token.generation < pool.next,
            !continued ==> self.token == old(self).token && pool.next == old(pool).next,
            self.log@.len() == old(self).log@.len() + 1,
            self.log@.take(old(self).log@.len() as int) == old(self).log@,
            !(self.stage != Stage::Done && self.token == old(self).token),
    {
        let ghost pre = self.state();
        let ghost before = self.log@;
        let ghost mut ws = Seq::<Write>::empty();
        let next = next_stage(self.stage, timed_out, refreshes);
        let continued = !matches!(next, Stage::Done);
        if continued {
            let generation = pool.allocate();
            self.token = Token { query: self.token.query, generation };
            proof { ws = ws.push(Write::Token { token: self.token }); }
        }
        self.stage = next;
        proof {
            ws = ws.push(Write::Stage { stage: next });
            reveal_with_fuel(writes, 3);
            assert(writes(pre, ws) == self.state());
            assert(step(pre, self.state(), timed_out, refreshes));
            let log = before.push(Segment { writes: ws, timed_out, refreshes });
            assert(log.drop_last() =~= before);
            self.log = Ghost(log);
            assert(self.log@.take(before.len() as int) =~= before);
        }
        continued
    }
}

/// Source phase control cannot spin forever between lookup/announcement/store
/// stages: each closure consumes the well-founded phase rank (<=256 initially).
pub proof fn theorem_phase_bound(initial: State, log: Seq<Segment>)
    requires log_wf(initial, log),
    ensures rank(replay(initial, log).stage) + log.len() <= rank(initial.stage),
        replay(initial, log).token.query == initial.token.query,
    decreases log.len(),
{
    if log.len() > 0 { theorem_phase_bound(initial, log.drop_last()); }
}

pub proof fn theorem_continuation_isolated(pre: State, post: State, timed_out: bool, refreshes: usize)
    requires step(pre, post, timed_out, refreshes),
    ensures !(post.stage != Stage::Done && pre.token == post.token),
        pre.token.query == post.token.query,
{
}
}
