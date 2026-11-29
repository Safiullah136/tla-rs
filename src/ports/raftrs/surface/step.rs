//! [A19] The step template of the raft-rs port: the one contract every complete operation of a node carries, the
//! paper's "core contract for a code step" (`Reflex/Figure/framework-template.tex` (b)). A reviewer reads it here
//! once instead of in every signature: a method wrapped in `step_contract!` requires the node's invariant `wf()` and
//! ensures it again with the ghost log grown (`log_grows`, `H ⪯ H'`). `wf()` (`raw_node.rs`) is `StepInv`: `Raft::inv`
//! (`couple.rs`: StateMatch as `coupled`, LogLegal as `log_inv` with `fully_closed`, IOMatch for the outputs still in
//! the node as `wire_ok`, `read_outs_ok`, `certs_ok`), IOMatch over the node's lifetime (`bindings.rs`: `sent_ok`,
//! `recvd_ok`), and the node's own bounds. The methods it wraps: `docs/ghost-log/raftrs/roadmap.md` §3 A19.
//! Port-owned.

/// [A19] The step template. Wrapped around a method written in ordinary Verus syntax, it puts the common clauses in
/// front of the method's own `requires` / `ensures`:
///
/// ```text
/// step_contract! {
///     pub fn propose(&mut self, ..) -> Result<()>
///         requires old(self).raft.index_headroom(),   // the method's own clauses
///     { .. }
/// }
/// ```
///
/// expands to
///
/// ```text
/// pub fn propose(&mut self, ..) -> Result<()>
///     requires old(self).wf(), old(self).raft.index_headroom(),
///     ensures self.wf(), log_grows(old(self).raft.log@@, self.raft.log@@),
///         grows(old(self).sent@@, self.sent@@), grows(old(self).recvd@@, self.recvd@@), // [A20-2]
///         self.recv_base@ == old(self).recv_base@, self.raft.c == old(self).raft.c,
///         self.raft.universe() == old(self).raft.universe(),
/// { .. }
/// ```
///
/// A token muncher: it walks the tokens after the parameter list, sorting them into the signature's tail, the
/// method's own preconditions and its own postconditions; the body is the last token tree. It adds clauses and
/// nothing else: the signature and the body pass through unchanged. In scope by `#[macro_use]` from `surface`
/// down (declared before `raw_node`): a `#[macro_export]` macro cannot be named by path in this crate.
macro_rules! step_contract {
    (@go $this:ident [$($head:tt)*] [$($pre:tt)*] [$($post:tt)*] $mode:ident { $($body:tt)* }) => {
        ::vstd::prelude::verus! {
            $($head)*
                requires
                    old($this).wf(),
                    $($pre)*
                ensures
                    $this.wf(),
                    $crate::protocol::Raft::ghost_log::log_grows(old($this).raft.log@@, $this.raft.log@@),
                    // [A20-2] the I/O records only grow; the node's identity and receive base stay
                    $crate::protocol::ghost_log_exec::grows(old($this).sent@@, $this.sent@@),
                    $crate::protocol::ghost_log_exec::grows(old($this).recvd@@, $this.recvd@@),
                    // [A26-1] and so does the application's record; its base stays
                    $crate::protocol::ghost_log_exec::grows(old($this).delivered@@, $this.delivered@@),
                    $this.deliver_base@ == old($this).deliver_base@,
                    // [A26-3] and the persistence record
                    $crate::protocol::ghost_log_exec::grows(old($this).stored@@, $this.stored@@),
                    // [A26-3b] and the host's reports
                    $crate::protocol::ghost_log_exec::grows(old($this).reported@@, $this.reported@@),
                    // [A26-4] and the application's requests
                    $crate::protocol::ghost_log_exec::grows(old($this).requested@@, $this.requested@@),
                    $this.recv_base@ == old($this).recv_base@,
                    $this.raft.c == old($this).raft.c,
                    $this.raft.universe() == old($this).raft.universe(),
                    $($post)*
            { $($body)* }
        }
    };
    (@go $this:ident [$($head:tt)*] [$($pre:tt)*] [$($post:tt)*] $mode:ident requires $($rest:tt)*) => {
        step_contract!(@go $this [$($head)*] [$($pre)*] [$($post)*] pre $($rest)*);
    };
    (@go $this:ident [$($head:tt)*] [$($pre:tt)*] [$($post:tt)*] $mode:ident ensures $($rest:tt)*) => {
        step_contract!(@go $this [$($head)*] [$($pre)*] [$($post)*] post $($rest)*);
    };
    (@go $this:ident [$($head:tt)*] [$($pre:tt)*] [$($post:tt)*] head $t:tt $($rest:tt)*) => {
        step_contract!(@go $this [$($head)* $t] [$($pre)*] [$($post)*] head $($rest)*);
    };
    (@go $this:ident [$($head:tt)*] [$($pre:tt)*] [$($post:tt)*] pre $t:tt $($rest:tt)*) => {
        step_contract!(@go $this [$($head)*] [$($pre)* $t] [$($post)*] pre $($rest)*);
    };
    (@go $this:ident [$($head:tt)*] [$($pre:tt)*] [$($post:tt)*] post $t:tt $($rest:tt)*) => {
        step_contract!(@go $this [$($head)*] [$($pre)*] [$($post)* $t] post $($rest)*);
    };
    ($(#[$m:meta])* $v:vis fn $name:ident (& mut $this:ident $($args:tt)*) $($rest:tt)*) => {
        step_contract!(@go $this [$(#[$m])* $v fn $name (&mut $this $($args)*)] [] [] head $($rest)*);
    };
}
