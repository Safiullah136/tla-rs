"""[D5 probe] Test-only monitors for a timely tree (the original or the fork): every message an
operator built by `builder_rc` pulls is checked against the input frontier the operator was given
for this schedule (the frontier property: some stamp element is not passed), and every progress
message a worker receives is checked for its sequence number per (channel, source) (G2: FIFO, no
loss, no duplication). Violations are counted in `timely::monitor` and the first few printed.
Usage: probe_patch.py TIMELY_CRATE_DIR orig|fork"""
import sys
T, side = sys.argv[1], sys.argv[2]
def edit(path, old, new, count=1):
    s = open(path).read()
    assert s.count(old) == count, (path, old[:60], s.count(old))
    open(path, "w").write(s.replace(old, new))

open(T + "/src/monitor.rs", "w").write('''//! [D5 probe] test-only monitors (scripts/bench/timely/probe)
use std::cell::RefCell;
use std::collections::HashMap;
use std::sync::atomic::{AtomicUsize, Ordering};
/// messages checked against the frontier
pub static FRONTIER_CHECKED: AtomicUsize = AtomicUsize::new(0);
/// messages that arrived after the frontier passed every element of their stamp
pub static FRONTIER_VIOLATIONS: AtomicUsize = AtomicUsize::new(0);
/// progress messages checked for their sequence number
pub static SEQ_CHECKED: AtomicUsize = AtomicUsize::new(0);
/// progress messages out of sequence (lost, duplicated, reordered)
pub static SEQ_VIOLATIONS: AtomicUsize = AtomicUsize::new(0);
thread_local! { static LAST: RefCell<HashMap<(usize, usize), usize>> = RefCell::new(HashMap::new()); }
/// A progress message `counter` from `source` on `channel` (counters start at 0, step 1).
pub fn check_seq(channel: usize, source: usize, counter: usize) {
    SEQ_CHECKED.fetch_add(1, Ordering::Relaxed);
    LAST.with(|l| {
        let mut l = l.borrow_mut();
        let expected = l.get(&(channel, source)).map(|c| c + 1).unwrap_or(0);
        if counter != expected {
            if SEQ_VIOLATIONS.fetch_add(1, Ordering::Relaxed) < 5 {
                eprintln!("MONITOR G2: channel {} source {}: seq {} expected {}", channel, source, counter, expected);
            }
        }
        l.insert((channel, source), counter);
    });
}
/// A message pulled with stamp elements `ok` = some element not passed by the frontier.
pub fn check_frontier(ok: bool, what: &dyn Fn() -> String) {
    FRONTIER_CHECKED.fetch_add(1, Ordering::Relaxed);
    if !ok && FRONTIER_VIOLATIONS.fetch_add(1, Ordering::Relaxed) < 5 {
        eprintln!("MONITOR FRONTIER: {}", what());
    }
}
/// Resets the counters (between runs).
pub fn reset() {
    for c in [&FRONTIER_CHECKED, &FRONTIER_VIOLATIONS, &SEQ_CHECKED, &SEQ_VIOLATIONS] { c.store(0, Ordering::Relaxed); }
}
''')
edit(T + "/src/lib.rs", "pub mod worker;\n", "pub mod worker;\n/// [D5 probe] test-only monitors\npub mod monitor;\n")

# the frontier monitor: builder_rc snapshots the frontiers it hands the logic; the input handle checks
h = T + "/src/dataflow/operators/generic/handles.rs"
edit(h, "    staging: VecDeque<(InputCapability<T>, C)>,\n    staged: Vec<C>,\n}",
        "    staging: VecDeque<(InputCapability<T>, C)>,\n    staged: Vec<C>,\n    /// [D5 probe] the frontier snapshot of this schedule, and this input's index\n    pub(crate) monitor: Option<(Rc<RefCell<Vec<crate::progress::Antichain<T>>>>, usize)>,\n}")
edit(h, "        self.pull_counter.next_guarded().map(|(guard, bundle)| {\n",
        "        let monitor = &self.monitor;\n        self.pull_counter.next_guarded().map(|(guard, bundle)| {\n            if let Some((snap, i)) = monitor {\n                let stamp = guard.stamp();\n                if !stamp.is_empty() {\n                    let snap = snap.borrow();\n                    let ok = stamp.iter().any(|e| snap[*i].less_equal(e));\n                    crate::monitor::check_frontier(ok, &|| format!(\"input {} stamp {:?} frontier {:?}\", i, stamp, snap[*i]));\n                }\n            }\n")
edit(h, "        staging: Default::default(),\n        staged: Default::default(),\n    }", "        staging: Default::default(),\n        staged: Default::default(),\n        monitor: None,\n    }")
b = T + "/src/dataflow/operators/generic/builder_rc.rs"
edit(b, "    produced: Vec<Rc<RefCell<ChangeBatch<T>>>>,\n}\n\nimpl<'scope, T: Timestamp> OperatorBuilder<'scope, T> {",
        "    produced: Vec<Rc<RefCell<ChangeBatch<T>>>>,\n    /// [D5 probe] the frontiers handed to the logic this schedule\n    snap: Rc<RefCell<Vec<Antichain<T>>>>,\n}\n\nimpl<'scope, T: Timestamp> OperatorBuilder<'scope, T> {")
edit(b, "            produced: Vec::new(),\n        }", "            produced: Vec::new(),\n            snap: Rc::new(RefCell::new(Vec::new())),\n        }")
edit(b, "        new_input_handle(input, Rc::clone(&self.internal), shared_summary)",
        "        let mut handle = new_input_handle(input, Rc::clone(&self.internal), shared_summary);\n        handle.monitor = Some((Rc::clone(&self.snap), self.frontier.len() - 1));\n        handle")
edit(b, "        let raw_logic =\n        move |progress: &mut SharedProgress<T>| {\n            bookkeeping.drain_frontiers(progress);\n",
        "        let snap = Rc::clone(&self.snap);\n        let raw_logic =\n        move |progress: &mut SharedProgress<T>| {\n            bookkeeping.drain_frontiers(progress);\n            *snap.borrow_mut() = bookkeeping.frontier.iter().map(|f| f.frontier().to_owned()).collect();\n")

# the G2 monitor at the progress channel's receive
if side == "orig":
    edit(T + "/src/progress/broadcast.rs", "            let source = message.0;\n            let counter = message.1;\n",
         "            let source = message.0;\n            let counter = message.1;\n            crate::monitor::check_seq(self.channel_identifier, source, counter);\n")
else:
    edit(T + "/src/ports/timely/progress/broadcast.rs", "            let source = message.payload.0;\n            let counter = message.payload.1;\n",
         "            let source = message.payload.0;\n            let counter = message.payload.1;\n            crate::monitor::check_seq(self.channel_identifier, source, counter);\n")
print("monitors patched:", side)
