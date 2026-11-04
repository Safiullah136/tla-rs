//! [port, own] The fields of quinn-proto's `Retransmits` (`src/connection/spaces.rs`) that the stream core writes and
//! reads back, with their types; `ThinRetransmits` verbatim. The other fields (CRYPTO data, connection IDs, tokens,
//! ACK frequency, HANDSHAKE_DONE) and `is_empty`/`BitOrAssign` stay in quinn.
use crate::ports::quinn::shims::FxHashSet;
use crate::ports::quinn::{StreamId, VarInt, frame};

use vstd::prelude::*;

verus! {

/// Retransmittable data queue
#[allow(unreachable_pub)] // fuzzing only
#[derive(Debug, Default, Clone)]
pub struct Retransmits {
    pub(super) max_data: bool,
    pub(super) data_blocked: bool,
    pub(super) max_stream_id: [bool; 2],
    pub(super) streams_blocked: [bool; 2],
    pub(super) reset_stream: Vec<(StreamId, VarInt)>,
    pub(super) stop_sending: Vec<frame::StopSending>,
    pub(super) max_stream_data: FxHashSet<StreamId>,
    pub(super) stream_data_blocked: FxHashSet<StreamId>,
}

} // verus!

verus! {

/// A variant of `Retransmits` which only allocates storage when required
#[derive(Debug, Default, Clone)]
pub(super) struct ThinRetransmits {
    retransmits: Option<Box<Retransmits>>,
}

impl ThinRetransmits {
    /// Returns a reference to the retransmits stored in this box
    // [port, Q2, QT4] one std call chain (`as_deref`), trusted; nothing the core proves reads it
    #[verifier::external_body]
    pub(super) fn get(&self) -> Option<&Retransmits> {
        self.retransmits.as_deref()
    }

    /// Returns a mutable reference to the stored retransmits
    ///
    /// This function will allocate a backing storage if required.
    // [port, Q2, QT4] `get_or_insert` of a default box through `as_deref_mut`, trusted; the frames recorded for
    // retransmission are the host's (`Connection` merges them back on loss)
    #[verifier::external_body]
    pub(super) fn get_or_create(&mut self) -> &mut Retransmits {
        if self.retransmits.is_none() {
            self.retransmits = Some(Box::default());
        }
        self.retransmits.as_deref_mut().unwrap()
    }
}

} // verus!
