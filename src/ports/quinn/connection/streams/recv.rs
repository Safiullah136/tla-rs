// [port, seeded] quinn-proto `src/connection/streams/recv.rs` at the pin (third_party/quinn.lock), by scripts/port_seed_quinn.py.
use std::collections::hash_map::Entry;
use std::mem;


use super::state::get_or_insert_recv;
use super::{ClosedStream, Retransmits, ShouldTransmit, StreamId, StreamsState};
use crate::ports::quinn::connection::assembler::{Assembler, Chunk, IllegalOrderedRead};
use crate::ports::quinn::connection::streams::state::StreamRecv;
use crate::ports::quinn::{TransportError, VarInt, frame};
use crate::ports::quinn::connection::assembler::{
    asm_empty, asm_end, asm_ordered, asm_read, asm_wf, lemma_asm_read_le_end, max_payload, asm_dview, bytes_agree,
};
use crate::protocol::Quic::endpoint as qe;
use super::state::{lemma_counted_def, lemma_queue_ok_def, lemma_wf_def};
use super::StreamHalf;
use crate::ports::quinn::support_specs::{axiom_varint_bound, lemma_pow_2_62, te_code, varint_bound, vi};

use vstd::prelude::*;

verus! {

broadcast use axiom_varint_bound, lemma_asm_read_le_end,
    crate::ports::quinn::support_specs::axiom_stream_id_key_model, crate::ports::raftrs::shims::axiom_key_of,
    crate::ports::quinn::support_specs::lemma_insert_existing_dom, crate::ports::quinn::support_specs::lemma_insert_same,
    crate::ports::quinn::support_specs::lemma_remove_absent, vstd::std_specs::hash::group_hash_axioms;

#[derive(Debug, Default)]
pub(super) struct Recv {
    // NB: when adding or removing fields, remember to update `reinit`.
    pub(super) state: RecvState, // [port, NT5] visibility widened (named in contracts)
    pub(super) assembler: Assembler,
    pub(super) sent_max_stream_data: u64, // [port, NT5]
    pub(super) end: u64,
    pub(super) stopped: bool,
}

impl Recv {
    /// [port, Q2] The receive part's invariant: the largest offset received is below 2^62 and within the stream-level
    /// credit announced; the assembler holds nothing past it; a final size from a FIN equals that offset, and one from
    /// a reset is a `VarInt` within the credit and at least that offset (RFC 9000 §4.5; with fix Q4 -- the code at the
    /// pin keeps only `<=` for a FIN and nothing for a reset).
    pub(super) open spec fn wf(&self) -> bool {
        &&& self.end < varint_bound()
        &&& asm_wf(&self.assembler)
        &&& asm_end(&self.assembler) <= self.end
        &&& self.end <= self.sent_max_stream_data
        &&& match self.state {
            RecvState::Recv { size: Some(s) } => s == self.end,
            RecvState::Recv { size: None } => true,
            RecvState::ResetRecvd { size, .. } => size < varint_bound() && size <= self.sent_max_stream_data
                && self.end <= size && asm_empty(&self.assembler),
        }
    }

    /// [port, Q2] The credit announced is at most what `max_stream_data` computes for window `w` (the state's fixed
    /// `stream_receive_window`), so the difference it takes cannot underflow.
    pub(super) open spec fn window_ok(&self, w: u64) -> bool {
        &&& w < varint_bound()
        &&& self.sent_max_stream_data <= asm_read(&self.assembler) + w
    }

    /// The final size, once known.
    pub(super) open spec fn spec_final(&self) -> Option<u64> {
        match self.state {
            RecvState::Recv { size } => size,
            RecvState::ResetRecvd { size, .. } => Some(size),
        }
    }

    /// The flow-control credit a frame reaching `offset` newly consumes.
    pub(super) open spec fn new_bytes(&self, offset: u64) -> u64 {
        if offset > self.end { (offset - self.end) as u64 } else { 0 }
    }

    /// Fresh (and reinitialized) state.
    pub(super) open spec fn fresh(&self, initial_max_data: u64) -> bool {
        &&& self.state == RecvState::Recv { size: None }
        &&& asm_read(&self.assembler) == 0 && asm_end(&self.assembler) == 0 && asm_ordered(&self.assembler)
        &&& asm_empty(&self.assembler) // [port, Q3]
        &&& self.sent_max_stream_data == initial_max_data
        &&& self.end == 0
        &&& !self.stopped
    }

    pub(super) fn new(initial_max_data: u64) -> (r: Box<Self>)
        ensures r.fresh(initial_max_data), r.wf(),
    {
        Box::new(Self {
            state: RecvState::default(),
            assembler: Assembler::new(),
            sent_max_stream_data: initial_max_data,
            end: 0,
            stopped: false,
        })
    }

    /// Reset to the initial state
    pub(super) fn reinit(&mut self, initial_max_data: u64)
        ensures self.fresh(initial_max_data), self.wf(),
    {
        self.state = RecvState::default();
        self.assembler.reinit();
        self.sent_max_stream_data = initial_max_data;
        self.end = 0;
        self.stopped = false;
    }

    /// Process a STREAM frame
    ///
    /// Return value is `(number_of_new_bytes_ingested, stream_is_closed)`
    pub(super) fn ingest(
        &mut self,
        frame: frame::Stream,
        payload_len: usize,
        received: u64,
        max_data: u64,
        Ghost(m): Ghost<Map<nat, u8>>, // [port, Q3, ghost] the spec's bytes received
        Ghost(dlv): Ghost<Set<nat>>, // [port, Q3, ghost] the spec's offsets delivered
    ) -> (r: Result<(u64, bool), TransportError>)
        requires
            old(self).wf(),
            frame.offset < varint_bound(), frame.data@.len() < varint_bound(),
            frame.data@.len() <= payload_len < max_payload(), // host contract (the frame is in a datagram's payload)
            received <= max_data,
            old(self).state is Recv, // `StreamsState::received` drops frames for streams no longer receiving
        ensures
            self.wf(),
            self.stopped == old(self).stopped,
            self.sent_max_stream_data == old(self).sent_max_stream_data,
            asm_read(&self.assembler) == asm_read(&old(self).assembler),
            asm_ordered(&self.assembler) == asm_ordered(&old(self).assembler),
            (self.state is Recv) == (old(self).state is Recv),
            old(self).spec_final() is Some ==> self.state == old(self).state,
            // [port, Q3] the content view: the frame stored (given D14), or nothing on a stopped stream
            r is Ok && !old(self).stopped && asm_dview(&old(self).assembler, m, dlv)
                && bytes_agree(frame.offset as nat, frame.data@, m)
                ==> asm_dview(&self.assembler, qe::store(m, frame.offset as nat, frame.data@, frame.data@.len()), dlv),
            r is Ok && old(self).stopped ==> self.assembler == old(self).assembler,
            r matches Ok((n, closed)) ==> {
                let end = (frame.offset + frame.data@.len()) as u64;
                &&& n == old(self).new_bytes(end)
                &&& received + n <= max_data
                &&& self.end == (if old(self).end >= end { old(self).end } else { end })
                &&& closed == (frame.fin && self.stopped)
            },
            // [port, Q3] which error (2^62 first, then the final size, then credit, then the reassembly limit), and on
            // success the bounds the checks gave and the final size a FIN sets
            ({
                let end = frame.offset + frame.data@.len();
                let fsize = (old(self).spec_final() matches Some(f) && (end > f || (frame.fin && end != f)))
                    || (frame.fin && end < old(self).end);
                let credit = end > old(self).sent_max_stream_data
                    || received + old(self).new_bytes(end as u64) > max_data;
                &&& r matches Err(e) ==> if end >= varint_bound() { te_code(e) == 0x3 } else if fsize {
                        te_code(e) == 0x6 } else if credit { te_code(e) == 0x3 } else { te_code(e) == 0x1 }
                &&& r is Ok ==> end < varint_bound() && !fsize && !credit
                &&& r is Ok && frame.fin && !old(self).stopped ==> self.state == RecvState::Recv { size: Some(end as u64) }
                &&& r is Ok && !(frame.fin && !old(self).stopped) ==> self.state == old(self).state
            }),
    {
        let end = frame.offset + frame.data.len() as u64;
        proof { lemma_pow_2_62(); }
        if end >= 2u64.pow(62) {
            return Err(TransportError::FLOW_CONTROL_ERROR(
                "maximum stream offset too large",
            ));
        }

        // [port, T3, let chain] `if let p = e && c { .. }` -> `if let p = e { if c { .. } }` (no else)
        if let Some(final_offset) = self.final_offset() {
            if end > final_offset || (frame.fin && end != final_offset) {
                debug!(end, final_offset, "final size error");
                return Err(TransportError::FINAL_SIZE_ERROR(""));
            }
        }
        // [fix Q4] a FIN below data already received would set a final size smaller than the stream's largest
        // offset (RFC 9000 §4.5: FINAL_SIZE_ERROR), as `reset` already rejects for RESET_STREAM
        if frame.fin && end < self.end {
            return Err(TransportError::FINAL_SIZE_ERROR("lower than high water mark"));
        }

        let new_bytes = self.credit_consumed_by(end, received, max_data)?;

        // Stopped streams don't need to wait for the actual data, they just need to know
        // how much there was.
        // [port, T3, let chain] `if c && let p = e { .. }` -> `if c { if let p = e { .. } }` (no else)
        if frame.fin && !self.stopped {
            if let RecvState::Recv { size } = &mut self.state {
                *size = Some(end);
            }
        }

        self.end = self.end.max(end);
        // Don't bother storing data or releasing stream-level flow control credit if the stream's
        // already stopped
        if !self.stopped {
            self.assembler
                .insert(frame.offset, frame.data, payload_len, Ghost(m), Ghost(dlv))
                // [port, Q3] the closure's specification (an annotation)
                .map_err(|_| -> (r: TransportError) ensures te_code(r) == 0x1 {
                    TransportError::INTERNAL_ERROR("too many gaps in stream buffer") })?;
        }

        Ok((new_bytes, frame.fin && self.stopped))
    }

    pub(super) fn stop(&mut self) -> (r: Result<(u64, ShouldTransmit), ClosedStream>)
        requires old(self).wf(),
        ensures
            self.wf(),
            self.state == old(self).state, self.end == old(self).end,
            self.sent_max_stream_data == old(self).sent_max_stream_data,
            asm_read(&self.assembler) == asm_read(&old(self).assembler),
            asm_end(&self.assembler) == asm_end(&old(self).assembler),
            self.stopped,
            old(self).stopped ==> r is Err && *self == *old(self),
            !old(self).stopped ==> (r matches Ok((credits, st)) && st.0 == (self.state is Recv) && credits == (
                if old(self).state is ResetRecvd { 0 } else { (old(self).end - asm_read(&old(self).assembler)) as u64 })),
    {
        if self.stopped {
            return Err(ClosedStream { _private: () });
        }

        self.stopped = true;
        self.assembler.clear();
        // Issue flow control credit for unread data, unless a reset already did
        let read_credits = match self.state {
            RecvState::ResetRecvd { .. } => 0,
            _ => self.end - self.assembler.bytes_read(),
        };
        // This may send a spurious STOP_SENDING if we've already received all data, but it's a bit
        // fiddly to distinguish that from the case where we've received a FIN but are missing some
        // data that the peer might still be trying to retransmit, in which case a STOP_SENDING is
        // still useful.
        Ok((read_credits, ShouldTransmit(self.is_receiving())))
    }

    /// Returns the window that should be advertised in a `MAX_STREAM_DATA` frame
    ///
    /// The method returns a tuple which consists of the window that should be
    /// announced, as well as a boolean parameter which indicates if a new
    /// transmission of the value is recommended. If the boolean value is
    /// `false` the new window should only be transmitted if a previous transmission
    /// had failed.
    pub(super) fn max_stream_data(&mut self, stream_receive_window: u64) -> (r: (u64, ShouldTransmit))
        requires old(self).wf(), old(self).window_ok(stream_receive_window),
        ensures
            *self == *old(self),
            r.0 == asm_read(&self.assembler) + stream_receive_window,
            r.1.0 ==> self.can_send_flow_control_spec(),
    {
        let max_stream_data = self.assembler.bytes_read() + stream_receive_window;

        // Only announce a window update if it's significant enough
        // to make it worthwhile sending a MAX_STREAM_DATA frame.
        // We use here a fraction of the configured stream receive window to make
        // the decision, and accommodate for streams using bigger windows requiring
        // less updates. A fixed size would also work - but it would need to be
        // smaller than `stream_receive_window` in order to make sure the stream
        // does not get stuck.
        let diff = max_stream_data - self.sent_max_stream_data;
        let transmit = self.can_send_flow_control() && diff >= (stream_receive_window / 8);
        (max_stream_data, ShouldTransmit(transmit))
    }

    /// Records that a `MAX_STREAM_DATA` announcing a certain window was sent
    ///
    /// This will suppress enqueuing further `MAX_STREAM_DATA` frames unless
    /// either the previous transmission was not acknowledged or the window
    /// further increased.
    pub(super) fn record_sent_max_stream_data(&mut self, sent_value: u64)
        ensures
            self.sent_max_stream_data == (if sent_value > old(self).sent_max_stream_data { sent_value } else {
                old(self).sent_max_stream_data }),
            self.state == old(self).state, self.end == old(self).end, self.stopped == old(self).stopped,
            self.assembler == old(self).assembler,
    {
        if sent_value > self.sent_max_stream_data {
            self.sent_max_stream_data = sent_value;
        }
    }

    /// Whether the total amount of data that the peer will send on this stream is unknown
    ///
    /// True until we've received either a reset or the final frame.
    ///
    /// Implies that the sender might benefit from stream-level flow control updates, and we might
    /// need to issue connection-level flow control updates due to flow control budget use by this
    /// stream in the future, even if it's been stopped.
    pub(super) fn final_offset_unknown(&self) -> (r: bool)
        ensures r == (self.state == RecvState::Recv { size: None }),
    {
        matches!(self.state, RecvState::Recv { size: None })
    }

    pub(super) open spec fn can_send_flow_control_spec(&self) -> bool {
        self.state == RecvState::Recv { size: None } && !self.stopped
    }

    /// Whether stream-level flow control updates should be sent for this stream
    pub(super) fn can_send_flow_control(&self) -> (r: bool)
        ensures r == self.can_send_flow_control_spec(),
    {
        // Stream-level flow control is redundant if the sender has already sent the whole stream,
        // and moot if we no longer want data on this stream.
        self.final_offset_unknown() && !self.stopped
    }

    /// Whether data is still being accepted from the peer
    pub(super) fn is_receiving(&self) -> (r: bool)
        ensures r == (self.state is Recv),
    {
        matches!(self.state, RecvState::Recv { .. })
    }

    fn final_offset(&self) -> (r: Option<u64>)
        ensures r == self.spec_final(),
    {
        match self.state {
            RecvState::Recv { size } => size,
            RecvState::ResetRecvd { size, .. } => Some(size),
        }
    }

    /// Returns `false` iff the reset was redundant
    pub(super) fn reset(
        &mut self,
        error_code: VarInt,
        final_offset: VarInt,
        received: u64,
        max_data: u64,
    ) -> (r: Result<bool, TransportError>)
        requires old(self).wf(), received <= max_data,
        ensures
            self.wf(),
            self.end == old(self).end, self.stopped == old(self).stopped,
            self.sent_max_stream_data == old(self).sent_max_stream_data,
            asm_read(&self.assembler) == asm_read(&old(self).assembler),
            asm_end(&self.assembler) == asm_end(&old(self).assembler),
            r is Err ==> self.state == old(self).state,
            // [port, Q3] which error: a final size that changed or lies below the data received, else credit
            r matches Err(e) ==> if (old(self).spec_final() matches Some(f) && f != vi(final_offset))
                || (old(self).spec_final() is None && old(self).end > vi(final_offset)) { te_code(e) == 0x6 } else {
                te_code(e) == 0x3 && (vi(final_offset) > old(self).sent_max_stream_data
                    || received + old(self).new_bytes(vi(final_offset)) > max_data) },
            r is Ok ==> vi(final_offset) <= old(self).sent_max_stream_data,
            r matches Ok(fresh) ==> {
                &&& (old(self).spec_final() matches Some(f) ==> f == vi(final_offset))
                &&& (old(self).spec_final() is None ==> old(self).end <= vi(final_offset))
                &&& received + old(self).new_bytes(vi(final_offset)) <= max_data
                &&& fresh == !(old(self).state is ResetRecvd)
                &&& self.state == (if fresh { RecvState::ResetRecvd { size: vi(final_offset), error_code } } else {
                    old(self).state })
            },
    {
        // Validate final_offset
        if let Some(offset) = self.final_offset() {
            if offset != final_offset.into_inner() {
                return Err(TransportError::FINAL_SIZE_ERROR("inconsistent value"));
            }
        } else if self.end > u64::from(final_offset) {
            return Err(TransportError::FINAL_SIZE_ERROR(
                "lower than high water mark",
            ));
        }
        self.credit_consumed_by(final_offset.into(), received, max_data)?;

        if matches!(self.state, RecvState::ResetRecvd { .. }) {
            return Ok(false);
        }
        self.state = RecvState::ResetRecvd {
            size: final_offset.into(),
            error_code,
        };
        // Nuke buffers so that future reads fail immediately, which ensures future reads don't
        // issue flow control credit redundant to that already issued. We could instead special-case
        // reset streams during read, but it's unclear if there's any benefit to retaining data for
        // reset streams.
        self.assembler.clear();
        Ok(true)
    }

    pub(super) fn reset_code(&self) -> (r: Option<VarInt>)
        ensures self.state matches RecvState::ResetRecvd { error_code, .. } ==> r == Some(error_code),
            self.state is Recv ==> r is None,
    {
        match self.state {
            RecvState::ResetRecvd { error_code, .. } => Some(error_code),
            _ => None,
        }
    }

    /// Compute the amount of flow control credit consumed, or return an error if more was consumed
    /// than issued
    fn credit_consumed_by(
        &self,
        offset: u64,
        received: u64,
        max_data: u64,
    ) -> (r: Result<u64, TransportError>)
        requires offset < varint_bound(), received <= max_data,
        ensures
            r matches Ok(n) ==> n == self.new_bytes(offset) && offset <= self.sent_max_stream_data
                && received + n <= max_data,
            r matches Err(e) ==> te_code(e) == 0x3
                && (offset > self.sent_max_stream_data || received + self.new_bytes(offset) > max_data),
    {
        let prev_end = self.end;
        let new_bytes = offset.saturating_sub(prev_end);
        // [fix Q5] `received + new_bytes > max_data` overflows once the connection's counter nears `u64::MAX`
        // (`received <= max_data` always holds: every accepted frame passed this check)
        if offset > self.sent_max_stream_data || new_bytes > max_data - received {
            debug!(
                received,
                new_bytes,
                max_data,
                offset,
                stream_max_data = self.sent_max_stream_data,
                "flow control error"
            );
            return Err(TransportError::FLOW_CONTROL_ERROR(""));
        }

        Ok(new_bytes)
    }
}

} // verus!

verus! {

/// Chunks returned from [`RecvStream::read()`][crate::ports::quinn::RecvStream::read].
///
/// ### Note: Finalization Needed
/// Bytes read from the stream are not released from the congestion window until
/// either [`Self::finalize()`] is called, or this type is dropped.
///
/// It is recommended that you call [`Self::finalize()`] because it returns a flag
/// telling you whether reading from the stream has resulted in the need to transmit a packet.
///
/// If this type is leaked, the stream will remain blocked on the remote peer until
/// another read from the stream is done.
pub struct Chunks<'a> {
    id: StreamId,
    ordered: bool,
    streams: &'a mut StreamsState,
    pending: &'a mut Retransmits,
    state: ChunksState,
    read: u64,
}

impl<'a> Chunks<'a> {
    /// [port, Q2] A read in progress. While the stream's `Recv` is out of the map, the state is in `stream_freed`'s
    /// precondition for it (the counts still include it); the bytes read here are among the bytes the stream has
    /// read, and a reset stream reads nothing. Once the `Recv` is freed or put back the state's invariant holds.
    pub closed spec fn inv(&self) -> bool {
        match self.state {
            ChunksState::Readable(rs) => {
                &&& self.streams.wf_freeing(self.id, StreamHalf::Recv)
                &&& rs.wf() && rs.window_ok(self.streams.stream_receive_window) && !rs.stopped
                &&& self.read <= asm_read(&rs.assembler)
                &&& (rs.state is ResetRecvd ==> self.read == 0)
                &&& asm_ordered(&rs.assembler) == self.ordered
            },
            ChunksState::Reset(_) | ChunksState::Finished => self.streams.wf() && self.read < varint_bound(),
            ChunksState::Finalized => self.streams.wf(),
        }
    }

    /// [port, Q2] Not yet finalized (`next` panics after `finalize`; the API consumes `Chunks` in `finalize`).
    pub closed spec fn live(&self) -> bool {
        !(self.state is Finalized)
    }

    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub(super) fn new(
        id: StreamId,
        ordered: bool,
        streams: &'a mut StreamsState,
        pending: &'a mut Retransmits,
    ) -> (r: Result<Self, ReadableError>)
        requires old(streams).wf(),
        ensures
            r matches Ok(c) ==> c.inv() && c.live(),
            r is Err ==> final(streams).wf(),
    {
        broadcast use lemma_wf_def, lemma_counted_def, lemma_queue_ok_def; // here, not module-wide: `Recv::wf` is here
        let ghost s0 = *streams;
        let mut entry = match streams.recv.entry(id) {
            Entry::Occupied(entry) => entry,
            Entry::Vacant(_) => return Err(ReadableError::ClosedStream),
        };

        let recv = get_or_insert_recv(entry.get_mut(), streams.stream_receive_window);
        if recv.stopped {
            return Err(ReadableError::ClosedStream);
        }
        recv.assembler.ensure_ordering(ordered, Ghost(vstd::pervasive::arbitrary()), Ghost(vstd::pervasive::arbitrary()))?;
        let recv = entry.remove().unwrap().into_inner(); // initialized above
        proof { StreamsState::lemma_recv_removed(s0, *streams, id); }
        Ok(Self {
            id,
            ordered,
            streams,
            pending,
            state: ChunksState::Readable(recv),
            read: 0,
        })
    }

    /// Next
    ///
    /// Should call finalize() when done calling this.
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn next(&mut self, max_length: usize) -> (r: Result<Option<Chunk>, ReadError>)
        requires old(self).inv(), old(self).live(),
        ensures final(self).inv(), final(self).live(),
    {
        broadcast use lemma_wf_def, lemma_counted_def, lemma_queue_ok_def;
        let rs = match &mut self.state {
            ChunksState::Readable(rs) => rs,
            ChunksState::Reset(error_code) => {
                return Err(ReadError::Reset(*error_code));
            }
            ChunksState::Finished => {
                return Ok(None);
            }
            ChunksState::Finalized => panic!("must not call next() after finalize()"),
        };

        if let Some(chunk) = rs.assembler.read(max_length, self.ordered, Ghost(vstd::pervasive::arbitrary()), Ghost(vstd::pervasive::arbitrary())) {
            self.read += chunk.bytes.len() as u64;
            return Ok(Some(chunk));
        }

        match rs.state {
            RecvState::ResetRecvd { error_code, .. } => {
                debug_assert_eq!(self.read, 0, "reset streams have empty buffers");
                let state = mem::replace(&mut self.state, ChunksState::Reset(error_code));
                // At this point if we have `rs` self.state must be `ChunksState::Readable`
                let recv = match state {
                    ChunksState::Readable(recv) => StreamRecv::Open(recv),
                    _ => unreachable!("state must be ChunkState::Readable"),
                };
                self.streams.stream_recv_freed(self.id, recv);
                Err(ReadError::Reset(error_code))
            }
            RecvState::Recv { size } => {
                if size == Some(rs.end) && rs.assembler.bytes_read() == rs.end {
                    let state = mem::replace(&mut self.state, ChunksState::Finished);
                    // At this point if we have `rs` self.state must be `ChunksState::Readable`
                    let recv = match state {
                        ChunksState::Readable(recv) => StreamRecv::Open(recv),
                        _ => unreachable!("state must be ChunkState::Readable"),
                    };
                    self.streams.stream_recv_freed(self.id, recv);
                    Ok(None)
                } else {
                    // We don't need a distinct `ChunksState` variant for a blocked stream because
                    // retrying a read harmlessly re-traces our steps back to returning
                    // `Err(Blocked)` again. The buffers can't refill and the stream's own state
                    // can't change so long as this `Chunks` exists.
                    Err(ReadError::Blocked)
                }
            }
        }
    }

    /// Mark the read data as consumed from the stream.
    ///
    /// The number of read bytes will be released from the congestion window,
    /// allowing the remote peer to send more data if it was previously blocked.
    ///
    /// If [`ShouldTransmit::should_transmit()`] returns `true`,
    /// a packet needs to be sent to the peer informing them that the stream is unblocked.
    /// This means that you should call [`Connection::poll_transmit()`][crate::ports::quinn::Connection::poll_transmit]
    /// and send the returned packet as soon as is reasonable, to unblock the remote peer.
    pub fn finalize(mut self) -> ShouldTransmit
        requires self.inv(),
    {
        self.finalize_inner()
    }

    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    fn finalize_inner(&mut self) -> (r: ShouldTransmit)
        requires old(self).inv(),
        ensures final(self).inv(), !final(self).live(),
    {
        broadcast use lemma_wf_def, lemma_counted_def, lemma_queue_ok_def;
        let state = mem::replace(&mut self.state, ChunksState::Finalized);
        if let ChunksState::Finalized = state {
            // Noop on repeated calls
            return ShouldTransmit(false);
        }

        // We issue additional stream ID credit after the application is notified that a previously
        // open stream has finished or been reset and we've therefore disposed of its state, as
        // recorded by `stream_freed` calls in `next`.
        let mut should_transmit = self.streams.queue_max_stream_id(self.pending);

        // If the stream hasn't finished, we may need to issue stream-level flow control credit
        if let ChunksState::Readable(mut rs) = state {
            let (_, max_stream_data) = rs.max_stream_data(self.streams.stream_receive_window);
            should_transmit |= max_stream_data.0;
            if max_stream_data.0 {
                self.pending.max_stream_data.insert(self.id);
            }
            // Return the stream to storage for future use
            let ghost s1 = *self.streams;
            self.streams
                .recv
                .insert(self.id, Some(StreamRecv::Open(rs)));
            proof { StreamsState::lemma_recv_reinserted(s1, *self.streams, self.id, StreamRecv::Open(rs)); }
        }

        // Issue connection-level flow control credit for any data we read regardless of state
        let max_data = self.streams.add_read_credits(self.read);
        self.pending.max_data |= max_data.0;
        should_transmit |= max_data.0;
        ShouldTransmit(should_transmit)
    }
}

} // verus!

// [port, Q2] outside `verus!`: a one-line shell over the verified `finalize_inner`
impl Drop for Chunks<'_> {
    fn drop(&mut self) {
        let _ = self.finalize_inner();
    }
}

verus! {

enum ChunksState {
    Readable(Box<Recv>),
    Reset(VarInt),
    Finished,
    Finalized,
}

/// Errors triggered when reading from a recv stream
#[derive(Debug, Clone, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum ReadError {
    /// No more data is currently available on this stream.
    ///
    /// If more data on this stream is received from the peer, an `Event::StreamReadable` will be
    /// generated for this stream, indicating that retrying the read might succeed.
    Blocked,
    /// The peer abandoned transmitting data on this stream.
    ///
    /// Carries an application-defined error code.
    Reset(VarInt),
}

/// Errors triggered when opening a recv stream for reading
#[derive(Debug, Clone, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum ReadableError {
    /// The stream has not been opened or was already stopped, finished, or reset
    ClosedStream,
    /// Attempted an ordered read following an unordered read
    ///
    /// Performing an unordered read allows discontinuities to arise in the receive buffer of a
    /// stream which cannot be recovered, making further ordered reads impossible.
    IllegalOrderedRead,
}

/// [port, Q2, QT4] the `From` below (verbatim, outside `verus!`: Verus rejects its `_` parameter pattern)
pub assume_specification[ <ReadableError as From<IllegalOrderedRead>>::from ](e: IllegalOrderedRead) -> (r: ReadableError)
    ensures r == ReadableError::IllegalOrderedRead;

} // verus!

impl From<IllegalOrderedRead> for ReadableError {
    fn from(_: IllegalOrderedRead) -> Self {
        Self::IllegalOrderedRead
    }
}

verus! {

#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum RecvState { // [port, NT5] visibility widened (named in contracts; the module stays private)
    Recv { size: Option<u64> },
    ResetRecvd { size: u64, error_code: VarInt },
}

/// [port, Q2, QT4] the `Default` below (verbatim, outside `verus!`): a receiving stream of unknown size
pub assume_specification[ <RecvState as Default>::default ]() -> (r: RecvState)
    ensures r == (RecvState::Recv { size: None });

} // verus!

impl Default for RecvState {
    fn default() -> Self {
        Self::Recv { size: None }
    }
}

