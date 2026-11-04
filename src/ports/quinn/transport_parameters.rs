//! [port, own] The fields of quinn-proto's `TransportParameters` (`src/transport_parameters.rs`, generated there by a
//! macro over every RFC 9000 §18.2 parameter) that the stream core reads in `StreamsState::set_params`. The codec,
//! validation and the other parameters stay in quinn.
use crate::ports::quinn::VarInt;

use vstd::prelude::*;

verus! {

#[derive(Debug, Copy, Clone, Default, Eq, PartialEq)]
pub struct TransportParameters {
    pub(crate) initial_max_data: VarInt,
    pub(crate) initial_max_stream_data_bidi_local: VarInt,
    pub(crate) initial_max_stream_data_bidi_remote: VarInt,
    pub(crate) initial_max_stream_data_uni: VarInt,
    pub(crate) initial_max_streams_bidi: VarInt,
    pub(crate) initial_max_streams_uni: VarInt,
}

} // verus!
