// Access-only construction of an authenticated inbound RPC boundary token.
pub(crate) fn refinement_inbound_record(record: Record) -> HandlerEvent {
    HandlerEvent::PutRecord { record, request_id: RequestId { connec_unique_id: UniqueConnecId(901) } }
}
