use rumqttc::{MqttState, Request, Subscribe, QoS, Packet};
fn main() {
    let mut state = MqttState::new(2, false);
    let mut ids = Vec::new();
    for topic in ["a", "b", "c"] {
        let packet = state.handle_outgoing_packet(Request::Subscribe(Subscribe::new(topic, QoS::AtLeastOnce))).unwrap().unwrap();
        let Packet::Subscribe(s) = packet else { panic!("unexpected packet") };
        ids.push(s.pkid);
    }
    println!("three SUBSCRIBEs, no SUBACK, packet IDs = {ids:?}; publish inflight = {}", state.inflight());
    assert_eq!(ids, [1, 2, 1]);
}
