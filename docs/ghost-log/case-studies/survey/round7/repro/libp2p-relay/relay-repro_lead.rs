// Scratch reproduction (not upstream): relay server behaviour receives the handler's
// ReservationTimedOut for the old reservation, then ReservationReqAccepted for a renewal
// that was accepted before the timer fired. Handler::poll checks `active_reservation`
// before polling `reservation_request_future`, and AcceptReservationReq does not cancel
// the old timer, so this order is producible by the handler.
use libp2p_core::{ConnectedPoint, Endpoint, Multiaddr, transport::PortUse};
use libp2p_identity::PeerId;
use libp2p_swarm::{ConnectionId, FromSwarm, NetworkBehaviour, behaviour::ConnectionEstablished};
use either::Either;
use crate::behaviour::{Behaviour, Config, handler};

#[test]
fn timed_out_then_renewal_accepted_panics() {
    let local = PeerId::random();
    let peer = PeerId::random();
    let mut b = Behaviour::new(local, Config::default());
    let conn = ConnectionId::new_unchecked(1);
    let addr: Multiaddr = "/ip4/1.2.3.4/tcp/1".parse().unwrap();
    let endpoint = ConnectedPoint::Listener { local_addr: addr.clone(), send_back_addr: addr };
    let _ = Endpoint::Dialer; let _ = PortUse::New;
    b.on_swarm_event(FromSwarm::ConnectionEstablished(ConnectionEstablished {
        peer_id: peer, connection_id: conn, endpoint: &endpoint, failed_addresses: &[], other_established: 0,
    }));
    // first reservation accepted earlier (renewed=false)
    b.on_connection_handler_event(peer, conn, Either::Left(handler::Event::ReservationReqAccepted { renewed: false }));
    // (renewal request accepted by behaviour here; omitted: needs a live stream)
    // old reservation timer fires first ...
    b.on_connection_handler_event(peer, conn, Either::Left(handler::Event::ReservationTimedOut {}));
    // ... then the renewal's accept future completes
    b.on_connection_handler_event(peer, conn, Either::Left(handler::Event::ReservationReqAccepted { renewed: false }));
}
