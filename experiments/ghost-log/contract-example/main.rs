include!("lib.rs");

fn main() {
    let server = examples::example();
    println!("recovered image: base={}, sum={}, tail_len={}",
        server.ram.base, server.ram.sum, server.ram.tail.len());
    for msg in &server.received {
        match msg {
            model::Msg::Ack(i) => println!("received: Ack({i})"),
            model::Msg::Reply { limit, ok } => println!("received: Reply({limit}, {ok})"),
        }
    }
}
