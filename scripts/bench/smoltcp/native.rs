// Included only in a disposable copy of the pinned crate, as a child of socket::tcp.
// No protocol handler is replaced: the crate's own cfg(test) ISN is 10000.
use super::*;
use crate::wire::{Ipv4Address, Ipv4Repr};
use std::io::Write;

fn number(s: &str) -> u32 { s.parse().expect("decimal u32") }
fn address(s: &str) -> IpAddress { IpAddress::Ipv4(Ipv4Address::from(number(s).to_be_bytes())) }
fn address_number(a: IpAddress) -> u32 {
    match a { IpAddress::Ipv4(a) => u32::from_be_bytes(a.octets()) }
}
fn decode(s: &str) -> Vec<u8> {
    if s == "-" { return Vec::new(); }
    assert_eq!(s.len() % 2, 0);
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i+2], 16).unwrap()).collect()
}
fn hex(b: &[u8]) -> String { b.iter().map(|v| format!("{v:02x}")).collect() }
fn seq(s: &str) -> TcpSeqNumber { TcpSeqNumber(number(s) as i32) }
fn control(s: &str) -> TcpControl {
    match s { "None" => TcpControl::None, "Syn" => TcpControl::Syn,
        "Fin" => TcpControl::Fin, "Rst" => TcpControl::Rst, "Psh" => TcpControl::Psh,
        _ => panic!("unknown control {s}") }
}
fn bytes(r: &SocketBuffer<'_>) -> Vec<u8> {
    (0..r.len()).map(|i| r.get_allocated(i, 1)[0]).collect()
}
fn nullable<T: std::fmt::Display>(value: Option<T>) -> String {
    value.map(|v| v.to_string()).unwrap_or_else(|| "null".to_owned())
}
fn reply(ip: &IpRepr, tcp: &TcpRepr<'_>) -> String {
    format!("[{},{},{},{},{},{},\"{:?}\",{},\"{}\"]",
        address_number(ip.src_addr()), tcp.src_port, address_number(ip.dst_addr()),
        tcp.dst_port, tcp.seq_number.0 as u32, nullable(tcp.ack_number.map(|s| s.0 as u32)),
        tcp.control, tcp.window_len, hex(tcp.payload))
}
fn snapshot(socket: &mut Socket<'_>, replies: Vec<String>, accepted: String, result: String) -> String {
    let ranges: Vec<(usize, usize)> = socket.assembler.iter_data().collect();
    let pending = ranges.iter().map(|&(left,right)| {
        let data: Vec<u8> = (left..right).map(|i| socket.rx_buffer.get_unallocated(i,1)[0]).collect();
        format!("[{},\"{}\"]", left, hex(&data))
    }).collect::<Vec<_>>().join(",");
    let assembler = ranges.iter().map(|&(left,right)| format!("[{left},{right}]"))
        .collect::<Vec<_>>().join(",");
    let tuple = socket.tuple.map(|t| format!("[{},{},{},{}]",
        address_number(t.local.addr), t.local.port, address_number(t.remote.addr), t.remote.port))
        .unwrap_or_else(|| "null".to_owned());
    format!(concat!("{{\"state\":\"{:?}\",\"tuple\":{},\"local_seq_no\":{},",
        "\"remote_seq_no\":{},\"remote_last_seq\":{},\"remote_last_ack\":{},",
        "\"remote_last_win\":{},\"remote_win_len\":{},\"rx_fin_received\":{},",
        "\"challenge_ack_timer\":{},\"rx\":\"{}\",\"tx\":\"{}\",",
        "\"assembler\":[{}],\"pending\":[{}],\"replies\":[{}],\"accepted\":{},\"result\":{}}}"),
        socket.state, tuple, socket.local_seq_no.0 as u32, socket.remote_seq_no.0 as u32,
        socket.remote_last_seq.0 as u32, nullable(socket.remote_last_ack.map(|s| s.0 as u32)),
        socket.remote_last_win, socket.remote_win_len, socket.rx_fin_received,
        socket.challenge_ack_timer.total_millis(), hex(&bytes(&socket.rx_buffer)),
        hex(&bytes(&socket.tx_buffer)), assembler, pending, replies.join(","), accepted, result)
}

#[test]
fn run_vectors() {
    let input = std::fs::read_to_string(std::env::var("SMOLTCP_VECTOR").unwrap()).unwrap();
    let mut output = std::fs::File::create(std::env::var("SMOLTCP_OUTPUT").unwrap()).unwrap();
    let (iface, _, _) = crate::tests::setup(crate::phy::Medium::Ip);
    let mut cx = iface.inner;
    let mut socket = Socket::new(SocketBuffer::new(vec![0u8;64]),SocketBuffer::new(vec![0u8;64]));
    let mut local = IpEndpoint::new(address("3232235777"),80);
    let mut remote = IpEndpoint::new(address("3232235778"),40000);
    for line in input.lines().filter(|l| !l.trim().is_empty() && !l.starts_with('#')) {
        let p: Vec<&str> = line.split_whitespace().collect();
        let mut replies = Vec::new();
        let mut accepted = "null".to_owned();
        let mut result = "null".to_owned();
        match p[0] {
            "INIT" => {
                assert_eq!(p.len(),8); assert_eq!(number(p[7]),10000,"pinned test ISN");
                socket = Socket::new(SocketBuffer::new(vec![0u8;p[1].parse().unwrap()]),
                    SocketBuffer::new(vec![0u8;p[2].parse().unwrap()]));
                socket.set_ack_delay(None); socket.set_nagle_enabled(false);
                local = IpEndpoint::new(address(p[3]),p[4].parse().unwrap());
                // Used only by connect; incoming endpoint ownership stays in accepts.
                remote = IpEndpoint::new(address(p[5]),p[6].parse().unwrap());
                cx.set_now(Instant::ZERO);
            }
            "LISTEN" => socket.listen(local).unwrap(),
            "CONNECT" => socket.connect(&mut cx,remote,
                IpListenEndpoint { addr: Some(local.addr), port: local.port }).unwrap(),
            "SEG" => {
                assert!((11..=13).contains(&p.len()));
                cx.set_now(Instant::from_millis(p[1].parse::<i64>().unwrap()));
                let payload = decode(p[10]);
                let tcp = TcpRepr {
                    src_port: p[3].parse().unwrap(), dst_port: p[5].parse().unwrap(),
                    seq_number: seq(p[6]), ack_number: if p[7]=="-" {None} else {Some(seq(p[7]))},
                    control: control(p[8]), window_len: p[9].parse().unwrap(),
                    max_seg_size: if p.len()>11 && p[11]!="-" {Some(p[11].parse().unwrap())} else {None},
                    window_scale: None, sack_permitted: p.get(12)==Some(&"1"),
                    sack_ranges: [None;3], timestamp: None, payload: &payload,
                };
                let ip = IpRepr::Ipv4(Ipv4Repr {src_addr: match address(p[2]) {IpAddress::Ipv4(a)=>a},
                    dst_addr: match address(p[4]) {IpAddress::Ipv4(a)=>a}, next_header: IpProtocol::Tcp,
                    payload_len: tcp.buffer_len(), hop_limit:64});
                let ok = socket.accepts(&mut cx,&ip,&tcp); accepted=ok.to_string();
                if ok { if let Some((ip,tcp))=socket.process(&mut cx,&ip,&tcp) { replies.push(reply(&ip,&tcp)); } }
            }
            "SEND" => result=match socket.send_slice(&decode(p[1])) {
                Ok(n)=>n.to_string(), Err(e)=>format!("\"{:?}\"",e) },
            "RECV" => {
                let mut data=vec![0;p[1].parse().unwrap()];
                result=match socket.recv_slice(&mut data) {
                    Ok(n)=>format!("\"{}\"",hex(&data[..n])), Err(e)=>format!("\"{:?}\"",e) };
            }
            "CLOSE" => socket.close(),
            "ABORT" => socket.abort(),
            "DISPATCH" => {
                cx.set_now(Instant::from_millis(p[1].parse::<i64>().unwrap()));
                socket.dispatch(&mut cx,|_,_,(ip,tcp)| {
                    replies.push(reply(&ip,&tcp)); Ok::<(),()>(())
                }).unwrap();
            }
            "SERIAL" => {
                let a=seq(p[1]); let b=seq(p[2]);
                result=format!("{{\"lt\":{},\"le\":{},\"eq\":{},\"ge\":{},\"gt\":{},\"min\":{},\"max\":{}}}",
                    a<b, a<=b, a==b, a>=b, a>b, a.min(b).0 as u32, a.max(b).0 as u32);
            }
            _=>panic!("unknown command {line}"),
        }
        writeln!(output,"{}",snapshot(&mut socket,replies,accepted,result)).unwrap();
    }
}
