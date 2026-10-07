//! Host-only vector parser/serializer; all transitions call the decoded port.
extern crate vstd;
#[path = "mod.rs"] mod smoltcp;
use vstd::prelude::*;
use smoltcp::types::*;
use smoltcp::socket::*;
use std::io::{self,BufRead};
verus! {
#[verifier::external]
fn num(s:&str)->u64{s.parse().expect("decimal integer")}
#[verifier::external]
fn hex(s:&str)->Vec<u8>{
    if s=="-"{return Vec::new();} assert!(s.len()%2==0);
    (0..s.len()).step_by(2).map(|i|u8::from_str_radix(&s[i..i+2],16).expect("hex byte")).collect()
}
#[verifier::external]
fn encode(bytes:impl Iterator<Item=u8>)->String{bytes.map(|b|format!("{:02x}",b)).collect()}
#[verifier::external]
fn nullable(v:Option<u64>)->String{match v{Some(n)=>n.to_string(),None=>"null".to_string()}}
#[verifier::external]
fn error(e:IoError)->String{format!("\"{:?}\"",e)}
#[verifier::external]
fn control(s:&str)->Control{match s{"None"=>Control::None,"Psh"=>Control::Psh,"Syn"=>Control::Syn,"Fin"=>Control::Fin,"Rst"=>Control::Rst,_=>panic!("control")}}
#[verifier::external]
fn snapshot(s:&Socket,replies:&[Reply],accepted:Option<bool>,result:&str)->String{
    let tuple=match s.tuple{None=>"null".to_string(),Some(t)=>format!("[{},{},{},{}]",t.local.addr,t.local.port,t.remote.addr,t.remote.port)};
    let rx=encode((0..s.rx.len).map(|i|s.rx.get(i)));let tx=encode((0..s.tx.len).map(|i|s.tx.get(i)));
    let ranges=(0..s.assembler.len).map(|i|{let r=s.assembler.ranges[i];format!("[{},{}]",r.left,r.right)}).collect::<Vec<_>>().join(",");
    let pending=(0..s.assembler.len).map(|i|{let r=s.assembler.ranges[i];let data=encode((r.left..r.right).map(|off|s.rx.get_unallocated(off)));format!("[{},\"{}\"]",r.left,data)}).collect::<Vec<_>>().join(",");
    let replies=replies.iter().map(|r|{let data=encode((0..r.payload_len).map(|i|s.reply_byte(r,i)));format!("[{},{},{},{},{},{},\"{:?}\",{},\"{}\"]",r.src.addr,r.src.port,r.dst.addr,r.dst.port,r.seq,nullable(r.ack),r.control,r.window,data)}).collect::<Vec<_>>().join(",");
    format!("{{\"state\":\"{:?}\",\"tuple\":{},\"local_seq_no\":{},\"remote_seq_no\":{},\"remote_last_seq\":{},\"remote_last_ack\":{},\"remote_last_win\":{},\"remote_win_len\":{},\"rx_fin_received\":{},\"challenge_ack_timer\":{},\"rx\":\"{}\",\"tx\":\"{}\",\"assembler\":[{}],\"pending\":[{}],\"replies\":[{}],\"accepted\":{},\"result\":{}}}",s.state,tuple,s.local_seq_no,s.remote_seq_no,s.remote_last_seq,nullable(s.remote_last_ack),s.remote_last_win,s.remote_win_len,s.rx_fin_received,s.challenge_ack_timer,rx,tx,ranges,pending,replies,accepted.map(|b|b.to_string()).unwrap_or("null".to_string()),result)
}
#[verifier::external]
fn main(){
    let mut socket=Socket::new(64,64);
    let mut local=Endpoint{addr:0,port:0};let mut remote=Endpoint{addr:0,port:0};
    for line in io::stdin().lock().lines(){
        let line=line.expect("stdin");let fields:Vec<&str>=line.split_whitespace().collect();
        if fields.is_empty()||fields[0].starts_with('#'){continue;}
        let mut replies=Vec::new();let mut accepted=None;let mut result="null".to_string();
        match fields[0]{
            "INIT"=>{
                assert_eq!(fields.len(),8);socket=Socket::new(num(fields[1]) as usize,num(fields[2]) as usize);
                local=Endpoint{addr:num(fields[3]),port:num(fields[4]) as u32};remote=Endpoint{addr:num(fields[5]),port:num(fields[6]) as u32};
                assert_eq!(num(fields[7]),10000,"native cfg(test) ISN");socket.ack_delay=None;socket.nagle=false;
            },
            "LISTEN"=>{assert!(socket.listen(local));},
            "CONNECT"=>{assert!(socket.connect(Tuple{local,remote}));},
            "SEG"=>{
                assert!((11..=13).contains(&fields.len()));
                let src=Endpoint{addr:num(fields[2]),port:num(fields[3]) as u32};let dst=Endpoint{addr:num(fields[4]),port:num(fields[5]) as u32};
                let seq=num(fields[6]);assert!(seq<SEQ_SPACE);
                let ack=if fields[7]=="-"{None}else{Some(num(fields[7]))};
                let payload=hex(fields[10]);
                let seg=Segment{seq,ack,control:control(fields[8]),window:num(fields[9]) as u32,wire_len:payload.len()+20,payload,
                    window_scale:None,mss:if fields.len()>11&&fields[11]!="-"{Some(num(fields[11]) as u16)}else{None},
                    sack_permitted:fields.len()==13&&fields[12]=="1"};
                let ok=socket.accepts(src,dst,&seg);accepted=Some(ok);
                if ok{if let Some(r)=socket.process(num(fields[1]),src,dst,&seg){replies.push(r);}}
            },
            "SEND"=>{result=match socket.send(&hex(fields[1])){Ok(n)=>n.to_string(),Err(e)=>error(e)};},
            "RECV"=>{let mut out=vec![0;num(fields[1]) as usize];result=match socket.recv(&mut out){Ok(n)=>format!("\"{}\"",encode(out[..n].iter().copied())),Err(e)=>error(e)};},
            "CLOSE"=>socket.close(),"ABORT"=>socket.abort(),
            "DISPATCH"=>{if let Some(r)=socket.dispatch(num(fields[1]),1500,true,true){replies.push(r);}},
            "SERIAL"=>{let a=num(fields[1]);let b=num(fields[2]);let lt=seq_lt(a,b);let gt=seq_gt(a,b);result=format!("{{\"lt\":{},\"le\":{},\"eq\":{},\"ge\":{},\"gt\":{},\"min\":{},\"max\":{}}}",lt,seq_le(a,b),a==b,seq_ge(a,b),gt,if lt{a}else{b},if gt{a}else{b});},
            _=>panic!("unknown vector command {}",fields[0]),
        }
        println!("{}",snapshot(&socket,&replies,accepted,&result));
    }
}
}
