//! Source-derived payload-only receive-window guard, not RFC segment length.
//! SYN/FIN do not contribute to the upstream window test; this is intentional.
use vstd::prelude::*;
use super::types::*;
verus! {
pub open spec fn coordinate(base:u64,x:u64)->int{
    if diff(x,base)<SEQ_HALF as int{diff(x,base)}else{diff(x,base)-SEQ_SPACE as int}
}
pub open spec fn unambiguous(base:u64,start:u64)->bool{
    diff(start,base)<SEQ_HALF as int-65536||diff(start,base)>SEQ_HALF as int+65536
}
pub open spec fn source_inside(ws:u64,we:u64,ss:u64,se:u64)->bool{
    if ss==se&&se==serial_add(ws,(SEQ_SPACE as int)-1){false}
    else if ss==se&&ws==we{ss==ws}
    else if ss==se{(ws==ss||before(ws,ss))&&before(ss,we)}
    else if ws==we{false}
    else{((ws==ss||before(ws,ss))&&before(ss,we))||(before(ws,se)&&(se==we||before(se,we)))}
}
/// Derives nonnegative subtraction and physical buffer bounds from precisely
/// the payload-only endpoint guard in tcp.rs:1793-1856. The common half-space
/// premise is explicit, rather than treating wrapping signed order as total.
#[verifier::rlimit(200)]
pub proof fn clipped_guard(ws:u64,we:u64,ss:u64,len:usize,free:usize)
    requires ws<SEQ_SPACE,we<SEQ_SPACE,ss<SEQ_SPACE,len<=65535,free<=65535,
        0<=diff(we,ws)<=free,unambiguous(ws,ss),
        source_inside(ws,we,ss,serial_add(ss,len as int)),
    ensures ({
        let se=serial_add(ss,len as int);
        let os=if 0<diff(ws,ss)<SEQ_HALF as int{ws}else{ss};
        let oe=if before(we,se){we}else{se};
        offset_ok(os,ss)&&offset_ok(oe,ss)&&offset_ok(os,ws)
        && 0<=diff(os,ss)<=diff(oe,ss)<=len
        && diff(os,ws)+diff(oe,ss)-diff(os,ss)<=free
        && (ss==ws && (len as int)<=diff(we,ws) ==> diff(os,ss)==0 && diff(os,ws)==0 && diff(oe,ss)==len)
    }),
{
    let se=serial_add(ss,len as int);
    let start=coordinate(ws,ss);let end=start+len as int;let width=diff(we,ws);
    assert(-(SEQ_HALF as int) < start <= (SEQ_HALF as int)-65536);
    assert(-(SEQ_HALF as int) < end < (SEQ_HALF as int));
    assert(coordinate(ws,se)==end) by {
        if (ss as int) + (len as int) < (SEQ_SPACE as int) {}else{}
        if ws<=ss{}else{}
    }
    assert(coordinate(ws,we)==width);
    assert((ws==ss||before(ws,ss)) <==> start>=0);
    assert(before(ss,we) <==> start<width);
    assert(before(ws,se) <==> end>0);
    assert((se==we||before(se,we)) <==> end<=width);
    let os=if 0<diff(ws,ss)<SEQ_HALF as int{ws}else{ss};
    let oe=if before(we,se){we}else{se};
    let left=if start<0{0}else{start};let right=if end>width{width}else{end};
    assert(coordinate(ws,os)==left);
    assert(coordinate(ws,oe)==right);
    assert(0<=left<=right<=width);
    assert(0<=left-start<=right-start<=len);
    assert(diff(os,ss)==left-start);
    assert(diff(oe,ss)==right-start);
    assert(diff(os,ws)==left);
    if ss==ws && (len as int)<=width {
        assert(start==0 && left==0 && right==len as int);
    }
}
/// tcp.rs:1745-1775 bounds ACK by QUEUED bytes, not by highest sent.
/// This proves safe dequeue without asserting the false RFC SND.NXT bound.
pub proof fn ack_queue_guard(base:u64,ack:u64,queued:usize,syn:bool,fin:bool)
    requires base<SEQ_SPACE,ack<SEQ_SPACE,queued<=65535,!(syn&&fin),
        !before(ack,serial_add(base,if syn{1}else{0})),
        !(0 < diff(ack,serial_add(base,(queued as int)+(if syn||fin{1int}else{0int}))) < (SEQ_HALF as int)),
    ensures offset_ok(ack,serial_add(base,if syn{1}else{0})),
        diff(ack,serial_add(base,if syn{1int}else{0int})) <= (queued as int)+(if fin{1int}else{0int}),
{
    let first=serial_add(base,if syn{1int}else{0int});
    let last=serial_add(base,(queued as int)+(if syn||fin{1int}else{0int}));
    let distance=diff(ack,first);
    let width=(queued as int)+(if fin{1int}else{0int});
    assert(0<=distance<(SEQ_HALF as int));
    assert(diff(last,first)==width);
    if distance>width{
        assert(diff(ack,last)==distance-width) by {
            if first<=ack{}else{}
            if first<=last{}else{}
            if last<=ack{}else{}
        }
        assert(false);
    }
}
}
