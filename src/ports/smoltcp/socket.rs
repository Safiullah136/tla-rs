//! Runnable decoding of pinned socket/tcp.rs: synchronous IPv4 medium-ip,
//! no congestion control, no timestamps, no scaling/segmentation offload.
//! Reply payloads refer to stable TX storage; no handler allocates or clones it.
#![verifier::deprecated_postcondition_mut_ref_style(false)]
use vstd::prelude::*;
use super::types::*;
use super::ring::Ring;
use super::assembler::Assembler;
use super::timer::*;
verus! {
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum IoError { InvalidState, Finished }
#[derive(Copy, Clone, Debug)]
pub struct Reply {
    pub src: Endpoint, pub dst: Endpoint, pub seq: u64, pub ack: Option<u64>,
    pub control: Control, pub window: u32, pub mss: Option<u16>,
    pub sack_permitted: bool, pub sack: Option<(u64,u64)>,
    pub payload_offset: usize, pub payload_len: usize, pub keepalive: bool,
}
#[derive(Copy,Clone,Debug)]
enum GateDecision { Continue, Stop(Option<Reply>) }
#[derive(Copy,Clone,Debug)]
struct PayloadWindow { ws:u64,skip:usize,offset:usize,len:usize }
#[derive(Copy,Clone,Debug)]
enum WindowDecision { Continue(PayloadWindow),Stop(Option<Reply>) }
/// Ghost projection is read from physical fields; it never drives transitions.
pub struct SocketView {
    pub state: TcpState, pub tuple: Option<Tuple>,
    pub snd_una: u64, pub transmit_cursor: u64, pub queued: Seq<u8>,
    pub physical_receive_base: u64, pub application_receive_base: u64,
    pub next_ack: u64, pub fin_consumed: bool, pub readable: Seq<u8>,
    pub ranges: Seq<(nat,nat)>, pub pending: Map<int,u8>,
}
pub struct Socket {
    pub state: TcpState, pub tuple: Option<Tuple>, pub listen_endpoint: Endpoint,
    pub local_seq_no: u64, pub remote_seq_no: u64, pub remote_last_seq: u64,
    pub remote_last_ack: Option<u64>, pub remote_last_win: u32, pub remote_win_len: usize,
    pub remote_mss: usize, pub remote_has_sack: bool, pub remote_last_ts: Option<u64>,
    pub local_rx_last_seq: Option<u64>, pub local_rx_last_ack: Option<u64>, pub local_rx_dup_acks: u8,
    pub rx_fin_received: bool, pub rx: Ring, pub tx: Ring, pub assembler: Assembler,
    pub challenge_ack_timer: u64, pub ack_delay: Option<u64>, pub ack_delay_timer: AckDelay,
    pub timer: Timer, pub rtt: Rtt, pub pending_fast_retransmit: bool, pub nagle: bool,
    pub initial_seq: u64, pub keep_alive: Option<u64>, pub keep_alive_at: Option<u64>, pub timeout: Option<u64>,
}
impl Socket {
    pub open spec fn valid(&self) -> bool {
        self.rx.valid() && self.tx.valid() && self.assembler.valid() && self.rtt.valid()
        && self.local_seq_no < SEQ_SPACE && self.remote_seq_no < SEQ_SPACE && self.remote_last_seq < SEQ_SPACE
        && self.initial_seq < SEQ_SPACE && self.remote_win_len <= 65535 && self.remote_last_win <= 65535
        && 48 <= self.remote_mss <= 65535
        && (self.remote_last_ack.is_some() ==> self.remote_last_ack.unwrap() < SEQ_SPACE)
        && (self.local_rx_last_ack.is_some() ==> self.local_rx_last_ack.unwrap() < SEQ_SPACE)
        && (self.local_rx_last_seq.is_some() ==> self.local_rx_last_seq.unwrap() < SEQ_SPACE)
        && (self.remote_last_ts.is_some() ==> self.remote_last_ts.unwrap() <= 1000000000)
        && (self.keep_alive.is_some() ==> self.keep_alive.unwrap() <= 1000000000)
        && (self.timeout.is_some() ==> self.timeout.unwrap() <= 1000000000)
        && (self.ack_delay.is_some() ==> self.ack_delay.unwrap() <= 1000000000)
        && (match self.timer { Timer::ZeroWindowProbe(_,d) => d <= 60000, _ => true })
        && self.assembler.bounded(self.rx.bytes.len()-self.rx.len)
    }
    /// A physical view, not an RFC reconstruction: FIN is already included in
    /// remote_seq_no, whereas ring read count is only application bytes.
    pub open spec fn receive_view(&self) -> Seq<u8> { self.rx.view() }
    pub open spec fn transmit_view(&self) -> Seq<u8> { self.tx.view() }
    pub open spec fn view(&self) -> SocketView {
        SocketView {
            state: self.state, tuple: self.tuple, snd_una: self.local_seq_no,
            transmit_cursor: self.remote_last_seq, queued: self.tx.view(),
            physical_receive_base: self.remote_seq_no,
            application_receive_base: if self.rx_fin_received {
                serial_add(self.remote_seq_no,(SEQ_SPACE as int)-1)
            } else { self.remote_seq_no },
            next_ack: serial_add(self.remote_seq_no,self.rx.len as int),
            fin_consumed: self.rx_fin_received, readable: self.rx.view(),
            ranges: Seq::new(self.assembler.len as nat, |i:int|
                (self.assembler.ranges@[i].left as nat,self.assembler.ranges@[i].right as nat)),
            pending: Map::new(Seq::new(self.rx.bytes.len() as nat,|i:int|i).to_set().filter(
                    |off:int| self.assembler.present(off)),
                |off:int| self.rx.bytes@[self.rx.physical(self.rx.len as int+off)]),
        }
    }
    pub fn new(rxcap: usize, txcap: usize) -> (s: Socket)
        requires 0 < rxcap < 65536, 0 < txcap < 65536,
        ensures s.valid(), s.state == TcpState::Closed, s.rx.len == 0, s.tx.len == 0,
    {
        Socket { state: TcpState::Closed, tuple: None, listen_endpoint: Endpoint {addr:0,port:0},
            local_seq_no:0,remote_seq_no:0,remote_last_seq:0,remote_last_ack:None,remote_last_win:0,
            remote_win_len:0,remote_mss:536,remote_has_sack:false,remote_last_ts:None,
            local_rx_last_seq:None,local_rx_last_ack:None,local_rx_dup_acks:0,rx_fin_received:false,
            rx:Ring::new(rxcap),tx:Ring::new(txcap),assembler:Assembler::new(),challenge_ack_timer:0,
            ack_delay:Some(10),ack_delay_timer:AckDelay::Idle,timer:Timer::Idle,rtt:Rtt::new(),
            pending_fast_retransmit:false,nagle:true,initial_seq:10000,keep_alive:None,keep_alive_at:None,timeout:None }
    }
    pub fn reset(&mut self)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).state == TcpState::Closed, final(self).tuple.is_none(), final(self).rx.len == 0, final(self).tx.len == 0,
    {
        self.state=TcpState::Closed; self.timer=Timer::Idle; self.keep_alive_at=None; self.rtt=Rtt::new();
        self.assembler.clear(); self.tx.clear(); self.rx.clear(); self.rx_fin_received=false;
        self.listen_endpoint=Endpoint {addr:0,port:0}; self.tuple=None;
        self.local_seq_no=0; self.remote_seq_no=0; self.remote_last_seq=0; self.remote_last_ack=None;
        self.remote_last_win=0; self.remote_win_len=0; self.remote_mss=536; self.remote_last_ts=None;
        self.ack_delay_timer=AckDelay::Idle; self.challenge_ack_timer=0;
        // Other fields are deliberately retained: pinned reset does not clear them.
    }
    pub fn listen(&mut self, endpoint: Endpoint) -> (ok: bool)
        requires old(self).valid(),
        ensures final(self).valid(), ok ==> final(self).state == TcpState::Listen && final(self).listen_endpoint == endpoint,
    {
        if endpoint.port==0 { return false; }
        if self.state==TcpState::Listen && self.listen_endpoint==endpoint { return true; }
        if self.state!=TcpState::Closed && self.state!=TcpState::TimeWait { return false; }
        self.reset(); self.listen_endpoint=endpoint; self.state=TcpState::Listen; true
    }
    pub fn connect(&mut self, tuple: Tuple) -> (ok: bool)
        requires old(self).valid(),
        ensures final(self).valid(), ok ==> final(self).state == TcpState::SynSent && final(self).tuple == Some(tuple),
    {
        if (self.state!=TcpState::Closed && self.state!=TcpState::TimeWait) || tuple.local.port==0 || tuple.local.addr==0 || tuple.remote.port==0 || tuple.remote.addr==0 { return false; }
        self.reset(); self.tuple=Some(tuple); self.state=TcpState::SynSent;
        self.local_seq_no=self.initial_seq; self.remote_last_seq=self.local_seq_no; true
    }
    pub fn close(&mut self)
        ensures final(self).state == match old(self).state {
            TcpState::Listen | TcpState::SynSent => TcpState::Closed,
            TcpState::SynReceived | TcpState::Established => TcpState::FinWait1,
            TcpState::CloseWait => TcpState::LastAck, _ => old(self).state },
    {
        self.state=match self.state {
            TcpState::Listen|TcpState::SynSent=>TcpState::Closed,
            TcpState::SynReceived|TcpState::Established=>TcpState::FinWait1,
            TcpState::CloseWait=>TcpState::LastAck, _=>self.state };
    }
    pub fn abort(&mut self) ensures final(self).state == TcpState::Closed, { self.state=TcpState::Closed; }
    pub open spec fn accepts_spec(&self,src:Endpoint,dst:Endpoint,seg:&Segment)->bool {
        self.state != TcpState::Closed
            && !(self.state == TcpState::Listen && (seg.ack.is_some() || seg.control == Control::Rst))
            && match self.tuple { Some(t) => src == t.remote && dst == t.local,
                None => (self.listen_endpoint.addr == 0 || dst.addr == self.listen_endpoint.addr)
                    && dst.port != 0 && dst.port == self.listen_endpoint.port }
    }
    pub open spec fn inside_spec(&self,seg:&Segment)->bool {
        let ws=serial_add(self.remote_seq_no,self.rx.len as int);
        let we=match self.remote_last_ack {Some(a)=>serial_add(a,self.remote_last_win as int),None=>ws};
        super::window::source_inside(ws,we,seg.seq,serial_add(seg.seq,seg.payload.len() as int))
    }
    pub open spec fn established_ack_spec(&self,src:Endpoint,dst:Endpoint,seg:&Segment)->bool {
        self.state==TcpState::Established && self.accepts_spec(src,dst,seg)
            && seg.control==Control::None && seg.payload.len()==0 && seg.ack.is_some()
            && !before(seg.ack.unwrap(),self.local_seq_no)
            && !(0<diff(seg.ack.unwrap(),serial_add(self.local_seq_no,self.tx.len as int))<(SEQ_HALF as int))
            && self.inside_spec(seg)
    }
    pub open spec fn ack_admissible_spec(&self,seg:&Segment)->bool {
        let syn=self.state==TcpState::SynSent || self.state==TcpState::SynReceived;
        let fin=self.state==TcpState::FinWait1 || self.state==TcpState::LastAck || self.state==TcpState::Closing;
        match (self.state,seg.control,seg.ack) {
            (TcpState::SynSent,Control::Rst,None)=>false,
            (TcpState::SynSent,Control::Rst,Some(a))=>a==serial_add(self.local_seq_no,1),
            (_,Control::Rst,_)=>true,
            (TcpState::Listen,_,None)=>true,
            (TcpState::Listen,_,Some(_))=>false,
            (TcpState::SynSent,Control::Syn,Some(a))=>a==serial_add(self.local_seq_no,1),
            (TcpState::SynSent,Control::Syn,None)=>true,
            (TcpState::SynSent,_,_)=>false,
            (_,_,None)=>false,
            (TcpState::SynReceived,_,Some(a))=>a==serial_add(self.local_seq_no,1),
            (_,_,Some(a))=>!before(a,serial_add(self.local_seq_no,if syn{1int}else{0int}))
                && !(0<diff(a,serial_add(self.local_seq_no,(self.tx.len as int)+(if syn||fin{1int}else{0int})))<(SEQ_HALF as int)),
        }
    }
    pub open spec fn in_order_data_spec(&self,src:Endpoint,dst:Endpoint,seg:&Segment)->bool {
        (self.state==TcpState::Established || self.state==TcpState::CloseWait)
            && self.accepts_spec(src,dst,seg) && self.inside_spec(seg)
            && (seg.control==Control::None || seg.control==Control::Psh)
            && seg.ack==Some(self.local_seq_no) && self.assembler.len==0
            && seg.seq==serial_add(self.remote_seq_no,self.rx.len as int)
            && 0<seg.payload.len()<=self.rx.bytes.len()-self.rx.len
            && self.remote_last_ack.is_some()
            && seg.payload.len()<=diff(serial_add(self.remote_last_ack.unwrap(),self.remote_last_win as int),seg.seq)
            && !before(self.remote_last_seq,self.local_seq_no)
    }
    pub fn accepts(&self, src: Endpoint, dst: Endpoint, seg: &Segment) -> (ok: bool)
        ensures ok == self.accepts_spec(src,dst,seg),
    {
        if self.state==TcpState::Closed { return false; }
        if self.state==TcpState::Listen && (seg.ack.is_some() || seg.control==Control::Rst) { return false; }
        match self.tuple { Some(t)=>src==t.remote && dst==t.local,
            None=>(self.listen_endpoint.addr==0 || dst.addr==self.listen_endpoint.addr) && dst.port!=0 && dst.port==self.listen_endpoint.port }
    }
    pub fn next_ack(&self) -> (a: u64)
        requires self.valid(),
        ensures a < SEQ_SPACE, a as int == (self.remote_seq_no as int + self.rx.len as int) % SEQ_SPACE as int,
    { seq_add(self.remote_seq_no,self.rx.len) }
    pub fn window(&self) -> (w: u32)
        requires self.valid(),
        ensures w as int == self.rx.bytes.len() - self.rx.len,
    { (self.rx.bytes.len()-self.rx.len) as u32 }
    pub fn ack_pending(&self) -> (p: bool)
        requires self.valid(),
        ensures p == (self.remote_last_ack.is_some() && before(self.remote_last_ack.unwrap(),(self.remote_seq_no as int + self.rx.len as int) as u64 % SEQ_SPACE)),
    { match self.remote_last_ack {None=>false,Some(a)=>seq_lt(a,self.next_ack())} }
    pub fn ack_reply(&mut self, src: Endpoint, dst: Endpoint) -> (r: Reply)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).remote_last_ack == r.ack, final(self).remote_last_win == r.window,
            r.control == Control::None, r.payload_len == 0, r.seq == old(self).remote_last_seq,
            !r.keepalive, r.ack==Some(serial_add(old(self).remote_seq_no,old(self).rx.len as int)),
            r.window as int==old(self).rx.bytes.len()-old(self).rx.len,
            *final(self) == (Socket {remote_last_ack:r.ack,remote_last_win:r.window,..*old(self)}),
    {
        let ack=self.next_ack(); let win=self.window(); self.remote_last_ack=Some(ack); self.remote_last_win=win;
        let mut sack=None;
        if self.remote_has_sack && self.assembler.len>0 {
            let mut idx=0;
            if let Some(last)=self.local_rx_last_seq {
                let mut i=0;
                while i<self.assembler.len
                    invariant self.valid(), i <= self.assembler.len, idx < self.assembler.len,
                        ack<SEQ_SPACE,
                    decreases self.assembler.len-i,
                {
                    let range=self.assembler.ranges[i];
                    let left=seq_add(ack,range.left); let right=seq_add(ack,range.right);
                    if seq_le(left,last) && seq_ge(right,last) { idx=i; break; } i+=1;
                }
            }
            let range=self.assembler.ranges[idx]; sack=Some((seq_add(ack,range.left),seq_add(ack,range.right)));
        }
        Reply {src:dst,dst:src,seq:self.remote_last_seq,ack:Some(ack),control:Control::None,window:win,
            mss:None,sack_permitted:false,sack,payload_offset:0,payload_len:0,keepalive:false}
    }
    pub fn challenge(&mut self, now: u64, src: Endpoint, dst: Endpoint) -> (r: Option<Reply>)
        requires old(self).valid(), now <= 1000000000,
        ensures final(self).valid(), r.is_some() <==> now >= old(self).challenge_ack_timer,
            r.is_some() ==> final(self).challenge_ack_timer == now + 1000,
            *final(self) == (Socket {remote_last_ack:final(self).remote_last_ack,remote_last_win:final(self).remote_last_win,
                challenge_ack_timer:final(self).challenge_ack_timer,..*old(self)}),
            r.is_some() ==> r.unwrap().payload_len==0 && !r.unwrap().keepalive
                && r.unwrap().control==Control::None,
    {
        if now<self.challenge_ack_timer {return None;}
        self.challenge_ack_timer=now+1000; Some(self.ack_reply(src,dst))
    }
    pub fn rst_reply(src: Endpoint,dst: Endpoint,seg: &Segment) -> (r: Reply)
        requires seg.seq < SEQ_SPACE, seg.payload.len() < 65536,
        ensures r.control == Control::Rst, r.seq == seg.ack.unwrap_or(0), r.payload_len == 0,
            !r.keepalive,
    {
        let ack=if seg.control==Control::Syn && seg.ack.is_none() {Some(seq_add(seg.seq,seg.payload.len()+1))} else {None};
        Reply {src:dst,dst:src,seq:seg.ack.unwrap_or(0),ack,control:Control::Rst,window:0,mss:None,
            sack_permitted:false,sack:None,payload_offset:0,payload_len:0,keepalive:false}
    }
    pub fn send(&mut self,data: &Vec<u8>) -> (r: Result<usize,IoError>)
        requires old(self).valid(),
        ensures final(self).valid(), r.is_ok() ==> final(self).tx.view() == old(self).tx.view() + data@.take(r.unwrap() as int),
            r.is_err() ==> final(self).tx.view() == old(self).tx.view(),
            final(self).state==old(self).state,final(self).tuple==old(self).tuple,
            final(self).remote_seq_no==old(self).remote_seq_no,final(self).rx_fin_received==old(self).rx_fin_received,
            final(self).rx.image()==old(self).rx.image(),
            final(self).local_seq_no==old(self).local_seq_no,final(self).remote_last_seq==old(self).remote_last_seq,
            final(self).remote_last_ack==old(self).remote_last_ack,final(self).remote_last_win==old(self).remote_last_win,
            final(self).tx.head==old(self).tx.head,
            final(self).remote_win_len==old(self).remote_win_len,
            final(self).assembler.len==old(self).assembler.len,final(self).assembler.ranges@==old(self).assembler.ranges@,
            r.is_ok() ==> r.unwrap()<=data.len() && r.unwrap()<=old(self).tx.bytes.len()-old(self).tx.len,
            r.is_ok() ==> old(self).state==TcpState::Established || old(self).state==TcpState::CloseWait,
    {
        if self.state!=TcpState::Established && self.state!=TcpState::CloseWait {return Err(IoError::InvalidState);}
        let n=min_usize(data.len(),self.tx.bytes.len()-self.tx.len);
        let old_len=self.tx.len; let ghost before=self.tx.view();
        let mut i=0;
        while i<n
            invariant self.valid(), i<=n, n<=self.tx.bytes.len()-self.tx.len, self.tx.len==old_len,
                forall|k:int| 0<=k<i ==> self.tx.bytes@[self.tx.physical(old_len as int+k)]==data@[k],
                self.tx.view()==before,
                n<=data.len(), self.tx.head==old(self).tx.head,
                *self == (Socket {tx:self.tx,..*old(self)}),
            decreases n-i,
        {self.tx.write_unallocated_byte(i,data[i]);i+=1;}
        self.tx.enqueue_unallocated(n);
        assert(self.tx.view() =~= before + data@.take(n as int));
        if n>0 {
            if old_len==0 {self.remote_last_ts=None;}
            if self.remote_win_len==0 && self.timer==Timer::Idle {self.timer=Timer::ZeroWindowProbe(self.rtt.rto,self.rtt.rto);}
        }
        Ok(n)
    }
    pub fn recv(&mut self,out: &mut Vec<u8>) -> (r: Result<usize,IoError>)
        requires old(self).valid(),
        ensures final(self).valid(), final(out).len()==old(out).len(),
            r.is_ok() ==> final(self).rx.view()==old(self).rx.view().skip(r.unwrap() as int)
                && final(out)@.take(r.unwrap() as int)==old(self).rx.view().take(r.unwrap() as int)
                && final(self).remote_seq_no as int==(old(self).remote_seq_no as int+r.unwrap() as int)%SEQ_SPACE as int,
            final(self).state==old(self).state,final(self).tuple==old(self).tuple,
            final(self).rx_fin_received==old(self).rx_fin_received,final(self).tx.image()==old(self).tx.image(),
            final(self).local_seq_no==old(self).local_seq_no,final(self).remote_last_seq==old(self).remote_last_seq,
            final(self).remote_last_ack==old(self).remote_last_ack,final(self).remote_last_win==old(self).remote_last_win,
            final(self).remote_win_len==old(self).remote_win_len,
            final(self).assembler.len==old(self).assembler.len,final(self).assembler.ranges@==old(self).assembler.ranges@,
            final(self).rx.bytes@==old(self).rx.bytes@,
            r.is_ok() ==> r.unwrap()<=old(self).rx.len && r.unwrap()<=old(out).len(),
            r.is_err() ==> final(self).rx.image()==old(self).rx.image() && final(out)@==old(out)@
                && final(self).remote_seq_no==old(self).remote_seq_no,
    {
        let open=self.state==TcpState::Established || self.state==TcpState::FinWait1 || self.state==TcpState::FinWait2 || self.rx.len>0;
        if !open {return Err(if self.rx_fin_received {IoError::Finished}else{IoError::InvalidState});}
        let n=min_usize(out.len(),self.rx.len); let mut i=0;
        while i<n
            invariant self.valid(), out.len()==old(out).len(), i<=n, n<=out.len(),n<=self.rx.len,
                forall|k:int| 0<=k<i ==> out@[k]==self.rx.view()[k],
            decreases n-i,
        {let b=self.rx.get(i);out.set(i,b);i+=1;}
        self.rx.dequeue(n); self.remote_seq_no=seq_add(self.remote_seq_no,n); Ok(n)
    }
    fn idle_timer(&mut self,now:u64)
        requires old(self).valid(),now<=1000000000,
        ensures final(self).valid(),
            *final(self)==(Socket {timer:Timer::Idle,keep_alive_at:match old(self).keep_alive {
                Some(d)=>Some((now+d) as u64),None=>None},..*old(self)}),
    {self.timer=Timer::Idle;self.keep_alive_at=match self.keep_alive {Some(d)=>Some(now+d),None=>None};}
    fn retransmit_timer(&mut self,now:u64)
        requires old(self).valid(), now<=1000000000,
        ensures final(self).valid(),
            *final(self)==(Socket {timer:if matches!(old(self).timer,Timer::Close(_)) {old(self).timer}
                else {Timer::Retransmit((now+old(self).rtt.rto) as u64)},..*old(self)}),
    {if !matches!(self.timer,Timer::Close(_)) {self.timer=Timer::Retransmit(now+self.rtt.rto);}}
    /// Literal pinned first-stage ACK validation (tcp.rs:1679-1777).
    #[inline]
    fn ack_gate(&mut self,now:u64,src:Endpoint,dst:Endpoint,seg:&Segment,sent_syn:bool,sent_fin:bool)->(r:GateDecision)
        requires old(self).valid(),now<=1000000000,seg.seq<SEQ_SPACE,seg.payload.len()<65536,
            sent_syn==(old(self).state==TcpState::SynSent || old(self).state==TcpState::SynReceived),
            sent_fin==(old(self).state==TcpState::FinWait1 || old(self).state==TcpState::LastAck || old(self).state==TcpState::Closing),
        ensures final(self).valid(),
            (r is Continue) <==> old(self).ack_admissible_spec(seg),
            r is Continue ==> *final(self)==*old(self),
            *final(self)==(Socket {remote_last_ack:final(self).remote_last_ack,remote_last_win:final(self).remote_last_win,
                challenge_ack_timer:final(self).challenge_ack_timer,..*old(self)}),
            match r {GateDecision::Continue=>true,GateDecision::Stop(reply)=>reply.is_some() ==>
                reply.unwrap().payload_len==0 && !reply.unwrap().keepalive
                    && (reply.unwrap().control==Control::None || reply.unwrap().control==Control::Rst)},
    {
        let control_len=if sent_syn || sent_fin {1usize}else{0usize};
        match (self.state,seg.control,seg.ack) {
            (TcpState::SynSent,Control::Rst,None)=>return GateDecision::Stop(None),
            (TcpState::SynSent,Control::Rst,Some(a))=>{if a!=seq_add(self.local_seq_no,1){return GateDecision::Stop(None);}},
            (_,Control::Rst,_)=>{},
            (TcpState::Listen,_,None)=>{},
            (TcpState::Listen,_,Some(_))=>return GateDecision::Stop(None),
            (TcpState::SynSent,Control::Syn,Some(a))=>{if a!=seq_add(self.local_seq_no,1){return GateDecision::Stop(Some(Self::rst_reply(src,dst,seg)));}},
            (TcpState::SynSent,Control::Syn,None)=>{},
            (TcpState::SynSent,Control::None,Some(a))=>{if a==seq_add(self.local_seq_no,1){return GateDecision::Stop(None);}return GateDecision::Stop(Some(Self::rst_reply(src,dst,seg)));},
            (TcpState::SynSent,_,_)=>return GateDecision::Stop(None),
            (_,_,None)=>return GateDecision::Stop(None),
            (TcpState::SynReceived,_,Some(a))=>{if a!=seq_add(self.local_seq_no,1){return GateDecision::Stop(Some(Self::rst_reply(src,dst,seg)));}},
            (_,_,Some(a))=>{
                let min=seq_add(self.local_seq_no,if sent_syn {1}else{0});
                let max=seq_add(self.local_seq_no,self.tx.len+control_len);
                if seq_lt(a,min){return GateDecision::Stop(None);}
                if seq_gt(a,max){return GateDecision::Stop(self.challenge(now,src,dst));}
            }
        }
        GateDecision::Continue
    }
    /// Port retains upstream acceptance and state/control catch-all, including
    /// in-window non-exact RST reset and silent synchronized SYN drop.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(1000)]
    pub fn process(&mut self,now:u64,src:Endpoint,dst:Endpoint,seg:&Segment) -> (r:Option<Reply>)
        requires old(self).valid(), now<=1000000000, seg.seq<SEQ_SPACE, seg.payload.len()<65536,
            seg.window<=65535, seg.window_scale.is_none(),
            seg.ack.is_some() ==> seg.ack.unwrap()<SEQ_SPACE,
            old(self).rtt.timestamp.is_some() ==> old(self).rtt.timestamp.unwrap().0<=now,
            old(self).rtt.timestamp.is_some() ==> now-old(self).rtt.timestamp.unwrap().0 <= 536870911,
            old(self).keep_alive.is_some() ==> old(self).keep_alive.unwrap()<=1000000000,
            // Honest serial domain: excludes only the ambiguous antipodal band.
            diff(seg.seq,serial_add(old(self).remote_seq_no,old(self).rx.len as int))<(SEQ_HALF as int)-65536
                || diff(seg.seq,serial_add(old(self).remote_seq_no,old(self).rx.len as int))>(SEQ_HALF as int)+65536,
            old(self).state != TcpState::Listen && old(self).state != TcpState::SynSent
                && old(self).remote_last_ack.is_some() ==> diff(
                    serial_add(old(self).remote_last_ack.unwrap(),old(self).remote_last_win as int),
                    serial_add(old(self).remote_seq_no,old(self).rx.len as int))
                    <= old(self).rx.bytes.len()-old(self).rx.len,
        ensures final(self).valid(),
            r.is_some() ==> r.unwrap().payload_len == 0 && !r.unwrap().keepalive
                && (r.unwrap().control == Control::None || r.unwrap().control == Control::Rst),
            old(self).rx.len <= final(self).rx.len,
            final(self).rx.view().take(old(self).rx.len as int) == old(self).rx.view(),
            final(self).tx.len <= old(self).tx.len,
            final(self).tx.view() == old(self).tx.view().skip((old(self).tx.len-final(self).tx.len) as int),
            final(self).rx.bytes.len()==old(self).rx.bytes.len(),final(self).tx.bytes.len()==old(self).tx.bytes.len(),
            seg.control==Control::Syn && old(self).state!=TcpState::Listen && old(self).state!=TcpState::SynSent
                ==> final(self).state==old(self).state && final(self).tuple==old(self).tuple
                    && final(self).rx.image()==old(self).rx.image() && final(self).tx.image()==old(self).tx.image()
                    && final(self).local_seq_no==old(self).local_seq_no && final(self).remote_seq_no==old(self).remote_seq_no
                    && final(self).remote_last_seq==old(self).remote_last_seq,
            seg.control==Control::Rst && old(self).state!=TcpState::Listen && old(self).state!=TcpState::SynSent
                && old(self).accepts_spec(src,dst,seg) && old(self).inside_spec(seg)
                ==> final(self).tuple.is_none() && final(self).state==if old(self).state==TcpState::SynReceived
                    && old(self).listen_endpoint.port!=0 {TcpState::Listen}else{TcpState::Closed},
            old(self).established_ack_spec(src,dst,seg)
                ==> final(self).state==TcpState::Established && final(self).tuple==old(self).tuple && r.is_none()
                    && final(self).local_seq_no==seg.ack.unwrap()
                    && final(self).tx.len as int==old(self).tx.len as int-diff(seg.ack.unwrap(),old(self).local_seq_no)
                    && final(self).tx.view()==old(self).tx.view().skip(diff(seg.ack.unwrap(),old(self).local_seq_no))
                    && final(self).rx.image()==old(self).rx.image() && final(self).remote_seq_no==old(self).remote_seq_no
                    && final(self).remote_win_len==seg.window as usize
                    && final(self).remote_last_ack==old(self).remote_last_ack && final(self).remote_last_win==old(self).remote_last_win
                    && final(self).rx_fin_received==old(self).rx_fin_received
                    && final(self).remote_last_seq==if before(old(self).remote_last_seq,seg.ack.unwrap()) {
                        seg.ack.unwrap()
                    }else{old(self).remote_last_seq},
            old(self).state==TcpState::Established && old(self).accepts_spec(src,dst,seg)
                && old(self).inside_spec(seg) && seg.control==Control::Syn && seg.ack==Some(old(self).local_seq_no)
                ==> r.is_none(),
            old(self).in_order_data_spec(src,dst,seg)
                ==> final(self).rx.view()==old(self).rx.view()+seg.payload@
                    && final(self).rx.len==old(self).rx.len+seg.payload.len()
                    && final(self).remote_seq_no==old(self).remote_seq_no && final(self).rx_fin_received==old(self).rx_fin_received
                    && final(self).state==old(self).state && final(self).tuple==old(self).tuple
                    && final(self).tx.image()==old(self).tx.image() && final(self).local_seq_no==old(self).local_seq_no
                    && final(self).remote_last_seq==old(self).remote_last_seq
                    && final(self).remote_last_ack==old(self).remote_last_ack && final(self).remote_last_win==old(self).remote_last_win
                    && final(self).remote_win_len==seg.window as usize
                    && r.is_none(),
    {
        proof {
            self.rx.view().lemma_take_len();
            self.tx.view().lemma_take_len();
            assert(self.tx.view().skip(0)==self.tx.view());
            seg.payload@.lemma_take_len();
        }
        // Host router uses accepts; direct callers must respect the same gate.
        if !self.accepts(src,dst,seg) {return None;}
        let sent_syn=matches!(self.state,TcpState::SynSent|TcpState::SynReceived);
        let sent_fin=matches!(self.state,TcpState::FinWait1|TcpState::LastAck|TcpState::Closing);
        match self.ack_gate(now,src,dst,seg,sent_syn,sent_fin) {
            GateDecision::Continue=>{},
            GateDecision::Stop(reply)=>return reply,
        }
        let ss=seg.seq;
        let (ws,skip,payload_offset,payload_len)=match self.receive_window(now,src,dst,seg,ss) {
            WindowDecision::Continue(w)=>(w.ws,w.skip,w.offset,w.len),
            WindowDecision::Stop(reply)=>return reply,
        };
        match self.process_control(now,src,dst,seg,ws,ss,sent_syn,sent_fin) {
            GateDecision::Continue=>{},
            GateDecision::Stop(reply)=>return reply,
        }
        self.receive_payload(now,src,dst,seg,skip,payload_offset,payload_len)
    }
    /// Literal advertised-window test, intersection, and out-of-window replies.
    #[inline]
    #[verifier::spinoff_prover]
    #[verifier::rlimit(100)]
    fn receive_window(&mut self,now:u64,src:Endpoint,dst:Endpoint,seg:&Segment,ss:u64) -> (r:WindowDecision)
        requires old(self).valid(),now<=1000000000,ss==seg.seq,ss<SEQ_SPACE,seg.payload.len()<65536,
            diff(ss,serial_add(old(self).remote_seq_no,old(self).rx.len as int))<(SEQ_HALF as int)-65536
                || diff(ss,serial_add(old(self).remote_seq_no,old(self).rx.len as int))>(SEQ_HALF as int)+65536,
            old(self).state!=TcpState::Listen && old(self).state!=TcpState::SynSent && old(self).remote_last_ack.is_some()
                ==> diff(serial_add(old(self).remote_last_ack.unwrap(),old(self).remote_last_win as int),
                    serial_add(old(self).remote_seq_no,old(self).rx.len as int))<=old(self).rx.bytes.len()-old(self).rx.len,
        ensures final(self).valid(),
            *final(self)==(Socket{local_rx_last_seq:final(self).local_rx_last_seq,
                remote_last_ack:final(self).remote_last_ack,remote_last_win:final(self).remote_last_win,
                timer:final(self).timer,challenge_ack_timer:final(self).challenge_ack_timer,..*old(self)}),
            (r is Continue) <==> old(self).state==TcpState::Listen || old(self).state==TcpState::SynSent || old(self).inside_spec(seg),
            r is Continue ==> *final(self)==(Socket{local_rx_last_seq:final(self).local_rx_last_seq,..*old(self)}),
            match r {WindowDecision::Stop(reply)=>reply.is_some() ==> reply.unwrap().payload_len==0
                    && !reply.unwrap().keepalive && reply.unwrap().control==Control::None,
                WindowDecision::Continue(w)=>w.ws==serial_add(old(self).remote_seq_no,old(self).rx.len as int)
                    && w.skip+w.len<=seg.payload.len() && w.offset+w.len<=old(self).rx.bytes.len()-old(self).rx.len
                    && (old(self).established_ack_spec(src,dst,seg) ==> w.len==0)
                    && (old(self).in_order_data_spec(src,dst,seg) ==> w.skip==0 && w.offset==0 && w.len==seg.payload.len())},
    {
        let ws=self.next_ack();
        let we=match self.remote_last_ack {Some(a)=>seq_add(a,self.remote_last_win as usize),None=>ws};
        let se=seq_add(ss,seg.payload.len());
        let mut skip=0;let mut payload_len=0;let mut payload_offset=0;
        if self.state!=TcpState::Listen && self.state!=TcpState::SynSent {
            let inside=if ss==se && se==seq_prev(ws) {false}
                else if ss==se && ws==we {ss==ws}
                else if ss==se {seq_le(ws,ss)&&seq_lt(ss,we)}
                else if ws==we {false}
                else {(seq_le(ws,ss)&&seq_lt(ss,we))||(seq_lt(ws,se)&&seq_le(se,we))};
            if !inside {
                if seg.control==Control::Rst {return WindowDecision::Stop(None);}
                if self.state==TcpState::TimeWait {self.timer=Timer::Close(now+10000);}
                if seg.payload.len()!=0 && matches!(seg.control,Control::None|Control::Psh|Control::Fin) {return WindowDecision::Stop(Some(self.ack_reply(src,dst)));}
                return WindowDecision::Stop(self.challenge(now,src,dst));
            }
            proof { super::window::clipped_guard(ws,we,ss,seg.payload.len(),(self.rx.bytes.len()-self.rx.len) as usize); }
            let os=if seq_gt(ws,ss){ws}else{ss};
            let oe=if seq_lt(we,se){we}else{se};
            skip=seq_sub(os,ss); let finish=seq_sub(oe,ss);
            payload_len=finish-skip;payload_offset=seq_sub(os,ws);
            self.local_rx_last_seq=Some(ss);
        }
        proof {
            if old(self).established_ack_spec(src,dst,seg) {
                assert(payload_len==0 && self.established_ack_spec(src,dst,seg));
            }
            if old(self).in_order_data_spec(src,dst,seg) {
                assert(skip==0 && payload_offset==0 && payload_len==seg.payload.len());
                assert(self.in_order_data_spec(src,dst,seg));
            }
        }
        WindowDecision::Continue(PayloadWindow{ws,skip,offset:payload_offset,len:payload_len})
    }
    /// Literal source state/control table followed by ACK/timer bookkeeping.
    #[inline]
    #[verifier::spinoff_prover]
    #[verifier::rlimit(300)]
    fn process_control(&mut self,now:u64,src:Endpoint,dst:Endpoint,seg:&Segment,
        ws:u64,ss:u64,sent_syn:bool,sent_fin:bool) -> (r:GateDecision)
        requires old(self).valid(),now<=1000000000,seg.seq<SEQ_SPACE,seg.payload.len()<65536,
            seg.window<=65535,seg.ack.is_some() ==> seg.ack.unwrap()<SEQ_SPACE,
            old(self).accepts_spec(src,dst,seg),old(self).ack_admissible_spec(seg),
            old(self).state!=TcpState::Listen && old(self).state!=TcpState::SynSent ==> old(self).inside_spec(seg),
            ws==serial_add(old(self).remote_seq_no,old(self).rx.len as int),ss==seg.seq,
            sent_syn==(old(self).state==TcpState::SynSent || old(self).state==TcpState::SynReceived),
            sent_fin==(old(self).state==TcpState::FinWait1 || old(self).state==TcpState::LastAck || old(self).state==TcpState::Closing),
            old(self).rtt.timestamp.is_some() ==> old(self).rtt.timestamp.unwrap().0<=now,
            old(self).rtt.timestamp.is_some() ==> now-old(self).rtt.timestamp.unwrap().0<=536870911,
        ensures final(self).valid(),final(self).rx==old(self).rx,final(self).assembler==old(self).assembler,
            final(self).tx.len<=old(self).tx.len,final(self).tx.bytes@==old(self).tx.bytes@,
            final(self).tx.view()==old(self).tx.view().skip((old(self).tx.len-final(self).tx.len) as int),
            match r {GateDecision::Continue=>true,GateDecision::Stop(reply)=>reply.is_some() ==>
                reply.unwrap().payload_len==0 && !reply.unwrap().keepalive && reply.unwrap().control==Control::None},
            seg.control==Control::Syn && old(self).state!=TcpState::Listen && old(self).state!=TcpState::SynSent
                ==> *final(self)==*old(self) && matches!(r,GateDecision::Stop(None)),
            seg.control==Control::Rst ==> final(self).tuple.is_none()
                && final(self).state==if old(self).state==TcpState::SynReceived && old(self).listen_endpoint.port!=0 {
                    TcpState::Listen
                }else{TcpState::Closed},
            old(self).established_ack_spec(src,dst,seg) ==> (
                r is Continue && final(self).state==TcpState::Established && final(self).tuple==old(self).tuple
                && final(self).local_seq_no==seg.ack.unwrap()
                && final(self).tx.len as int==old(self).tx.len as int-diff(seg.ack.unwrap(),old(self).local_seq_no)
                && final(self).tx.view()==old(self).tx.view().skip(diff(seg.ack.unwrap(),old(self).local_seq_no))
                && final(self).remote_seq_no==old(self).remote_seq_no && final(self).remote_win_len==seg.window as usize
                && final(self).remote_last_ack==old(self).remote_last_ack && final(self).remote_last_win==old(self).remote_last_win
                && final(self).rx_fin_received==old(self).rx_fin_received
                && final(self).remote_last_seq==if before(old(self).remote_last_seq,seg.ack.unwrap()) {
                    seg.ack.unwrap()
                }else{old(self).remote_last_seq}),
            old(self).in_order_data_spec(src,dst,seg) ==> (
                r is Continue && final(self).state==old(self).state && final(self).tuple==old(self).tuple
                && final(self).tx==old(self).tx && final(self).local_seq_no==old(self).local_seq_no
                && final(self).remote_seq_no==old(self).remote_seq_no && final(self).remote_last_seq==old(self).remote_last_seq
                && final(self).rx_fin_received==old(self).rx_fin_received && final(self).remote_win_len==seg.window as usize
                && final(self).remote_last_ack==old(self).remote_last_ack && final(self).remote_last_win==old(self).remote_last_win),
    {
        proof {
            self.tx.view().lemma_take_len();
            assert(self.tx.view().skip(0)==self.tx.view());
        }
        let mut ack_len=0;let mut ack_fin=false;let mut ack_all=false;
        if seg.control!=Control::Rst {
            if let Some(a)=seg.ack {
                proof { super::window::ack_queue_guard(self.local_seq_no,a,self.tx.len,sent_syn,sent_fin); }
                let start=seq_add(self.local_seq_no,if sent_syn {1}else{0});
                if seq_ge(a,start) {
                    ack_len=seq_sub(a,start);
                    if sent_fin && self.tx.len+1==ack_len {ack_len-=1;ack_fin=true;}
                    ack_all=seq_le(self.remote_last_seq,a);
                }
            }
        }
        let mut control=if seg.control==Control::Psh{Control::None}else{seg.control};
        if control==Control::Fin && seq_lt(ws,ss){control=Control::None;}
        match self.process_state(now,src,dst,seg,ss,control,ack_len,ack_fin) {
            GateDecision::Continue=>{},
            GateDecision::Stop(reply)=>return GateDecision::Stop(reply),
        }
        self.ack_bookkeeping(now,seg,ack_len,ack_all);
        GateDecision::Continue
    }
    /// Literal source queue, duplicate-ACK, RTT and timer commit.
    #[inline]
    #[verifier::spinoff_prover]
    #[verifier::rlimit(100)]
    fn ack_bookkeeping(&mut self,now:u64,seg:&Segment,ack_len:usize,ack_all:bool)
        requires old(self).valid(),now<=1000000000,seg.window<=65535,ack_len<=old(self).tx.len,
            seg.ack.is_some() ==> seg.ack.unwrap()<SEQ_SPACE,
            old(self).rtt.timestamp.is_some() ==> old(self).rtt.timestamp.unwrap().0<=now,
            old(self).rtt.timestamp.is_some() ==> now-old(self).rtt.timestamp.unwrap().0<=536870911,
        ensures final(self).valid(),
            *final(self)==(Socket{remote_last_ts:Some(now),remote_win_len:seg.window as usize,
                tx:final(self).tx,local_rx_last_ack:final(self).local_rx_last_ack,
                local_rx_dup_acks:final(self).local_rx_dup_acks,rtt:final(self).rtt,
                local_seq_no:final(self).local_seq_no,remote_last_seq:final(self).remote_last_seq,
                timer:final(self).timer,keep_alive_at:final(self).keep_alive_at,..*old(self)}),
            final(self).tx.len==old(self).tx.len-ack_len,final(self).tx.bytes@==old(self).tx.bytes@,
            final(self).tx.view()==old(self).tx.view().skip(ack_len as int),
            ack_len==0 ==> final(self).tx==old(self).tx,
            final(self).local_seq_no==if seg.ack.is_some(){seg.ack.unwrap()}else{old(self).local_seq_no},
            final(self).remote_last_seq==if seg.ack.is_some() && before(old(self).remote_last_seq,seg.ack.unwrap()) {
                seg.ack.unwrap()
            }else{old(self).remote_last_seq},
    {
        proof {
            self.tx.view().lemma_take_len();
            assert(self.tx.view().skip(0)==self.tx.view());
        }
        self.remote_last_ts=Some(now);let window_update=self.remote_win_len!=seg.window as usize;self.remote_win_len=seg.window as usize;
        if ack_len>0{self.tx.dequeue(ack_len);}
        if let Some(a)=seg.ack {
            if self.local_rx_last_ack==Some(a)&&seg.payload.len()==0&&seq_lt(a,self.remote_last_seq)&&!window_update {
                if self.local_rx_dup_acks<255{self.local_rx_dup_acks+=1;}
                if self.local_rx_dup_acks==3{self.timer=Timer::FastRetransmit;}
            }else{self.local_rx_dup_acks=0;self.local_rx_last_ack=Some(a);self.rtt.on_ack(now,a);}
            self.local_seq_no=a;if seq_lt(self.remote_last_seq,a){self.remote_last_seq=a;}
        }
        match self.timer {
            Timer::Retransmit(_)|Timer::FastRetransmit=>{if ack_all{self.idle_timer(now);}else if ack_len>0{self.retransmit_timer(now);}},
            Timer::Idle=>self.idle_timer(now), _=>{},
        }
        if self.remote_win_len==0&&self.tx.len!=0&&(self.timer==Timer::Idle||ack_len>0){self.timer=Timer::ZeroWindowProbe(now+self.rtt.rto,self.rtt.rto);}
        if self.remote_win_len!=0&&matches!(self.timer,Timer::ZeroWindowProbe(_, _)){self.idle_timer(now);}
    }
    /// The exhaustive pinned state/control table, including its silent catch-all.
    #[inline]
    fn process_state(&mut self,now:u64,src:Endpoint,dst:Endpoint,seg:&Segment,
        ss:u64,control:Control,ack_len:usize,ack_fin:bool) -> (r:GateDecision)
        requires old(self).valid(),now<=1000000000,ss==seg.seq,ss<SEQ_SPACE,
        ensures final(self).valid(),final(self).rx==old(self).rx,final(self).tx==old(self).tx,
            final(self).assembler==old(self).assembler,final(self).rtt==old(self).rtt,
            *final(self)==(Socket{state:final(self).state,tuple:final(self).tuple,
                local_seq_no:final(self).local_seq_no,remote_seq_no:final(self).remote_seq_no,
                remote_last_seq:final(self).remote_last_seq,remote_last_ack:final(self).remote_last_ack,
                remote_last_win:final(self).remote_last_win,remote_mss:final(self).remote_mss,
                remote_has_sack:final(self).remote_has_sack,timer:final(self).timer,
                keep_alive_at:final(self).keep_alive_at,rx_fin_received:final(self).rx_fin_received,
                challenge_ack_timer:final(self).challenge_ack_timer,..*old(self)}),
            match r {GateDecision::Continue=>true,GateDecision::Stop(reply)=>reply.is_some() ==>
                reply.unwrap().payload_len==0 && !reply.unwrap().keepalive && reply.unwrap().control==Control::None},
            control==Control::Syn && old(self).state!=TcpState::Listen && old(self).state!=TcpState::SynSent
                ==> *final(self)==*old(self) && matches!(r,GateDecision::Stop(None)),
            control==Control::Rst && old(self).state!=TcpState::Listen ==> final(self).tuple.is_none()
                && final(self).state==if old(self).state==TcpState::SynReceived && old(self).listen_endpoint.port!=0 {
                    TcpState::Listen
                }else{TcpState::Closed},
            control==Control::None && (old(self).state==TcpState::Established || old(self).state==TcpState::CloseWait)
                ==> *final(self)==*old(self) && r is Continue,
    {
        match (self.state,control) {
            (TcpState::Listen,Control::Rst)=>return GateDecision::Stop(None),
            (TcpState::SynReceived,Control::Rst) if self.listen_endpoint.port!=0=>{self.tuple=None;self.state=TcpState::Listen;return GateDecision::Stop(None);},
            (_,Control::Rst)=>{self.state=TcpState::Closed;self.tuple=None;return GateDecision::Stop(None);},
            (TcpState::Listen,Control::Syn)=>{
                if let Some(m)=seg.mss {if m!=0 {self.remote_mss=if m<48 {48}else{m as usize};}}
                self.tuple=Some(Tuple{local:dst,remote:src});self.local_seq_no=self.initial_seq;
                self.remote_seq_no=seq_add(ss,1);self.remote_last_seq=self.local_seq_no;
                self.remote_has_sack=seg.sack_permitted;
                self.state=TcpState::SynReceived;self.idle_timer(now);
            },
            (TcpState::SynReceived,Control::None)=>self.state=TcpState::Established,
            (TcpState::SynReceived,Control::Fin)|(TcpState::Established,Control::Fin)=>{
                self.remote_seq_no=seq_add(self.remote_seq_no,1);self.rx_fin_received=true;self.state=TcpState::CloseWait;
            },
            (TcpState::SynSent,Control::Syn)=>{
                if let Some(m)=seg.mss {if m!=0 {self.remote_mss=if m<48 {48}else{m as usize};}}
                self.remote_seq_no=seq_add(ss,1);self.remote_last_seq=seq_add(self.local_seq_no,1);self.remote_last_ack=Some(ss);
                self.remote_has_sack=seg.sack_permitted;
                self.state=if seg.ack.is_some(){TcpState::Established}else{TcpState::SynReceived};
            },
            (TcpState::Established,Control::None)=>{},
            (TcpState::FinWait1,Control::None)=>{if ack_fin{self.state=TcpState::FinWait2;}},
            (TcpState::FinWait1,Control::Fin)=>{
                self.remote_seq_no=seq_add(self.remote_seq_no,1);self.rx_fin_received=true;
                if ack_fin{self.state=TcpState::TimeWait;self.timer=Timer::Close(now+10000);}else{self.state=TcpState::Closing;}
            },
            (TcpState::FinWait2,Control::None)=>{},
            (TcpState::FinWait2,Control::Fin)=>{self.remote_seq_no=seq_add(self.remote_seq_no,1);self.rx_fin_received=true;self.state=TcpState::TimeWait;self.timer=Timer::Close(now+10000);},
            (TcpState::Closing,Control::None)=>{if ack_fin{self.state=TcpState::TimeWait;self.timer=Timer::Close(now+10000);}},
            (TcpState::CloseWait,Control::None)=>{},
            (TcpState::LastAck,Control::None)=>{if ack_fin{self.state=TcpState::Closed;self.tuple=None;}else if ack_len==0{return GateDecision::Stop(self.challenge(now,src,dst));}},
            _=>return GateDecision::Stop(None),
        }
        GateDecision::Continue
    }
    /// Literal bounded assembler insertion, physical RX writes, and delayed ACK.
    #[inline]
    fn receive_payload(&mut self,now:u64,src:Endpoint,dst:Endpoint,seg:&Segment,
        skip:usize,payload_offset:usize,payload_len:usize) -> (r:Option<Reply>)
        requires old(self).valid(),now<=1000000000,
            skip+payload_len<=seg.payload.len(),
            old(self).assembler.covers(payload_offset,payload_len,old(self).rx.bytes.len()-old(self).rx.len),
        ensures final(self).valid(),
            payload_len==0 ==> *final(self)==*old(self) && r.is_none(),
            *final(self)==(Socket{rx:final(self).rx,assembler:final(self).assembler,
                ack_delay_timer:final(self).ack_delay_timer,remote_last_ack:final(self).remote_last_ack,
                remote_last_win:final(self).remote_last_win,..*old(self)}),
            final(self).rx.bytes.len()==old(self).rx.bytes.len(),
            final(self).rx.head==old(self).rx.head,old(self).rx.len<=final(self).rx.len,
            final(self).rx.view().take(old(self).rx.len as int)==old(self).rx.view(),
            r.is_some() ==> r.unwrap().payload_len==0 && !r.unwrap().keepalive && r.unwrap().control==Control::None,
            old(self).assembler.len==0 && payload_offset==0 ==> (
                final(self).rx.view()==old(self).rx.view()+seg.payload@.subrange(skip as int,skip+payload_len)
                && final(self).rx.len==old(self).rx.len+payload_len && final(self).assembler.len==0
                && r.is_none() && final(self).remote_last_ack==old(self).remote_last_ack
                && final(self).remote_last_win==old(self).remote_last_win),
    {
        if payload_len==0{return None;}
        let was_empty=self.assembler.len==0;
        assert(self.assembler.covers(payload_offset,payload_len,self.rx.bytes.len()-self.rx.len));
        let contig=match self.assembler.add_then_remove_front(payload_offset,payload_len){Some(n)=>n,None=>return None};
        let ghost arrival=*self;
        assert(self.valid());
        let mut i=0;
        while i<payload_len
            invariant self.valid(), i<=payload_len,
                skip+payload_len<=seg.payload.len(),payload_offset+payload_len<=self.rx.bytes.len()-self.rx.len,
                contig<=self.rx.bytes.len()-self.rx.len,
                *self==(Socket {rx:self.rx,..arrival}),
                self.rx.head==arrival.rx.head,self.rx.len==arrival.rx.len,self.rx.bytes.len()==arrival.rx.bytes.len(),
                self.rx.view()==arrival.rx.view(),
                self.assembler.bounded(self.rx.bytes.len()-self.rx.len-(contig as int)),
                forall|k:int| 0<=k<i ==> #[trigger] self.rx.pending_byte(payload_offset as int+k)==seg.payload@[skip as int+k],
            decreases payload_len-i,
        {
            let ghost previous=self.rx;
            self.rx.write_unallocated_byte(payload_offset+i,seg.payload[skip+i]);
            assert forall|k:int| 0<=k<i+1 implies
                #[trigger] self.rx.pending_byte(payload_offset as int+k)==seg.payload@[skip as int+k] by {
                if k==i as int {}else{
                    assert(previous.pending_byte(payload_offset as int+k)==seg.payload@[skip as int+k]);
                    previous.physical_injective(previous.len as int+payload_offset as int+k,
                        previous.len as int+payload_offset as int+i as int);
                }
            }
            i+=1;
        }
        let ghost written=self.rx;
        if contig!=0{self.rx.enqueue_unallocated(contig);}
        proof {
            if old(self).assembler.len==0 && payload_offset==0 {
                assert(contig==payload_len);
                let appended=old(self).rx.view()+seg.payload@.subrange(skip as int,skip+payload_len);
                assert(self.rx.view().len()==appended.len());
                assert(self.rx.view().take(old(self).rx.len as int)==old(self).rx.view());
                assert forall|k:int| 0<=k<self.rx.view().len() implies
                    #[trigger] self.rx.view()[k]==appended[k] by {
                    if k<old(self).rx.len as int {}else{
                        assert(self.rx.view()[k]==written.pending_byte(k-old(self).rx.len as int));
                        assert(0<=(k-(old(self).rx.len as int))<(payload_len as int));
                        assert(written.pending_byte(payload_offset as int+(k-old(self).rx.len as int))
                            ==seg.payload@[skip as int+(k-old(self).rx.len as int)]);
                        assert(written.pending_byte(k-old(self).rx.len as int)
                            ==seg.payload@[skip as int+k-old(self).rx.len as int]);
                    }
                }
                assert(self.rx.view() =~= old(self).rx.view()+seg.payload@.subrange(skip as int,skip+payload_len));
            }
        }
        if let Some(delay)=self.ack_delay {
            if self.ack_pending(){self.ack_delay_timer=match self.ack_delay_timer {
                AckDelay::Idle=>AckDelay::Waiting(now+delay),
                AckDelay::Waiting(t)=>{let last=self.remote_last_ack.unwrap();if seq_lt(seq_add(last,self.remote_mss),self.next_ack()){AckDelay::Immediate}else{AckDelay::Waiting(t)}},
                AckDelay::Immediate=>AckDelay::Immediate};}
        }
        if self.assembler.len!=0||!was_empty{Some(self.ack_reply(src,dst))}else{None}
    }
    pub fn reply_byte(&self,r:&Reply,i:usize) -> (b:u8)
        requires self.tx.valid(),i<r.payload_len,
            !r.keepalive ==> r.payload_offset+r.payload_len<=self.tx.len,
        ensures r.keepalive ==> b==0,
    {if r.keepalive{0}else{self.tx.get(r.payload_offset+i)}}
    fn seq_to_transmit(&self,mss:usize) -> (yes:bool)
        requires self.valid(),
    {
        if self.pending_fast_retransmit&&self.tx.len>0{return true;}
        let flight=self.remote_last_seq!=self.local_seq_no;
        if matches!(self.state,TcpState::SynSent|TcpState::SynReceived)&&!flight{return true;}
        let end=seq_add(self.local_seq_no,min_usize(self.remote_win_len,self.tx.len));
        let max_send=if seq_ge(end,self.remote_last_seq){seq_sub(end,self.remote_last_seq)}else{0};
        let fin=matches!(self.state,TcpState::FinWait1|TcpState::Closing|TcpState::LastAck);
        let can_data=max_send!=0&&!(self.nagle&&flight&&max_send<mss&&!fin);
        can_data||(fin&&self.remote_last_seq==seq_add(self.local_seq_no,self.tx.len))
    }
    /// emit_success models the device enqueue result, not a native delegate.
    /// Pre-emit timer and fast-retransmit changes also occur on failed emits.
    #[verifier::rlimit(200)]
    pub fn dispatch(&mut self,now:u64,ip_mtu:usize,emit_success:bool,source_available:bool) -> (out:Option<Reply>)
        requires old(self).valid(),now<=1000000000,40<ip_mtu<=65575,
            old(self).rtt.count<255,
            old(self).keep_alive.is_some() ==> old(self).keep_alive.unwrap()<=1000000000,
            old(self).timeout.is_some() ==> old(self).timeout.unwrap()<=1000000000,
            offset_ok(old(self).remote_last_seq,old(self).local_seq_no),
            (matches!(old(self).state,TcpState::SynSent|TcpState::SynReceived|TcpState::Established|TcpState::FinWait1|TcpState::FinWait2)
                && old(self).remote_last_ack.is_some()) ==> offset_ok(
                    serial_add(old(self).remote_last_ack.unwrap(),old(self).remote_last_win as int),
                    serial_add(old(self).remote_seq_no,old(self).rx.len as int)),
        ensures final(self).valid(),
            out.is_some() ==> final(self).rx.view() == old(self).rx.view() && final(self).tx.view() == old(self).tx.view(),
            out.is_some() && !out.unwrap().keepalive && out.unwrap().payload_len > 0
                ==> out.unwrap().payload_offset+out.unwrap().payload_len <= final(self).tx.len,
    {
        let tuple=match self.tuple{None=>return None,Some(t)=>t};
        if !source_available{self.reset();return None;}
        if self.remote_last_ts.is_none(){self.remote_last_ts=Some(now);}
        let timed_out=match (self.remote_last_ts,self.timeout){(Some(t),Some(d))=>now>=t+d,_=>false};
        let retransmit=match self.timer{Timer::Retransmit(t)=>now>=t,Timer::FastRetransmit=>true,_=>false};
        if timed_out{self.state=TcpState::Closed;}
        else if retransmit{
            if matches!(self.timer,Timer::Retransmit(_)){self.remote_last_seq=self.local_seq_no;self.rtt.on_rto();}
            else{self.pending_fast_retransmit=true;}
            self.idle_timer(now);self.rtt.timestamp=None;
        }
        let mss=min_usize(ip_mtu-40,self.remote_mss);
        let seq_due=self.seq_to_transmit(mss);
        let ack_due=self.ack_pending()&&match self.ack_delay_timer{AckDelay::Waiting(t)=>now>=t,_=>true};
        let mut window_due=false;
        if !seq_due&&!ack_due&&matches!(self.state,TcpState::SynSent|TcpState::SynReceived|TcpState::Established|TcpState::FinWait1|TcpState::FinWait2){
            if let Some(last)=self.remote_last_ack{
                let edge=seq_add(last,self.remote_last_win as usize);let next=self.next_ack();
                let adjusted=seq_sub(edge,next);let new=self.window() as usize;
                window_due=new>0&&new/2>=adjusted;
            }
        }
        let keep_due=self.timer==Timer::Idle&&match self.keep_alive_at{Some(t)=>now>=t,None=>false};
        let probe_due=match self.timer{Timer::ZeroWindowProbe(t,_)=>now>=t,_=>false};
        if !seq_due&&!ack_due&&!window_due&&self.state!=TcpState::Closed&&!keep_due&&!probe_due{
            if let Timer::Close(t)=self.timer{if now>=t{self.reset();}}
            return None;
        }
        self.dispatch_emit(now,ip_mtu,mss,tuple,keep_due,probe_due,emit_success)
    }
    /// Literal representation construction and successful-emit bookkeeping.
    #[inline]
    fn dispatch_emit(&mut self,now:u64,ip_mtu:usize,mss:usize,tuple:Tuple,
        keep_due:bool,probe_due:bool,emit_success:bool) -> (out:Option<Reply>)
        requires old(self).valid(),now<=1000000000,40<ip_mtu<=65575,
            0<mss<=65535,offset_ok(old(self).remote_last_seq,old(self).local_seq_no),
        ensures final(self).valid(),
            final(self).rx==old(self).rx,final(self).tx==old(self).tx,
            out.is_some() && !out.unwrap().keepalive && out.unwrap().payload_len>0
                ==> out.unwrap().payload_offset+out.unwrap().payload_len<=final(self).tx.len,
    {
        let mut r=Reply{src:tuple.local,dst:tuple.remote,seq:self.remote_last_seq,ack:Some(self.next_ack()),
            control:Control::None,window:self.window(),mss:None,sack_permitted:false,sack:None,
            payload_offset:0,payload_len:0,keepalive:false};
        let mut probe=false;
        match self.state{
            TcpState::Closed=>r.control=Control::Rst,
            TcpState::Listen=>return None,
            TcpState::SynSent|TcpState::SynReceived=>{
                r.control=Control::Syn;r.seq=self.local_seq_no;r.mss=Some((ip_mtu-40) as u16);
                r.sack_permitted=if self.state==TcpState::SynSent{true}else{self.remote_has_sack};
                if self.state==TcpState::SynSent{r.ack=None;}
            },
            TcpState::Established|TcpState::FinWait1|TcpState::Closing|TcpState::CloseWait|TcpState::LastAck=>{
                let limit;
                if self.pending_fast_retransmit{
                    r.seq=self.local_seq_no;r.payload_offset=0;limit=min_usize(mss,self.tx.len);
                    self.pending_fast_retransmit=false;
                }else{
                    let edge=seq_add(self.local_seq_no,self.remote_win_len);
                    let mut win=if seq_ge(edge,self.remote_last_seq){seq_sub(edge,self.remote_last_seq)}else{0};
                    if win==0&&probe_due{win=1;probe=true;}
                    limit=min_usize(win,mss);
                    r.payload_offset=seq_sub(self.remote_last_seq,self.local_seq_no);
                }
                if r.payload_offset<self.tx.len{
                    let idx=self.tx.index(r.payload_offset);
                    r.payload_len=min_usize(limit,min_usize(self.tx.len-r.payload_offset,self.tx.bytes.len()-idx));
                }
                if r.payload_offset+r.payload_len==self.tx.len{
                    if matches!(self.state,TcpState::FinWait1|TcpState::LastAck|TcpState::Closing){r.control=Control::Fin;}
                    else if r.payload_len>0{r.control=Control::Psh;}
                }
            },
            TcpState::FinWait2|TcpState::TimeWait=>{},
        }
        if keep_due&&r.payload_len==0&&!matches!(r.control,Control::Syn|Control::Fin|Control::Rst){
            r.seq=seq_prev(r.seq);r.payload_len=1;r.keepalive=true;
        }
        if !emit_success{return Some(r);}
        if self.timer==Timer::Idle{self.keep_alive_at=match self.keep_alive{Some(d)=>Some(now+d),None=>None};}
        self.ack_delay_timer=AckDelay::Idle;
        if probe{
            if let Timer::ZeroWindowProbe(_,d)=self.timer{
                let next=if d*2<60000{d*2}else{60000};self.timer=Timer::ZeroWindowProbe(now+next,next);
            }
            return Some(r);
        }
        if r.keepalive{return Some(r);}
        let count=r.payload_len+if r.control==Control::Syn||r.control==Control::Fin{1}else{0};
        let end=seq_add(r.seq,count);
        if !seq_gt(self.remote_last_seq,end){self.remote_last_seq=end;}
        self.remote_last_ack=r.ack;self.remote_last_win=r.window;
        if count>0{self.rtt.on_send(now,end);}
        if count>0&&!matches!(self.timer,Timer::Retransmit(_)|Timer::FastRetransmit){self.retransmit_timer(now);}
        if self.state==TcpState::Closed{self.tuple=None;}
        Some(r)
    }
}
}
