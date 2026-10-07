//! Fixed storage: allocated once at construction; handlers only mutate slots.
#![verifier::deprecated_postcondition_mut_ref_style(false)]
use vstd::prelude::*;
verus! {
pub struct Ring { pub bytes: Vec<u8>, pub head: usize, pub len: usize }
impl Ring {
    pub open spec fn valid(&self) -> bool {
        0 < self.bytes.len() < 65536 && self.head < self.bytes.len() && self.len <= self.bytes.len()
    }
    pub open spec fn physical(&self, off: int) -> int {
        if self.head as int + off < self.bytes.len() { self.head as int + off }
        else { self.head as int + off - self.bytes.len() }
    }
    pub proof fn physical_injective(&self,a:int,b:int)
        requires self.valid(),0<=a<self.bytes.len(),0<=b<self.bytes.len(),
        ensures (self.physical(a)==self.physical(b)) <==> a==b,
    {
        if (self.head as int)+a<self.bytes.len() {
            if (self.head as int)+b<self.bytes.len() {}else{}
        }else{
            if (self.head as int)+b<self.bytes.len() {}else{}
        }
    }
    pub open spec fn view(&self) -> Seq<u8> {
        Seq::new(self.len as nat, |i: int| self.bytes@[self.physical(i)])
    }
    pub open spec fn image(&self) -> (Seq<u8>,usize,usize) {
        (self.bytes@,self.head,self.len)
    }
    pub open spec fn pending_byte(&self,off:int)->u8 {
        self.bytes@[self.physical(self.len as int+off)]
    }
    pub fn new(cap: usize) -> (r: Ring)
        requires 0 < cap < 65536,
        ensures r.valid(), r.bytes.len() == cap, r.len == 0, r.head == 0,
    {
        let mut bytes = Vec::with_capacity(cap);
        let mut i = 0;
        while i < cap
            invariant i <= cap, bytes.len() == i,
            decreases cap - i,
        { bytes.push(0); i += 1; }
        Ring { bytes, head: 0, len: 0 }
    }
    pub fn index(&self, off: usize) -> (i: usize)
        requires self.valid(), off < self.bytes.len(),
        ensures i < self.bytes.len(), i as int == self.physical(off as int),
    {
        let sum = self.head + off;
        if sum < self.bytes.len() { sum } else { sum - self.bytes.len() }
    }
    pub fn get(&self, off: usize) -> (b: u8)
        requires self.valid(), off < self.len,
        ensures b == self.view()[off as int],
    { self.bytes[self.index(off)] }
    pub fn get_unallocated(&self, off: usize) -> (b: u8)
        requires self.valid(), off < self.bytes.len() - self.len,
        ensures b == self.bytes@[self.physical(self.len as int + off as int)],
    { self.bytes[self.index(self.len + off)] }
    pub fn write_unallocated_byte(&mut self, off: usize, b: u8)
        requires old(self).valid(), off < old(self).bytes.len() - old(self).len,
        ensures final(self).valid(), final(self).head == old(self).head, final(self).len == old(self).len,
            final(self).bytes.len() == old(self).bytes.len(),
            final(self).bytes@ == old(self).bytes@.update(old(self).physical(old(self).len as int + off as int), b),
            final(self).view() == old(self).view(),
    {
        let i = self.index(self.len + off);
        self.bytes.set(i, b);
        assert forall|k:int| 0 <= k < self.len implies
            self.view()[k] == old(self).view()[k] by {
            assert(old(self).physical(k) != i as int) by {
                if (old(self).head as int) + k < old(self).bytes.len() {
                    if (old(self).head as int) + (old(self).len as int) + (off as int) < old(self).bytes.len() {}
                } else {
                    if (old(self).head as int) + (old(self).len as int) + (off as int) < old(self).bytes.len() {}
                }
            }
        }
        assert(self.view() =~= old(self).view());
    }
    pub fn enqueue_unallocated(&mut self, n: usize)
        requires old(self).valid(), n <= old(self).bytes.len() - old(self).len,
        ensures final(self).valid(), final(self).len == old(self).len + n,
            final(self).head == old(self).head, final(self).bytes@ == old(self).bytes@,
            final(self).view().take(old(self).len as int) == old(self).view(),
    {
        self.len += n;
        assert(self.view().take(old(self).len as int) =~= old(self).view());
    }
    pub fn dequeue(&mut self, n: usize)
        requires old(self).valid(), n <= old(self).len,
        ensures final(self).valid(), final(self).len == old(self).len - n, final(self).bytes@ == old(self).bytes@,
            final(self).view() == old(self).view().skip(n as int),
            final(self).head as int == ((old(self).head as int)+(n as int)) % (old(self).bytes.len() as int),
            forall|off:int| 0 <= off < old(self).bytes.len()-old(self).len ==>
                #[trigger] final(self).pending_byte(off) == old(self).pending_byte(off),
    {
        let cap = self.bytes.len();
        let sum = self.head + n;
        self.head = if sum < cap { sum } else { sum - cap };
        self.len -= n;
        proof {
            if sum < cap {
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_mod(sum as int,cap as int,0,self.head as int);
            } else {
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_mod(sum as int,cap as int,1,self.head as int);
            }
        }
        assert forall|i: int| 0 <= i < self.len implies
            self.view()[i] == old(self).view()[i + n as int] by {
            if (old(self).head as int) + (n as int) < (cap as int) {
            } else {
                assert(old(self).head as int + n as int + i < 2 * cap as int);
            }
        }
        assert(self.view() =~= old(self).view().skip(n as int));
        assert forall|off:int| 0 <= off < old(self).bytes.len()-old(self).len implies
            #[trigger] self.pending_byte(off) == old(self).pending_byte(off) by {
            assert(self.physical(self.len as int+off) == old(self).physical(old(self).len as int+off)) by {
                if (old(self).head as int)+(n as int) < cap {}else{}
            }
        }
    }
    pub fn clear(&mut self)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).head == 0, final(self).len == 0, final(self).bytes@ == old(self).bytes@,
    { self.head = 0; self.len = 0; }
}
}
