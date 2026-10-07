//! Interval decoding of storage/assembler.rs (four configured contigs).
//! Coordinates are relative to the RX ring's unallocated front, not its read head.
#![verifier::deprecated_postcondition_mut_ref_style(false)]
use vstd::prelude::*;
use super::types::min_usize;
verus! {
#[derive(Copy, Clone, Debug)]
pub struct Range { pub left: usize, pub right: usize }
pub struct Assembler { pub ranges: [Range;4], pub len: usize }
impl Assembler {
    pub open spec fn valid(&self) -> bool {
        self.ranges.len() == 4 && self.len <= 4
        && (self.len>0 ==> 0<self.ranges@[0].left<self.ranges@[0].right<=65535)
        && (self.len>1 ==> 0<self.ranges@[1].left<self.ranges@[1].right<=65535)
        && (self.len>2 ==> 0<self.ranges@[2].left<self.ranges@[2].right<=65535)
        && (self.len>3 ==> 0<self.ranges@[3].left<self.ranges@[3].right<=65535)
        && (self.len>1 ==> self.ranges@[0].right<self.ranges@[1].left)
        && (self.len>2 ==> self.ranges@[1].right<self.ranges@[2].left)
        && (self.len>3 ==> self.ranges@[2].right<self.ranges@[3].left)
    }
    /// Finite descriptor validity implies the original pointwise invariant.
    pub proof fn valid_range(&self,i:int)
        requires self.valid(),0<=i<self.len,
        ensures 0<self.ranges@[i].left<self.ranges@[i].right<=65535,
            i+1<self.len ==> self.ranges@[i].right<self.ranges@[i+1].left,
    {
        assert(i==0 || i==1 || i==2 || i==3);
    }
    pub open spec fn present(&self, x: int) -> bool {
        (self.len>0 && self.ranges@[0].left<=x<self.ranges@[0].right)
            || (self.len>1 && self.ranges@[1].left<=x<self.ranges@[1].right)
            || (self.len>2 && self.ranges@[2].left<=x<self.ranges@[2].right)
            || (self.len>3 && self.ranges@[3].left<=x<self.ranges@[3].right)
    }
    pub open spec fn bounded(&self,limit:int)->bool {
        (self.len>0 ==> self.ranges@[0].right<=limit)
            && (self.len>1 ==> self.ranges@[1].right<=limit)
            && (self.len>2 ==> self.ranges@[2].right<=limit)
            && (self.len>3 ==> self.ranges@[3].right<=limit)
    }
    /// A physical free-space bound covers both old ranges and this addition.
    pub open spec fn covers(&self,off:usize,size:usize,limit:int)->bool {
        off+size<=limit && self.bounded(limit)
    }
    pub fn new() -> (a: Assembler)
        ensures a.valid(), a.len == 0,
    {
        let ranges = [Range { left: 0, right: 0 };4];
        Assembler { ranges, len: 0 }
    }
    pub fn clear(&mut self)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).len == 0,
    { self.len = 0; }
    /// Equivalent to add_then_remove_front, including the offset-zero full
    /// assembler exception. Contiguous output can include older queued ranges.
    #[verifier::rlimit(100)]
    pub fn add_then_remove_front(&mut self, off: usize, size: usize) -> (r: Option<usize>)
        requires old(self).valid(), off <= 65535, size <= 65535 - off,
        ensures final(self).valid(),
            r.is_none() ==> final(self).len == old(self).len && final(self).ranges@ == old(self).ranges@,
            r.is_some() ==> r.unwrap() <= 65535,
            off == 0 ==> r.is_some(),
            old(self).len==0 && off==0 ==> r==Some(size) && final(self).len==0,
            r.is_none() ==> old(self).len == 4 && off > 0 && size > 0,
            r.is_some() ==> (forall|x:int| 0 <= x < r.unwrap()
                ==> old(self).present(x) || off <= x < off + size),
            r.is_some() ==> (forall|x:int| 0 <= x ==>
                (final(self).present(x) <==> old(self).present(x + (r.unwrap() as int))
                    || off <= x + (r.unwrap() as int) < off+size)),
            r.is_some() ==> (forall|limit:int|
                #[trigger] old(self).covers(off,size,limit)
                ==> r.unwrap()<=limit && final(self).bounded(limit-(r.unwrap() as int))),
    {
        if size == 0 { return Some(0); }
        let end = off + size;
        // Four configured descriptors: bounded unrolling changes no search
        // or coalescing decision and leaves all proof branches finite.
        let mut i = 0usize;
        if i<self.len && self.ranges[i].right<off{i+=1;}
        if i<self.len && self.ranges[i].right<off{i+=1;}
        if i<self.len && self.ranges[i].right<off{i+=1;}
        if i<self.len && self.ranges[i].right<off{i+=1;}
        // Offset zero strictly before the first hole is emitted immediately;
        // upstream's special case avoids constructing a fifth temporary range.
        if off == 0 && (i == self.len || end < self.ranges[i].left) {
            if self.len>0{let x=self.ranges[0];self.ranges[0]=Range{left:x.left-end,right:x.right-end};}
            if self.len>1{let x=self.ranges[1];self.ranges[1]=Range{left:x.left-end,right:x.right-end};}
            if self.len>2{let x=self.ranges[2];self.ranges[2]=Range{left:x.left-end,right:x.right-end};}
            if self.len>3{let x=self.ranges[3];self.ranges[3]=Range{left:x.left-end,right:x.right-end};}
            return Some(size);
        }
        if i == self.len || end < self.ranges[i].left {
            if self.len == 4 { return None; }
            if self.len>2 && i<=2{let x=self.ranges[2];self.ranges[3]=x;}
            if self.len>1 && i<=1{let x=self.ranges[1];self.ranges[2]=x;}
            if self.len>0 && i==0{let x=self.ranges[0];self.ranges[1]=x;}
            self.ranges[i]=Range { left: off, right: end };
            self.len += 1;
            return Some(0);
        }
        let left = min_usize(off, self.ranges[i].left);
        let mut right = if end > self.ranges[i].right { end } else { self.ranges[i].right };
        let mut j = i + 1;
        if j<self.len && self.ranges[j].left<=right{
            if self.ranges[j].right>right{right=self.ranges[j].right;}j+=1;
        }
        if j<self.len && self.ranges[j].left<=right{
            if self.ranges[j].right>right{right=self.ranges[j].right;}j+=1;
        }
        if j<self.len && self.ranges[j].left<=right{
            if self.ranges[j].right>right{right=self.ranges[j].right;}j+=1;
        }
        self.ranges[i]=Range { left, right };
        let removed = j - i - 1;
        let old_len = self.len;
        if removed>0{
            if j<old_len{let x=self.ranges[j];self.ranges[i+1]=x;}
            if j+1<old_len{let x=self.ranges[j+1];self.ranges[i+2]=x;}
            if j+2<old_len{let x=self.ranges[j+2];self.ranges[i+3]=x;}
        }
        self.len = old_len - removed;
        if left != 0 { return Some(0); }
        if self.len>1{let x=self.ranges[1];self.ranges[0]=Range{left:x.left-right,right:x.right-right};}
        if self.len>2{let x=self.ranges[2];self.ranges[1]=Range{left:x.left-right,right:x.right-right};}
        if self.len>3{let x=self.ranges[3];self.ranges[2]=Range{left:x.left-right,right:x.right-right};}
        self.len -= 1;
        Some(right)
    }
}
}
