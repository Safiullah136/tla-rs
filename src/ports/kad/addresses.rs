//! Port of rust-libp2p `protocols/kad/src/addresses.rs` (pinned: third_party/libp2p-kad.lock).
//! Seeded verbatim by scripts/port_seed_kad.py (import re-anchoring and dropping proc-macro
//! attributes only); every further edit is logged in docs/ghost-log/libp2p/port-audit.md.

// Copyright 2019 Parity Technologies (UK) Ltd.
//
// Permission is hereby granted, free of charge, to any person obtaining a
// copy of this software and associated documentation files (the "Software"),
// to deal in the Software without restriction, including without limitation
// the rights to use, copy, modify, merge, publish, distribute, sublicense,
// and/or sell copies of the Software, and to permit persons to whom the
// Software is furnished to do so, subject to the following conditions:
//
// The above copyright notice and this permission notice shall be included in
// all copies or substantial portions of the Software.
//
// THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS
// OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
// FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
// AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
// LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING
// FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
// DEALINGS IN THE SOFTWARE.

use std::fmt;

use crate::ports::kad::shims::libp2p_core::Multiaddr;
use crate::ports::kad::shims::libp2p_core::addr_bytes; // [port, K2]
use crate::ports::kad::shims::smallvec::SmallVec;
use vstd::prelude::*; // [port, K2]

verus! { // [port, K2] the address list: `first` indexes it, so it must never be empty

/// A non-empty list of (unique) addresses of a peer in the routing table.
/// Every address must be a fully-qualified /p2p address.
// [port, K2, T9-derive] `#[derive(Clone)]` -> the same field-wise clone, written out (below) so that
// it can read the source's type invariant
pub struct Addresses {
    addrs: SmallVec<[Multiaddr; 6]>,
}

impl Addresses {
    /// [port, K2] The list is never empty (the doc comment above, as an invariant).
    #[verifier::type_invariant]
    spec fn inv(self) -> bool { self.addrs@.len() > 0 }
}

impl Clone for Addresses { // [port, K2, T9-derive]
    fn clone(&self) -> Self {
        proof { use_type_invariant(self); }
        Addresses { addrs: self.addrs.clone() }
    }
}

#[allow(clippy::len_without_is_empty)]
impl Addresses {
    /// Creates a new list of addresses.
    pub fn new(addr: Multiaddr) -> Addresses {
        let mut addrs = SmallVec::new();
        addrs.push(addr);
        Addresses { addrs }
    }

    /// Gets a reference to the first address in the list.
    pub fn first(&self) -> &Multiaddr {
        proof { use_type_invariant(self); } // [port, K2]
        &self.addrs[0]
    }

    /// Returns an iterator over the addresses.
    #[verifier::external] // [port, K2] returns `impl Iterator`; not called from verified code yet
    pub fn iter(&self) -> impl Iterator<Item = &Multiaddr> {
        self.addrs.iter()
    }

    /// Returns the number of addresses in the list.
    pub fn len(&self) -> usize {
        self.addrs.len()
    }

    /// Converts the addresses into a `Vec`.
    pub fn into_vec(self) -> Vec<Multiaddr> {
        self.addrs.into_vec()
    }

    /// Removes the given address from the list.
    ///
    /// Returns `Ok(())` if the address is either not in the list or was found and
    /// removed. Returns `Err(())` if the address is the last remaining address,
    /// which cannot be removed.
    ///
    /// An address should only be removed if is determined to be invalid or
    /// otherwise unreachable.
    #[allow(clippy::result_unit_err)]
    pub fn remove(&mut self, addr: &Multiaddr) -> Result<(), ()> {
        proof { use_type_invariant(&*self); } // [port, K2]
        if self.addrs.len() == 1 && self.addrs[0] == *addr {
            return Err(());
        }

        // [port, K2, T3] `self.addrs.iter().position(|a| a == addr)` -> the same search as an index loop
        let mut position: Option<usize> = None;
        let mut i: usize = 0;
        while i < self.addrs.len()
            invariant_except_break position is None,
            invariant
                i <= self.addrs@.len(),
                position matches Some(q) ==> q < self.addrs@.len() && addr_bytes(self.addrs@[q as int]) == addr_bytes(*addr),
            decreases self.addrs@.len() - i,
        {
            if self.addrs[i] == *addr {
                position = Some(i);
                break;
            }
            i += 1;
        }
        proof {
            if let Some(q) = position {
                assert(q < self.addrs@.len() && addr_bytes(self.addrs@[q as int]) == addr_bytes(*addr));
            }
        }
        if let Some(pos) = position {
            self.addrs.remove(pos);
            if self.addrs.len() <= self.addrs.inline_size() {
                self.addrs.shrink_to_fit();
            }
        }

        Ok(())
    }

    /// Adds a new address to the end of the list.
    ///
    /// Returns true if the address was added, false otherwise (i.e. if the
    /// address is already in the list).
    pub fn insert(&mut self, addr: Multiaddr) -> bool {
        // [port, K2, T3] `self.addrs.iter().all(|a| *a != addr)` -> the same test as an index loop
        let mut all = true;
        let mut i: usize = 0;
        while i < self.addrs.len()
            invariant i <= self.addrs@.len(),
            decreases self.addrs@.len() - i,
        {
            if !(self.addrs[i] != addr) {
                all = false;
                break;
            }
            i += 1;
        }
        if all {
            self.addrs.push(addr);
            true
        } else {
            false
        }
    }

    /// Replaces an old address with a new address.
    ///
    /// Returns true if the previous address was found and replaced with a clone
    /// of the new address, returns false otherwise.
    pub fn replace(&mut self, old: &Multiaddr, new: &Multiaddr) -> bool {
        // [port, K2, T3] `if let Some(a) = self.addrs.iter_mut().find(|a| *a == old) { *a = new.clone(); .. }`
        // -> the same search as an index loop, writing the found slot by index
        let mut i: usize = 0;
        while i < self.addrs.len()
            invariant i <= self.addrs@.len(),
            decreases self.addrs@.len() - i,
        {
            if self.addrs[i] == *old {
                self.addrs.set(i, new.clone());
                return true;
            }
            i += 1;
        }

        false
    }
}

} // verus! [port, K2]

impl fmt::Debug for Addresses {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.addrs.iter()).finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn given_one_address_when_removing_different_one_returns_ok() {
        let mut addresses = make_addresses([tcp_addr(1234)]);

        let result = addresses.remove(&tcp_addr(4321));

        assert!(result.is_ok());
        assert_eq!(
            addresses.into_vec(),
            vec![tcp_addr(1234)],
            "`Addresses` to not change because we tried to remove a non-present address"
        );
    }

    #[test]
    fn given_one_address_when_removing_correct_one_returns_err() {
        let mut addresses = make_addresses([tcp_addr(1234)]);

        let result = addresses.remove(&tcp_addr(1234));

        assert!(result.is_err());
        assert_eq!(
            addresses.into_vec(),
            vec![tcp_addr(1234)],
            "`Addresses` to not be empty because it would have been the last address to be removed"
        );
    }

    #[test]
    fn given_many_addresses_when_removing_different_one_does_not_remove_and_returns_ok() {
        let mut addresses = make_addresses([tcp_addr(1234), tcp_addr(4321)]);

        let result = addresses.remove(&tcp_addr(5678));

        assert!(result.is_ok());
        assert_eq!(
            addresses.into_vec(),
            vec![tcp_addr(1234), tcp_addr(4321)],
            "`Addresses` to not change because we tried to remove a non-present address"
        );
    }

    #[test]
    fn given_many_addresses_when_removing_correct_one_removes_and_returns_ok() {
        let mut addresses = make_addresses([tcp_addr(1234), tcp_addr(4321)]);

        let result = addresses.remove(&tcp_addr(1234));

        assert!(result.is_ok());
        assert_eq!(
            addresses.into_vec(),
            vec![tcp_addr(4321)],
            "`Addresses to no longer contain address was present and then removed`"
        );
    }

    /// Helper function to easily initialize Addresses struct with multiple addresses.
    fn make_addresses(addresses: impl IntoIterator<Item = Multiaddr>) -> Addresses {
        Addresses {
            addrs: SmallVec::from_iter(addresses),
        }
    }

    /// Helper function to create a tcp Multiaddr with a specific port
    fn tcp_addr(port: u16) -> Multiaddr {
        format!("/ip4/127.0.0.1/tcp/{port}").parse().unwrap()
    }
}
