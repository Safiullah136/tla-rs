//! Shim for `bitflags` (T9-import): the macro, for the two flag sets the ported code declares
//! (`WriteBatchFlags`, `SharedLocksFlags`): a newtype over the integer with the constants, `bits`,
//! `from_bits`, `from_bits_truncate`, `empty`, `all`, `contains`, `insert`, `remove` and the bit operators.
#[macro_export]
macro_rules! tikv_bitflags {
    (
        $(#[$outer:meta])*
        $vis:vis struct $name:ident: $t:ty {
            $( $(#[$inner:meta])* const $flag:ident = $value:expr; )*
        }
    ) => {
        $(#[$outer])*
        #[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
        $vis struct $name { bits: $t }
        #[allow(dead_code)]
        impl $name {
            $( $(#[$inner])* pub const $flag: $name = $name { bits: $value }; )*
            pub const fn empty() -> $name { $name { bits: 0 } }
            pub const fn all() -> $name { $name { bits: 0 $( | $value )* } }
            pub const fn bits(&self) -> $t { self.bits }
            pub const fn from_bits(bits: $t) -> Option<$name> {
                if bits & !Self::all().bits == 0 { Some($name { bits }) } else { None }
            }
            pub const fn from_bits_truncate(bits: $t) -> $name { $name { bits: bits & Self::all().bits } }
            pub const fn is_empty(&self) -> bool { self.bits == 0 }
            pub const fn contains(&self, other: $name) -> bool { self.bits & other.bits == other.bits }
            pub const fn intersects(&self, other: $name) -> bool { self.bits & other.bits != 0 }
            pub fn insert(&mut self, other: $name) { self.bits |= other.bits; }
            pub fn remove(&mut self, other: $name) { self.bits &= !other.bits; }
            pub fn set(&mut self, other: $name, value: bool) { if value { self.insert(other) } else { self.remove(other) } }
        }
        impl core::ops::BitOr for $name { type Output = $name; fn bitor(self, o: $name) -> $name { $name { bits: self.bits | o.bits } } }
        impl core::ops::BitAnd for $name { type Output = $name; fn bitand(self, o: $name) -> $name { $name { bits: self.bits & o.bits } } }
        impl core::ops::BitOrAssign for $name { fn bitor_assign(&mut self, o: $name) { self.bits |= o.bits; } }
        impl core::ops::BitAndAssign for $name { fn bitand_assign(&mut self, o: $name) { self.bits &= o.bits; } }
        impl core::ops::Not for $name { type Output = $name; fn not(self) -> $name { $name::from_bits_truncate(!self.bits) } }
        impl core::fmt::Debug for $name {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                write!(f, "{}({:#b})", stringify!($name), self.bits)
            }
        }
    };
}
pub use tikv_bitflags as bitflags;
