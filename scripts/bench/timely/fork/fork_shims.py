"""[D5 fork] Turn the port's shims.rs into the fork's: the runtime the shims stand in for
(worker, scheduling, communication, logging, serde, timely_container) becomes timely's own."""
import sys, re
src, dst = sys.argv[1], sys.argv[2]
s = open(src).read()

def module_span(s, name, start=0):
    m = re.search(r"^pub mod %s \{\n" % re.escape(name), s[start:], re.M)
    assert m, name
    i = start + m.start()
    j = i + len(m.group(0)); depth = 1
    while depth:
        c = s[j]
        if c == '{': depth += 1
        elif c == '}': depth -= 1
        j += 1
    return i, j

def replace_module(s, name, body):
    i, j = module_span(s, name)
    return s[:i] + "pub mod %s {\n%s\n}" % (name, body) + s[j:]

R = {
  "serde": "    // [D5 fork] the real crate\n    pub use ::serde::{Serialize, Deserialize};",
  "worker": "    // [D5 fork] timely's worker\n    pub use crate::worker::{Worker, ProgressMode, Config};",
  "logging": "    // [D5 fork] timely's logging\n    pub use crate::logging::*;",
  "logging_core": "    // [D5 fork] timely's logging core\n    pub use crate::logging_core::*;",
  "timely_logging": "    // [D5 fork]\n    pub use crate::logging_core::{Logger, TypedLogger};",
  "timely_container": "    // [D5 fork]\n    pub use crate::container::CapacityContainerBuilder;",
  "communication": "    // [D5 fork] timely_communication's traits\n    pub use crate::communication::{Push, Pull, Bytesable};",
}
for name, body in R.items():
    s = replace_module(s, name, body)

# scheduling: the trait is timely's (made known to Verus), Activations is timely's
i, j = module_span(s, "scheduling")
sched = s[i:j]
a = sched.index("    pub trait Schedule {")
b = sched.index("\n    }\n", a) + len("\n    }\n")
sched = sched[:a] + '''    // [D5 fork] timely's `Schedule`, made known to Verus.
    #[verifier::external_trait_specification]
    pub trait ExSchedule {
        type ExternalTraitSpecificationFor: crate::scheduling::Schedule;
        fn name(&self) -> &str;
        fn path(&self) -> &[usize];
        fn schedule(&mut self) -> bool;
    }
''' + sched[b:]
# the activate submodule -> timely's
ai, aj = None, None
m = re.search(r"^    pub mod activate \{\n", sched, re.M)
ai = m.start(); k = m.end(); depth = 1
while depth:
    c = sched[k]
    if c == '{': depth += 1
    elif c == '}': depth -= 1
    k += 1
sched = sched[:ai] + "    pub mod activate {\n        // [D5 fork] timely's activations\n        pub use crate::scheduling::activate::*;\n    }" + sched[k:]
sched = sched.replace("    verus! {\n", "    pub use crate::scheduling::Schedule;\n\n    verus! {\n", 1)
s = s[:i] + sched + s[j:]
open(dst, "w").write(s)
print("ok")

# ExchangeData: timely's (made known to Verus); Bincode: the port's, with timely's wire encoding
s = open(dst).read()
a = """pub trait ExchangeData: 'static + Send {}
impl<T: 'static + Send> ExchangeData for T {}
"""
assert s.count(a) == 1
s = s.replace(a, """// [D5 fork] timely's `ExchangeData`, made known to Verus.
#[verifier::external_trait_specification]
pub trait ExExchangeData {
    type ExternalTraitSpecificationFor: crate::ExchangeData;
}
""")
s = s.replace("use vstd::prelude::*;\n\nverus! {\n", "use vstd::prelude::*;\npub use crate::ExchangeData;\n\nverus! {\n", 1)
s += '''
// [D5 fork] timely's wire encoding of `Bincode` (timely/src/lib.rs, `mod encoding`), verbatim, for
// the port's `Bincode`: the progress messages cross workers through timely's allocators.
impl<T: crate::ExchangeData> crate::communication::Bytesable for Bincode<T> {
    fn from_bytes(bytes: crate::bytes::arc::Bytes) -> Self {
        let typed = ::bincode::deserialize(&bytes[..]).expect("bincode::deserialize() failed");
        #[cfg(debug_assertions)] {
            let typed_size = ::bincode::serialized_size(&typed).expect("bincode::serialized_size() failed") as usize;
            assert_eq!(bytes.len(), (typed_size + 7) & !7);
        }
        Bincode { payload: typed }
    }
    fn length_in_bytes(&self) -> usize {
        let typed_size = ::bincode::serialized_size(&self.payload).expect("bincode::serialized_size() failed") as usize;
        (typed_size + 7) & !7
    }
    fn into_bytes<W: ::std::io::Write>(&self, mut writer: &mut W) {
        let typed_size = ::bincode::serialized_size(&self.payload).expect("bincode::serialized_size() failed") as usize;
        let typed_slop = ((typed_size + 7) & !7) - typed_size;
        ::bincode::serialize_into(&mut writer, &self.payload).expect("bincode::serialize_into() failed");
        writer.write_all(&[0u8; 8][..typed_slop]).unwrap();
    }
}
'''
open(dst, "w").write(s)
print("ok exchange")

# serde for the port's SmallVec (as smallvec's own: a sequence) and the ghost ExactFlag (nothing)
s = open(dst).read()
def insert_at_module_end(s, name, text):
    m = re.search(r"^pub mod %s \{\n" % name, s, re.M); j = m.end(); d = 1
    while d:
        c = s[j]; d += (c == '{') - (c == '}'); j += 1
    return s[:j-1] + text + s[j-1:]
s = insert_at_module_end(s, "smallvec", '''
    // [D5 fork] smallvec's serde encoding (a sequence), for the port's `Vec`-backed SmallVec.
    impl<A: Array> ::serde::Serialize for SmallVec<A> where A::Item: ::serde::Serialize {
        fn serialize<S: ::serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
            ::serde::Serialize::serialize(self.as_slice(), serializer)
        }
    }
    impl<'de, A: Array> ::serde::Deserialize<'de> for SmallVec<A> where A::Item: ::serde::Deserialize<'de> {
        fn deserialize<D: ::serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
            let v: Vec<A::Item> = ::serde::Deserialize::deserialize(deserializer)?;
            Ok(SmallVec::from_vec(v))
        }
    }
''')
s = insert_at_module_end(s, "ghost", '''
    // [D5 fork] the ghost flag has no runtime content: it serializes as nothing.
    impl ::serde::Serialize for ExactFlag {
        fn serialize<S: ::serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
            serializer.serialize_unit()
        }
    }
    impl<'de> ::serde::Deserialize<'de> for ExactFlag {
        fn deserialize<D: ::serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
            <() as ::serde::Deserialize<'de>>::deserialize(deserializer)?;
            Ok(ExactFlag::set(Ghost::assume_new()))
        }
    }
''')
open(dst, "w").write(s)
print("ok serde")
