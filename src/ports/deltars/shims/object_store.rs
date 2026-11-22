//! [DL1] object_store 0.13.2: the error, path, put options and the store handle, as the committer uses them. The store
//! itself is the host (roadmap §2): its `put_opts` is trusted, with the put-if-absent contract of DL2.
use crate::ports::deltars::shims::bytes::Bytes;
use crate::ports::deltars::shims::DynError;
use vstd::prelude::*;

pub mod path {
    use vstd::prelude::*;

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct Path(pub String);

    verus! {

    #[verifier::external_type_specification]
    #[verifier::external_body]
    pub struct ExPath(Path);

    } // verus!

    impl std::fmt::Display for Path {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str(&self.0)
        }
    }
}

#[derive(Debug, Clone, Default)]
pub struct TagSet(());

#[derive(Debug, Clone, Default)]
pub struct Attributes(());

#[derive(Debug, Clone, Default)]
pub struct Extensions(());

#[derive(Debug, Clone)]
pub struct UpdateVersion(());

#[derive(Debug)]
pub struct PutResult(());

#[derive(Debug, Clone)]
pub struct PutPayload(pub Bytes);

impl From<Bytes> for PutPayload {
    fn from(b: Bytes) -> Self {
        PutPayload(b)
    }
}

/// The store handle (`Arc<dyn ObjectStore>` in delta-rs; T4: `dyn` is not supported by Verus).
#[derive(Debug)]
pub struct DynObjectStore(());

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExTagSet(TagSet);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExAttributes(Attributes);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExExtensions(Extensions);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExUpdateVersion(UpdateVersion);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExPutResult(PutResult);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExPutPayload(PutPayload);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExDynObjectStore(DynObjectStore);

pub assume_specification[ <PutPayload as From<Bytes>>::from ](b: Bytes) -> (r: PutPayload)
    ensures
        payload_bytes(r) == b;

/// object_store `PutMode`.
#[derive(Debug, Clone)]
pub enum PutMode {
    Overwrite,
    Create,
    Update(UpdateVersion),
}

/// object_store `PutOptions` (the fields the committer sets).
#[derive(Debug)]
pub struct PutOptions {
    pub mode: PutMode,
    pub tags: TagSet,
    pub attributes: Attributes,
    pub extensions: Extensions,
}

impl Clone for PutOptions {
    /// The derived `Clone`, with its meaning (T6).
    #[verifier::external_body]
    fn clone(&self) -> (r: Self)
        ensures
            r == *self,
    {
        PutOptions { mode: self.mode.clone(), tags: self.tags.clone(), attributes: self.attributes.clone(), extensions: self.extensions.clone() }
    }
}

/// object_store `Error` (the variants the port distinguishes; every other error is `Generic`).
#[derive(Debug)]
pub enum Error {
    Generic { store: &'static str, source: DynError },
    NotFound { path: String, source: DynError },
    AlreadyExists { path: String, source: DynError },
    Precondition { path: String, source: DynError },
}

/// The bytes a payload carries, and the version a commit path names (host views).
pub uninterp spec fn payload_bytes(p: PutPayload) -> Bytes;

pub uninterp spec fn uri_version(p: path::Path) -> Option<int>;

impl DynObjectStore {
    /// object_store `ObjectStore::put_opts` with `PutMode::Create` on a commit path: the host (gate class 2). The store
    /// is a put-if-absent register per version. `Ok`: this call put the payload at the version. `AlreadyExists`: the
    /// version is taken, possibly by this very request (object_store retries a 5xx; D1). Any answer: other writers may
    /// have added entries, and this transaction's can appear only at this version, with these bytes.
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    /// [SB-4, DL7-2] IOMatch at the write, and the send interface of the writer's log: the put requires that the
    /// request (this version, these bytes) stands in the writer's ghost log as its last segment's send. The log's
    /// handle admits a send only in a segment certified as the writer's action (`Attempt`: under the rely of the
    /// history below the version, the commit lands there). So an execution that put and did not return (a dropped
    /// future included) wrote only a commit its transaction may land.
    /// [DL8, A24] The send wrapper: it forwards to the host's object store (`host_put_opts`, trusted, whose contract is
    /// the store's answer and what it tells of the history) and the send record gains the request, with the history
    /// below its version, on every answer: a put may land after an error answer (D1's retried 5xx). Until DL8 this
    /// function was the trusted one, and the record's growth was assumed.
    pub async fn put_opts(&self, location: &path::Path, payload: PutPayload, opts: PutOptions, sv: &mut crate::ports::deltars::coupling::store::StoreView,
        wl: &crate::ports::deltars::coupling::writer::WLog) -> (r: Result<PutResult, Error>)
        requires
            opts.mode is Create,
            uri_version(*location) is Some,
            0 <= uri_version(*location)->0 <= old(sv).h@@.len(),
            crate::ports::deltars::coupling::writer::put_recorded(*wl, uri_version(*location)->0, payload_bytes(payload)),
        ensures
            crate::ports::deltars::coupling::store::grows_except(*old(sv), *final(sv), Some((uri_version(*location)->0, payload_bytes(payload)))),
            // [DL8] the send wrapper's contract: the record gains exactly the request that crossed
            crate::protocol::ghost_log_io::sent_gains(old(sv).puts@@, final(sv).puts@@,
                seq![(old(sv).h@@.take(uri_version(*location)->0), payload_bytes(payload))]),
            r is Ok ==> uri_version(*location)->0 < final(sv).h@@.len() && final(sv).h@@[uri_version(*location)->0] == payload_bytes(payload),
            r matches Err(Error::AlreadyExists { .. }) ==> uri_version(*location)->0 < final(sv).h@@.len(),
            // [DL8] the receive wrapper's contract: the record gains the store's answer, with the history it then knows
            crate::protocol::ghost_log_io::recvd_gains(old(sv).recvd@@, final(sv).recvd@@, seq![crate::ports::deltars::coupling::store::SAns {
                answer: crate::ports::deltars::coupling::store::SAnswer::Put { v: uri_version(*location)->0, landed: r is Ok,
                    taken: r matches Err(Error::AlreadyExists { .. }) },
                known: final(sv).h@@ }]),
            crate::ports::deltars::coupling::store::rx_grows(*old(sv), *final(sv)),
    {
        let ghost v = uri_version(*location)->0;
        let ghost b = payload_bytes(payload);
        let ghost h0 = sv.h@@;
        let r = host_put_opts(self, location, payload, opts, sv).await; // [DL8, port] was the trusted body `unimplemented!`
        proof {
            sv.puts.borrow_mut().cross(seq![(h0.take(v), b)]); // [DL8, A24]
            crate::protocol::ghost_log_io::lemma_crossed_one(old(sv).puts@@, sv.puts@@, (h0.take(v), b));
            let s1 = *sv;
            let x = crate::ports::deltars::coupling::store::SAns {
                answer: crate::ports::deltars::coupling::store::SAnswer::Put { v, landed: r is Ok, taken: r matches Err(Error::AlreadyExists { .. }) },
                known: sv.h@@ };
            sv.recvd.borrow_mut().cross(seq![x]); // [DL8] the answer crosses back
            crate::protocol::ghost_log_io::lemma_crossed_one(s1.recvd@@, sv.recvd@@, x);
            crate::ports::deltars::coupling::store::lemma_rx_cross(s1, *sv, x);
            assert(old(sv).recvd@@ == s1.recvd@@);
        }
        r
    }
}


/// [DL8, port] The host's object store: `ObjectStore::put_opts` with `PutMode::Create` on a commit path (gate class 2).
/// The store is a put-if-absent register per version. `Ok`: this call put the payload at the version.
/// `AlreadyExists`: the version is taken, possibly by this very request (object_store retries a 5xx; D1). Any answer:
/// other writers may have added entries, and this transaction's can appear only at this version, with these bytes.
/// Trusted; its contract is the answer and what it tells of the history (`view_grows`); it does not touch the send
/// record (`put_opts`, the wrapper, extends it).
#[verifier::external_body]
#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub async fn host_put_opts(store: &DynObjectStore, location: &path::Path, payload: PutPayload, opts: PutOptions,
    sv: &mut crate::ports::deltars::coupling::store::StoreView) -> (r: Result<PutResult, Error>)
    requires
        opts.mode is Create,
        uri_version(*location) is Some,
        0 <= uri_version(*location)->0 <= old(sv).h@@.len(),
    ensures
        crate::ports::deltars::coupling::store::view_grows(*old(sv), *final(sv), Some((uri_version(*location)->0, payload_bytes(payload)))),
        final(sv).puts == old(sv).puts, final(sv).recvd == old(sv).recvd,
        r is Ok ==> uri_version(*location)->0 < final(sv).h@@.len() && final(sv).h@@[uri_version(*location)->0] == payload_bytes(payload),
        r matches Err(Error::AlreadyExists { .. }) ==> uri_version(*location)->0 < final(sv).h@@.len(),
{
    unimplemented!("host: object store")
}

} // verus!
