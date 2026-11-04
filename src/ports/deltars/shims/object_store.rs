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

pub assume_specification[ <PutPayload as From<Bytes>>::from ](b: Bytes) -> PutPayload;

/// object_store `PutMode`.
#[derive(Debug, Clone)]
pub enum PutMode {
    Overwrite,
    Create,
    Update(UpdateVersion),
}

/// object_store `PutOptions` (the fields the committer sets).
#[derive(Debug, Clone)]
pub struct PutOptions {
    pub mode: PutMode,
    pub tags: TagSet,
    pub attributes: Attributes,
    pub extensions: Extensions,
}

/// object_store `Error` (the variants the port distinguishes; every other error is `Generic`).
#[derive(Debug)]
pub enum Error {
    Generic { store: &'static str, source: DynError },
    NotFound { path: String, source: DynError },
    AlreadyExists { path: String, source: DynError },
    Precondition { path: String, source: DynError },
}

impl DynObjectStore {
    /// object_store `ObjectStore::put_opts`: the host. Trusted; its contract (DL2) is the per-key put-if-absent
    /// register whose `AlreadyExists` may mean that an earlier attempt of this request landed.
    #[verifier::external_body]
    pub async fn put_opts(&self, location: &path::Path, payload: PutPayload, opts: PutOptions) -> Result<PutResult, Error> {
        unimplemented!("host: object store")
    }
}

} // verus!
