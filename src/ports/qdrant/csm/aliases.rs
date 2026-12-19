//! [QD2-c] `apply_alias_actions` (lib/storage/src/content_manager/toc/collection_meta_ops.rs at the pin), which
//! `plan_change_aliases` and the host share.
#![allow(unused_imports)]
use vstd::prelude::*;
use crate::ports::qdrant::deps::*;
use crate::ports::qdrant::ops::*;

verus! {

/// `ClusterState::plan_change_aliases` calls this as well, so that both accept and reject the
/// same operations. Inline it back here once the state machine drives consensus and this is the
/// only caller.
#[verifier::external_body] // [QD2-c] not yet verified
pub fn apply_alias_actions(
    aliases: &mut AliasMapping,
    actions: &[AliasOperations],
    collection_exists: impl Fn(&str) -> bool,
) -> Result<(), StorageError> {
    for action in actions {
        match action {
            AliasOperations::CreateAlias(CreateAliasOperation { create_alias }) => {
                let CreateAlias {
                    collection_name,
                    alias_name,
                } = create_alias;

                // `collection_name` must name a collection, not an alias
                if !collection_exists(collection_name) {
                    return Err(StorageError::not_found(format!(
                        "Collection `{collection_name}` does not exist"
                    )));
                }

                if collection_exists(alias_name) {
                    return Err(StorageError::already_exists(format!(
                        "Collection `{alias_name}` already exists"
                    )));
                }

                aliases.insert(alias_name.clone(), collection_name.clone());
            }

            AliasOperations::DeleteAlias(DeleteAliasOperation { delete_alias }) => {
                let DeleteAlias { alias_name } = delete_alias;

                // Deleting an alias that does not exist is a no-op, not an error
                aliases.remove(alias_name);
            }

            AliasOperations::RenameAlias(RenameAliasOperation { rename_alias }) => {
                let RenameAlias {
                    old_alias_name,
                    new_alias_name,
                } = rename_alias;

                if collection_exists(new_alias_name) {
                    return Err(StorageError::already_exists(format!(
                        "Collection `{new_alias_name}` already exists"
                    )));
                }

                if !aliases.rename(old_alias_name, new_alias_name.clone()) {
                    return Err(StorageError::not_found(format!(
                        "Alias {old_alias_name} does not exist"
                    )));
                }
            }
        }
    }

    Ok(())
}

} // verus!
