#!/usr/bin/env python3
"""Split of the TiKV manifest (src/ports/tikv/surface/trusted.txt) into the groups of
docs/ghost-log/tikv/verification-summary.md. Every item is placed by hand, keyed by `file:name kind`; the script
fails when the manifest holds an item that is not placed, or a placed item is gone, so the
document's counts cannot drift from the manifest unnoticed.

    python3 scripts/locality/trust_manifest_tikv.py            # the counts
    python3 scripts/locality/trust_manifest_tikv.py "T4 std"   # the items of the groups with that prefix
"""
import collections
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
MANIFEST = ROOT / "src/ports/tikv/surface/trusted.txt"

GROUPS = {
    "T4 codec": """
        surface/codec.rs:enc_key uninterp
        surface/codec.rs:dec_key uninterp
        surface/codec.rs:with_ts uninterp
        surface/codec.rs:ts_of uninterp
        surface/codec.rs:user_of uninterp
        surface/codec.rs:axiom_enc_dec admit
        surface/codec.rs:lock_enc uninterp
        surface/codec.rs:axiom_lock_enc admit
        surface/codec.rs:pess_lock_bytes uninterp
        surface/codec.rs:axiom_pess_lock_bytes admit
        surface/codec.rs:axiom_with_ts admit
        surface/codec.rs:axiom_with_ts_order_same admit
        surface/codec.rs:axiom_with_ts_order_diff admit
        surface/codec.rs:lock_of uninterp
        surface/codec.rs:lock_bytes_len uninterp
        surface/codec.rs:write_of uninterp
        surface/codec.rs:kid uninterp
        surface/codec.rs:kof uninterp
        surface/codec.rs:axiom_kid admit
        surface/codec.rs:axiom_kof admit
        surface/codec.rs:write_bytes_len uninterp
        surface/codec.rs:axiom_write_bytes_len admit
        txn_types/lock.rs:to_bytes external_body
        txn_types/lock.rs:parse_lock external_body
        txn_types/lock.rs:parse external_body
        txn_types/lock.rs:to_bytes assume_spec
        txn_types/types.rs:from_raw external_body
        txn_types/types.rs:into_raw external_body
        txn_types/types.rs:to_raw external_body
        txn_types/types.rs:append_ts external_body
        txn_types/types.rs:append_ts_inplace external_body
        txn_types/types.rs:decode_ts external_body
        txn_types/types.rs:truncate_ts external_body
        txn_types/types.rs:decode_ts_from external_body
        txn_types/types.rs:is_user_key_eq external_body
        txn_types/types.rs:is_encoded_from external_body
        txn_types/write.rs:parse external_body
        txn_types/write.rs:to_bytes external_body
        surface/codec.rs:axiom_lock_bytes_len admit
        surface/codec.rs:axiom_with_ts_prefix admit
    """,
    "T4 key order": """
        surface/codec.rs:lex_lt uninterp
        surface/codec.rs:axiom_lex_lt_order admit
        surface/codec.rs:axiom_lex_lt_trans admit
        surface/views.rs:least_ge uninterp
        surface/views.rs:least_gt uninterp
        surface/views.rs:axiom_least_ge admit
        surface/views.rs:axiom_least_gt admit
    """,
    "T4 key hash": """
        surface/codec.rs:key_hash uninterp
        txn_types/types.rs:gen_hash external_body
        storage/txn/latch.rs:hash_key external_body
    """,
    "T4 std gaps": """
        storage/kv/mod.rs:from_modifies external_body
        storage/mvcc/reader/reader.rs:take_statistics external_body
        storage/mvcc/txn.rs:take_guards external_body
        storage/mvcc/txn.rs:take_locks_for_1pc external_body
        storage/mvcc/txn.rs:take_new_locks external_body
        storage/txn/commands/mod.rs:new external_body
        surface/host_types.rs:default assume_spec
        txn_types/lock.rs:cow_lock_ref external_body
        txn_types/lock.rs:cow_lock_owned external_body
        txn_types/timestamp.rs:ts_set_has uninterp
        txn_types/timestamp.rs:contains assume_spec
        txn_types/timestamp.rs:default assume_spec
        txn_types/types.rs:clone external_body
        storage/txn/actions/acquire_pessimistic_lock.rs:primary_to_vec external_body
        storage/txn/actions/acquire_pessimistic_lock.rs:primary_box external_body
        storage/txn/commands/acquire_pessimistic_lock.rs:old_values_default external_body
        storage/txn/commands/acquire_pessimistic_lock_resumed.rs:extend_vec external_body
        storage/txn/actions/prewrite.rs:primary_to_vec external_body
        storage/txn/actions/prewrite.rs:clone_secondaries external_body
        storage/txn/actions/prewrite.rs:clone_lock external_body
        storage/txn/commands/resolve_lock.rs:axiom_timestamp_key_model assume
        storage/txn/commands/resolve_lock.rs:sort_dedup_known external_body
        surface/host_types.rs:replace assume_spec
        surface/host_types.rs:take assume_spec
        surface/host_types.rs:drop assume_spec
        storage/txn/commands/prewrite.rs:old_values_default external_body
        storage/txn/commands/prewrite.rs:sort_mutations_by_key external_body
        storage/txn/commands/prewrite.rs:write_data_default external_body
        storage/mvcc/reader/point_getter.rs:bytes_to_vec external_body
        storage/txn/latch.rs:shrink_if_small external_body
        storage/txn/latch.rs:sort_dedup external_body
        storage/txn/latch.rs:next_power_of_two external_body
    """,
    "T5 concurrency manager": """
        storage/txn/actions/acquire_pessimistic_lock.rs:update_max_ts_acquire external_body
        storage/txn/actions/prewrite.rs:update_max_ts_prewrite external_body
        storage/txn/commands/check_txn_status.rs:update_max_ts_check external_body
        storage/txn/commands/check_secondary_locks.rs:update_max_ts_csl external_body
        storage/txn/commands/cleanup.rs:update_max_ts_cleanup external_body
        shims/concurrency_manager.rs:cm_lock_key external_body
        shims/concurrency_manager.rs:cm_lock_slot external_body
        shims/concurrency_manager.rs:slot_max_ts external_body
        shims/concurrency_manager.rs:slot_set external_body
        shims/concurrency_manager.rs:cm_unlock_slot external_body
        shims/concurrency_manager.rs:cm_peek_key external_body
        shims/concurrency_manager.rs:lemma_fence external_body
    """,
    "T5 error kinds": """
        storage/errors.rs:error_from uninterp
        storage/errors.rs:axiom_error_from_inner admit
        storage/errors.rs:from assume_spec
        storage/mvcc/mod.rs:error_from uninterp
        storage/mvcc/mod.rs:axiom_error_from_inner admit
        storage/mvcc/mod.rs:axiom_error_from_kv admit
        storage/mvcc/mod.rs:axiom_error_from_codec admit
        storage/mvcc/mod.rs:axiom_error_from_txn_types admit
        storage/mvcc/mod.rs:from assume_spec
        storage/txn/mod.rs:error_from uninterp
        storage/txn/mod.rs:axiom_error_from_inner admit
        storage/txn/mod.rs:from assume_spec
        txn_types/mod.rs:error_from uninterp
        txn_types/mod.rs:axiom_error_from_inner admit
        txn_types/mod.rs:from assume_spec
        storage/txn/commands/acquire_pessimistic_lock.rs:multi_key_conflict_error external_body
        storage/txn/actions/prewrite.rs:box_error external_body
        storage/txn/actions/prewrite.rs:other_error external_body
        storage/txn/actions/prewrite.rs:other_error_generation external_body
        storage/txn/actions/prewrite.rs:lock_info external_body
        storage/txn/actions/prewrite.rs:write_conflict_error external_body
        storage/txn/actions/prewrite.rs:assertion_failed_error external_body
        storage/txn/actions/prewrite.rs:commit_ts_too_large external_body
        storage/txn/mod.rs:from_mvcc external_body
        storage/mvcc/mod.rs:default_not_found_error external_body
    """,
    "T5 scheduler shims": """
        storage/txn/commands/resolve_lock.rs:next_read_phase external_body
        storage/txn/latch.rs:take_at external_body
        storage/txn/latch.rs:take_slot external_body
        storage/txn/latch.rs:put_slot external_body
        storage/txn/scheduler.rs:new external_body
        storage/txn/scheduler.rs:execute external_body
        storage/txn/scheduler.rs:unwrap_normal_request_callback external_body
        storage/txn/scheduler.rs:on_acquired_locks_finished assume_spec
        storage/txn/scheduler.rs:get_sched_pool external_body
        storage/txn/scheduler.rs:is_undetermined_error*2 external_body
        storage/txn/scheduler.rs:get_txn_status_cache external_body
        storage/txn/scheduler.rs:new_for_port external_body
        storage/txn/scheduler.rs:cmisc_fields external_body
        storage/txn/task.rs:force_create external_body
        storage/txn/task.rs:tracker_token external_body
        storage/txn/task.rs:cmd_mut external_body
        storage/txn/task.rs:process_write external_body
        storage/txn/task.rs:process_read external_body
        storage/txn/sched_pool.rs:new assume_spec
        storage/txn/sched_pool.rs:poll_spawned external_body
        surface/host_types.rs:gen_lock assume_spec
        storage/txn/scheduler.rs:pipelined_for external_body
        storage/txn/scheduler.rs:in_memory_for external_body
        storage/txn/scheduler.rs:take_map external_body
        storage/txn/scheduler.rs:put_map external_body
        storage/txn/scheduler.rs:on_acquired_locks_finished external_body
        surface/host_types.rs:cmd_readonly uninterp
        surface/host_types.rs:insert_committed assume_spec
    """,
    "T5 mvcc and key helpers": """
        storage/kv/mod.rs:size external_body
        storage/mvcc/reader/reader.rs:get*2 external_body
        storage/mvcc/reader/reader.rs:load_data*2 external_body
        storage/mvcc/txn.rs:put_pessimistic_lock external_body
        txn_types/types.rs:eq external_body
        txn_types/types.rs:from_encoded_slice external_body
        txn_types/write.rs:as_ref external_body
        txn_types/write.rs:to_owned external_body
        txn_types/write.rs:protected_marker_vec external_body
        txn_types/write.rs:is_protected external_body
        storage/types.rs:push external_body
        storage/txn/commands/check_secondary_locks.rs:unwrap_none_checked external_body
        storage/mvcc/reader/scanner.rs:has_data_in_range external_body
        storage/txn/commands/prewrite.rs:into_prewriter external_body
    """,
    "T5 resumed-acquire arms": """
        storage/txn/commands/acquire_pessimistic_lock_resumed.rs:waiting_arm external_body
        storage/txn/commands/acquire_pessimistic_lock_resumed.rs:failed_arm external_body
    """,
    "T5 Send/Sync": """
        storage/txn/scheduler.rs:TaskSlotCell unsafe_impl
        storage/txn/scheduler.rs:PoolCell unsafe_impl
        shims/tikv_util/lru.rs:LruCache unsafe_impl
        storage/txn/txn_status_cache.rs:TxnStatusCache unsafe_impl
        storage/txn/scheduler.rs:TxnScheduler unsafe_impl
    """,
    "D3 engine": """
        storage/kv/cursor.rs:Cursor external_type
        storage/kv/cursor.rs:cur_cf uninterp
        storage/kv/cursor.rs:cur_pos uninterp
        storage/kv/cursor.rs:cur_prefix uninterp
        storage/kv/cursor.rs:seek external_body
        storage/kv/cursor.rs:near_seek external_body
        storage/kv/cursor.rs:get external_body
        storage/kv/cursor.rs:key external_body
        storage/kv/cursor.rs:value external_body
        storage/kv/cursor.rs:next external_body
        storage/kv/cursor.rs:valid external_body
        storage/kv/cursor.rs:CursorBuilder external_type
        storage/kv/cursor.rs:cb_view uninterp
        storage/kv/cursor.rs:cb_cf uninterp
        storage/kv/cursor.rs:cb_lower uninterp
        storage/kv/cursor.rs:cb_upper uninterp
        storage/kv/cursor.rs:cb_prefix uninterp
        storage/kv/cursor.rs:cb_mem uninterp
        storage/kv/cursor.rs:new external_body
        storage/kv/cursor.rs:fill_cache external_body
        storage/kv/cursor.rs:prefix_seek external_body
        storage/kv/cursor.rs:scan_mode external_body
        storage/kv/cursor.rs:range external_body
        storage/kv/cursor.rs:hint_min_ts external_body
        storage/kv/cursor.rs:hint_max_ts external_body
        storage/kv/cursor.rs:key_only external_body
        storage/kv/cursor.rs:max_skippable_internal_keys external_body
        storage/kv/cursor.rs:missing_range external_body
        storage/kv/cursor.rs:build external_body
        storage/txn/commands/prewrite.rs:snapshot_clone external_body
    """,
    "D9 client": """
        surface/ready.rs:premise_not_given_up external_body
    """,
    "T6 assumed facts": """
        storage/txn/scheduler.rs:gen_id assume
        surface/pess_async.rs:premise_pess_async_rb external_body
        surface/onepc_pess_host.rs:premise_pess_1pc_rb external_body
        surface/onepc_pess_host.rs:premise_pess_1pc_fresh external_body
        storage/txn/scheduler.rs:run_next assume
    """,
    "scope": """
        storage/mvcc/reader/reader.rs:key_exist external_body
        storage/mvcc/reader/reader.rs:get_old_value external_body
        storage/mvcc/reader/reader.rs:get_value external_body
        storage/mvcc/reader/reader.rs:load_in_memory_pessimistic_lock external_body
        storage/mvcc/reader/reader.rs:create_data_cursor external_body
        storage/mvcc/reader/reader.rs:create_lock_cursor_if_not_exist external_body
        storage/mvcc/txn.rs:put_shared_locks external_body
        txn_types/lock.rs:check_ts_conflict_rc_check_ts external_body
        txn_types/lock.rs:contains_start_ts assume_spec
        txn_types/lock.rs:get_lock assume_spec
        txn_types/lock.rs:remove_lock assume_spec
        txn_types/lock.rs:is_empty assume_spec
        txn_types/lock.rs:update_lock assume_spec
        txn_types/lock.rs:is_shrink_only assume_spec
        txn_types/lock.rs:new assume_spec
        txn_types/lock.rs:insert_lock assume_spec
        txn_types/lock.rs:into_lock assume_spec
        txn_types/types.rs:insert_old_value_if_resolved external_body
        storage/txn/actions/common.rs:next_last_change_info external_body
        storage/txn/actions/acquire_pessimistic_lock.rs:last_change_ts_enabled external_body
        storage/txn/actions/prewrite.rs:last_change_ts_enabled external_body
        storage/txn/actions/prewrite.rs:check_assertion external_body
        storage/txn/actions/check_txn_status.rs:rollback_shared_lock external_body
        storage/txn/sched_pool.rs:tls_can_enable external_body
        surface/host_types.rs:features_enabled uninterp
        storage/txn/commands/prewrite.rs:status_cache_committed external_body
        storage/mvcc/reader/point_getter.rs:slice_ge external_body
        storage/mvcc/reader/point_getter.rs:rc_check_ts_conflict_error external_body
        storage/mvcc/reader/point_getter.rs:load_data_from_lock external_body
        storage/txn/scheduler.rs:take_task_cb external_body
        storage/txn/scheduler.rs:store_lock_changes external_body
        storage/txn/scheduler.rs:schedule_awakened_pessimistic_locks external_body
        surface/host_types.rs:undetermined uninterp
    """,
    "no claim: type shells": """
        surface/host_types.rs:ExDynError external_type
        surface/host_types.rs:ExEngineTraitsError external_type
        surface/host_types.rs:ExProtobufError external_type
        surface/host_types.rs:ExInvalidMaxTsUpdate external_type
        surface/host_types.rs:ExWaitForEntry external_type
        surface/host_types.rs:ExTxnStatusCache external_type
        surface/host_types.rs:ExWriteResultLockInfo external_type
        surface/host_types.rs:ExMvccInfo external_type
        surface/host_types.rs:ExPessimisticLockResults external_type
        surface/host_types.rs:ExPessimisticLockKeyResult external_type
        surface/host_types.rs:ExRegionEpoch external_type
        surface/host_types.rs:ExCodecError external_type
        surface/host_types.rs:ExKvError external_type
        surface/host_types.rs:ExLockInfo external_type
        surface/host_types.rs:ExSstMeta external_type
        surface/host_types.rs:ExDeadline external_type
        surface/host_types.rs:ExTxnExt external_type
        surface/host_types.rs:ExConcurrencyManager external_type
        surface/host_types.rs:ExRawKeyGuard external_type
        surface/host_types.rs:ExRawSlotGuard external_type
        surface/host_types.rs:ExIterOptions external_type
        surface/host_types.rs:ExReadOptions external_type
        surface/host_types.rs:ExWaitTimeout external_type
        txn_types/lock.rs:ExSharedLocks external_type
        txn_types/timestamp.rs:ExTsSet external_type
        surface/host_types.rs:ExLockWaitContextSharedState external_type
        surface/host_types.rs:ExFeature external_type
        surface/host_types.rs:ExStorageCallback external_type
        surface/host_types.rs:ExPessimisticLockKeyCallback external_type
        surface/host_types.rs:ExTaskMetadata external_type
        surface/host_types.rs:ExLockWaitEntry external_type
        surface/host_types.rs:ExLockWaitQueues external_type
        surface/host_types.rs:ExSpawnedFutures external_type
        surface/host_types.rs:ExOwnedAllocated external_type
        surface/host_types.rs:ExMemoryQuota external_type
        surface/host_types.rs:ExQuotaLimiter external_type
        surface/host_types.rs:ExInstant external_type
        surface/host_types.rs:ExTrackerToken external_type
        surface/host_types.rs:ExRequestType external_type
        surface/host_types.rs:ExResourceGroupManager external_type
        surface/host_types.rs:ExFlowController external_type
        surface/host_types.rs:ExCausalTsProviderImpl external_type
        surface/host_types.rs:ExTokioMutex external_type
        surface/host_types.rs:ExResourceTagFactory external_type
        surface/host_types.rs:ExFeatureGate external_type
        surface/host_types.rs:ExDeadlineError external_type
        surface/host_types.rs:ExSystemTime external_type
    """,
    "no claim: replies and labels": """
        surface/host_types.rs:new_success assume_spec
        surface/host_types.rs:with_capacity assume_spec
        surface/host_types.rs:push assume_spec
        surface/host_types.rs:get_version assume_spec
        txn_types/lock.rs:into_lock_info external_body
        txn_types/lock.rs:into_lock_info assume_spec
        storage/txn/commands/acquire_pessimistic_lock.rs:waiter_lock_info external_body
        storage/txn/commands/acquire_pessimistic_lock.rs:results_waiting external_body
        storage/txn/commands/acquire_pessimistic_lock.rs:no_wait_reply external_body
        surface/host_types.rs:tag assume_spec
        surface/host_types.rs:readonly assume_spec
        surface/host_types.rs:write_bytes assume_spec
        surface/host_types.rs:priority assume_spec
        surface/host_types.rs:deadline assume_spec
        surface/host_types.rs:request_type assume_spec
        surface/host_types.rs:incr_cmd_metric assume_spec
        surface/host_types.rs:ctx assume_spec
        surface/host_types.rs:resource_control_ctx assume_spec
        surface/host_types.rs:from_ctx assume_spec
    """,
    "no claim: metrics and clocks": """
        storage/kv/stats.rs:mut_cf_statistics external_body
        storage/txn/commands/acquire_pessimistic_lock.rs:record_reply_size external_body
        storage/txn/commands/check_secondary_locks.rs:meter_lock_info external_body
        storage/txn/commands/check_secondary_locks.rs:meter_network_out external_body
        shims/tracker.rs:with_tracker external_body
        shims/tracker.rs:set_tls_tracker_token external_body
        shims/tracker.rs:get_tls_tracker_token external_body
        storage/metrics.rs:observe external_body
        storage/txn/scheduler.rs:add_running_write_bytes external_body
        storage/txn/scheduler.rs:sub_running_write_bytes external_body
        surface/host_types.rs:now*2 assume_spec
        surface/host_types.rs:saturating_elapsed_nanos assume_spec
        surface/host_types.rs:saturating_nanos_since assume_spec
        surface/host_types.rs:saturating_elapsed_secs assume_spec
        surface/host_types.rs:check assume_spec
    """,
    "no claim: unreachable arms": """
        storage/txn/commands/acquire_pessimistic_lock.rs:shrink_arm external_body
        storage/txn/commands/acquire_pessimistic_lock_resumed.rs:shrink_arm external_body
        storage/txn/actions/check_txn_status.rs:unexpected_txn_record external_body
        storage/txn/scheduler.rs:wake_pessimistic_port*2 external_body
        storage/txn/scheduler.rs:put_back_lock_wait_entries*2 external_body
        storage/txn/scheduler.rs:write_lock_expected external_body
        storage/txn/scheduler.rs:unreachable_no_task external_body
        storage/txn/scheduler.rs:unreachable_no_ctx external_body
        storage/txn/scheduler.rs:panic_undetermined external_body
        storage/txn/scheduler.rs:unreachable_cb_taken external_body
        storage/txn/scheduler.rs:assert_cb_taken_early external_body
        storage/txn/task.rs:unreachable_no_cmd external_body
        storage/txn/task.rs:unreachable_no_cmd_val external_body
    """,
}


def main():
    place = {}
    for group, text in GROUPS.items():
        for key in text.split("\n"):
            key = key.strip()
            if key:
                assert key not in place, f"placed twice: {key}"
                place[key] = group
    count = collections.Counter()
    items = collections.defaultdict(list)
    seen = set()
    for line in MANIFEST.read_text().splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        name, kind = line.split()[:2]
        key = f"{name} {kind}"
        if key not in place:
            sys.exit(f"not placed: {key}")
        seen.add(key)
        m = re.search(r"\*(\d+)$", name)
        count[place[key]] += int(m.group(1)) if m else 1
        items[place[key]].append(line)
    gone = sorted(set(place) - seen)
    if gone:
        sys.exit("placed but not in the manifest: " + ", ".join(gone))
    prefix = sys.argv[1] if len(sys.argv) > 1 else None
    for group in GROUPS:
        if prefix is None:
            print(f"{count[group]:4}  {group}")
        elif group.startswith(prefix):
            for line in items[group]:
                print(f"{group} | {line[:150]}")
    if prefix is None:
        for head in ("T4", "T5", "no claim"):
            print(f"{sum(v for k, v in count.items() if k.startswith(head)):4}  {head} in all")
        print(f"{sum(count.values()):4}  total")


if __name__ == "__main__":
    main()
