//! ghost-log survey reproduction (scratch clone only, not upstream).
//!
//! `Controller::offset_commit` (administrator.rs) fences the commit against the group state it has
//! *cached*, writes the offsets to storage (`commit_offset` -> `Storage::offset_commit`), and only
//! then runs the conditional `update_group`. When the cache is missing or stale the conditional
//! write fails as Outdated, the loop reloads the group, the fence now rejects the commit, and the
//! client is told UnknownMemberId -- but the offsets were already written.

use std::slice;

use anyhow::{Result, anyhow};
use nisshi_broker::coordinator::group::{Coordinator as _, OffsetCommit, administrator::Controller};
use nisshi_sans_io::{
    Body, ErrorCode, JoinGroupResponse, MetadataResponse, create_topics_request::CreatableTopic,
    metadata_response::{MetadataResponsePartition, MetadataResponseTopic},
    offset_commit_request::{OffsetCommitRequestPartition, OffsetCommitRequestTopic},
    OffsetCommitResponse,
};
use nisshi_service::{BytesFrameLayer, ConsumerGroupLayer, FrameBytesLayer, FrameRouteService};
use nisshi_broker::service::coordinator::services;
use nisshi_storage::{Storage, Topition};
use rama::{Layer as _, Service};
use rand::{prelude::*, rng};
use uuid::Uuid;

use crate::common::{alphanumeric_string, memory_storage, register_broker};

async fn serve<S>(service: &S, input: Option<Body>) -> Result<Body>
where S: Service<Option<Body>, Output = Body>, S::Error: Into<anyhow::Error> {
    service.serve(input).await.map_err(Into::into)
}

fn commit_codes(body: &Body) -> Vec<i16> {
    match body {
        Body::OffsetCommitResponse(OffsetCommitResponse { topics: Some(topics), .. }) => topics
            .iter()
            .flat_map(|t| t.partitions.iter().flatten().map(|p| p.error_code))
            .collect(),
        other => panic!("expecting offset commit response: {other:?}"),
    }
}

fn topics(topic: &str, offset: i64) -> Vec<OffsetCommitRequestTopic> {
    vec![OffsetCommitRequestTopic::default().name(topic.into()).partitions(Some(vec![
        OffsetCommitRequestPartition::default()
            .partition_index(0)
            .committed_offset(offset)
            .committed_leader_epoch(Some(0))
            .commit_timestamp(None)
            .committed_metadata(Some("".into())),
    ]))]
}

async fn setup() -> Result<(impl Storage + Clone, String, String, i32, String)> {
    let (cluster, node) = (Uuid::now_v7(), rng().random_range(0..i32::MAX));
    let storage = memory_storage(cluster, node).await?;
    register_broker(cluster.to_string(), node, &storage).await?;
    let topic = alphanumeric_string(15);
    _ = storage
        .create_topic(
            CreatableTopic::default().name(topic.clone()).num_partitions(1).replication_factor(0)
                .assignments(Some([].into())).configs(Some([].into())),
            false,
        )
        .await?;

    // form a one-member group through broker 1 (join, join, sync)
    let c1 = Controller::with_storage(storage.clone())?;
    let group = alphanumeric_string(15);
    let metadata = MetadataResponse::default().topics(Some(vec![
        MetadataResponseTopic::default().name(Some(topic.clone())).partitions(Some(vec![
            MetadataResponsePartition::default().partition_index(0),
        ])),
    ]));
    let route = services(FrameRouteService::<nisshi_broker::Error>::builder(), c1.clone())
        .and_then(|b| b.build().map_err(Into::into))?;
    let consumer = (ConsumerGroupLayer::new(group.clone(), [topic.as_str()], metadata), FrameBytesLayer, BytesFrameLayer::default()).into_layer(route);
    let required = serve(&consumer, None).await?;
    let joined = serve(&consumer, Some(required)).await?;
    let Body::JoinGroupResponse(JoinGroupResponse { error_code, generation_id, ref member_id, .. }) = joined
    else { return Err(anyhow!("join: {joined:?}")) };
    assert_eq!(i16::from(ErrorCode::None), error_code);
    let member_id = member_id.clone();
    let _synced = serve(&consumer, Some(joined)).await?;

    // the member commits offset 10 through broker 1: accepted
    let t = topics(&topic, 10);
    let body = c1.offset_commit(OffsetCommit { group_id: &group, generation_id_or_member_epoch: Some(generation_id),
        member_id: Some(&member_id), group_instance_id: None, retention_time_ms: None, topics: Some(&t) }).await?;
    assert_eq!(vec![i16::from(ErrorCode::None)], commit_codes(&body));
    Ok((storage, group, member_id, generation_id, topic))
}

async fn stored(storage: &impl Storage, group: &str, topic: &str) -> Result<Option<i64>> {
    let tp = Topition::new(topic.to_owned(), 0);
    Ok(storage.offset_fetch(Some(group), slice::from_ref(&tp), None).await?.get(&tp).copied())
}

/// A generation-less (admin / simple-consumer) commit to a group that has a live member, sent to a
/// broker whose cache does not hold the group (e.g. restarted).
#[tokio::test]
async fn rejected_generationless_commit_still_writes_offsets() -> Result<()> {
    let (storage, group, _member, _gen, topic) = setup().await?;
    assert_eq!(Some(10), stored(&storage, &group, &topic).await?);

    let restarted = Controller::with_storage(storage.clone())?;
    let t = topics(&topic, 999);
    let body = restarted.offset_commit(OffsetCommit { group_id: &group, generation_id_or_member_epoch: None,
        member_id: None, group_instance_id: None, retention_time_ms: None, topics: Some(&t) }).await?;
    let codes = commit_codes(&body);
    let after = stored(&storage, &group, &topic).await?;
    println!("response codes {codes:?} (UnknownMemberId = {}), stored offset now {after:?}", i16::from(ErrorCode::UnknownMemberId));
    assert_eq!(vec![i16::from(ErrorCode::UnknownMemberId)], codes, "commit is rejected");
    assert_eq!(Some(999), after, "BUG: the rejected commit's offset was written anyway");
    Ok(())
}

/// A member removed through broker 2 commits through broker 1, whose cache still lists it.
#[tokio::test]
async fn fenced_member_commit_via_stale_broker_still_writes_offsets() -> Result<()> {
    let (storage, group, member, generation_id, topic) = setup().await?;
    let c1 = Controller::with_storage(storage.clone())?;
    // warm broker 1's cache with the current group (a heartbeat from the member)
    _ = c1.heartbeat(&group, generation_id, &member, None).await?;
    // broker 2 removes the member
    let c2 = Controller::with_storage(storage.clone())?;
    let left = c2.leave(&group, Some(&member), None).await?;
    println!("leave via broker 2: {left:?}");
    // the removed member commits through broker 1
    let t = topics(&topic, 777);
    let body = c1.offset_commit(OffsetCommit { group_id: &group, generation_id_or_member_epoch: Some(generation_id),
        member_id: Some(&member), group_instance_id: None, retention_time_ms: None, topics: Some(&t) }).await?;
    let codes = commit_codes(&body);
    let after = stored(&storage, &group, &topic).await?;
    println!("response codes {codes:?}, stored offset now {after:?}");
    assert_ne!(vec![i16::from(ErrorCode::None)], codes, "commit is rejected");
    assert_eq!(Some(777), after, "BUG: the fenced member's offset was written anyway");
    Ok(())
}
