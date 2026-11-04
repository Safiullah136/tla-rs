//! [DL1] Port of delta-rs `crates/core/src/kernel/transaction/mod.rs` (lines 171-223, 302-313, 450-545, 626-1047) at the pin of third_party/delta-rs.lock.
//! Edits are marked `[port, T..]` and registered in docs/ghost-log/delta-rs/port-audit.md.

#[derive(thiserror::Error, Debug)]
pub enum TransactionError {
    /// Version already exists
    #[error("Tried committing existing table version: {0}")]
    VersionAlreadyExists(Version),

    /// Error returned when reading the delta log object failed.
    #[error("Error serializing commit log to json: {json_err}")]
    SerializeLogJson {
        /// Commit log record JSON serialization error.
        json_err: serde_json::error::Error,
    },

    /// Error returned when reading the delta log object failed.
    #[error("Log storage error: {}", .source)]
    ObjectStore {
        /// Storage error details when reading the delta log object failed.
        #[from]
        source: ObjectStoreError,
    },

    /// Error returned when a commit conflict occurred
    #[error("Failed to commit transaction: {0}")]
    CommitConflict(#[from] CommitConflictError),

    /// Error returned when maximum number of commit trioals is exceeded
    #[error("Failed to commit transaction: {0}")]
    MaxCommitAttempts(i32),

    /// The transaction includes Remove action with data change but Delta table is append-only
    #[error(
        "The transaction includes Remove action with data change but Delta table is append-only"
    )]
    DeltaTableAppendOnly,

    /// Error returned when unsupported table features are required
    #[error("Unsupported table features required: {0:?}")]
    UnsupportedTableFeatures(Vec<TableFeature>),

    /// Error returned when table features are required but not specified
    #[error("Table features must be specified, please specify: {0:?}")]
    TableFeaturesRequired(TableFeature),

    /// The transaction failed to commit due to an error in an implementation-specific layer.
    /// Currently used by DynamoDb-backed S3 log store when database operations fail.
    #[error("Transaction failed: {msg}")]
    LogStoreError {
        /// Detailed message for the commit failure.
        msg: String,
        /// underlying error in the log store transactional layer.
        source: Box<dyn std::error::Error + Send + Sync + 'static>,
    },
}
#[derive(Debug)]
pub struct CommitData {
    /// The actions
    pub actions: Vec<Action>,
    /// The Operation
    pub operation: DeltaOperation,
    /// The Metadata
    pub app_metadata: HashMap<String, Value>,
    /// Application specific transaction
    pub app_transactions: Vec<Transaction>,
}

impl CommitData {
    /// Create new data to be committed
    pub fn new(
        mut actions: Vec<Action>,
        operation: DeltaOperation,
        mut app_metadata: HashMap<String, Value>,
        app_transactions: Vec<Transaction>,
    ) -> Self {
        if let Some(Action::CommitInfo(commit_info)) = actions
            .iter_mut()
            .find(|action| matches!(action, Action::CommitInfo(..)))
        {
            // Callers that provide a CommitInfo action own generated typed fields such as
            // timestamp and engineInfo. Flattened app metadata overrides custom keys, and callers
            // may provide clientVersion for compatibility.
            assign_commit_info_metadata(commit_info, &mut app_metadata);
        } else {
            let mut commit_info = operation.get_commit_info();
            commit_info.timestamp = Some(Utc::now().timestamp_millis());
            // clientVersion is provenance metadata, but it is not reserved. Callers can override it
            // while engineInfo remains a generated typed CommitInfo field.
            app_metadata
                .entry("clientVersion".to_string())
                .or_insert(Value::String(format!("delta-rs.{}", crate_version())));
            assign_commit_info_metadata(&mut commit_info, &mut app_metadata);
            // commit info should be the first action to support in-commit timestamps.
            actions.insert(0, Action::CommitInfo(commit_info));
        }

        for txn in &app_transactions {
            actions.push(Action::Txn(txn.clone()))
        }

        CommitData {
            actions,
            operation,
            app_metadata,
            app_transactions,
        }
    }

    /// Obtain the byte representation of the commit.
    pub fn get_bytes(&self) -> Result<bytes::Bytes, TransactionError> {
        let mut jsons = Vec::<String>::new();
        for action in &self.actions {
            let json = serde_json::to_string(action)
                .map_err(|e| TransactionError::SerializeLogJson { json_err: e })?;
            jsons.push(json);
        }
        Ok(bytes::Bytes::from(jsons.join("\n")))
    }

    /// Update num_retries in operationMetrics within serialized bytes.
    /// This allows updating the retry count without re-serializing all actions.
    pub fn update_retry_count_in_bytes(
        bytes: &Bytes,
        num_retries: u64,
    ) -> Result<Bytes, TransactionError> {
        let bytes_str = std::str::from_utf8(bytes.as_ref())
            .expect("Delta log bytes should always be valid UTF-8");

        let lines: Vec<&str> = bytes_str.split('\n').collect();
        let mut updated_lines = Vec::with_capacity(lines.len());

        for line in lines {
            if line.contains("\"commitInfo\"") {
                let mut action: Value = serde_json::from_str(line)
                    .map_err(|e| TransactionError::SerializeLogJson { json_err: e })?;

                if let Some(commit_info) = action.get_mut("commitInfo")
                    && let Some(Value::Object(metrics)) = commit_info.get_mut("operationMetrics")
                {
                    metrics.insert("num_retries".to_string(), Value::Number(num_retries.into()));
                }
                // Serialize just this updated line
                let updated_line = serde_json::to_string(&action)
                    .map_err(|e| TransactionError::SerializeLogJson { json_err: e })?;
                updated_lines.push(updated_line);
            } else {
                // Keep other action lines unchanged (Add, Remove, etc.)
                updated_lines.push(line.to_string());
            }
        }

        Ok(Bytes::from(updated_lines.join("\n")))
    }
}

#[derive(Clone, Debug, Copy)]
/// Properties for post commit hook.
pub struct PostCommitHookProperties {
    create_checkpoint: bool,
    /// Override the EnableExpiredLogCleanUp setting, if None config setting is used
    cleanup_expired_logs: Option<bool>,
}

pub struct CommitBuilder {
    actions: Vec<Action>,
    app_metadata: HashMap<String, Value>,
    app_transaction: Vec<Transaction>,
    max_retries: usize,
    post_commit_hook: Option<PostCommitHookProperties>,
    read_files: Option<Arc<[Add]>>,
}

impl Default for CommitBuilder {
    fn default() -> Self {
        CommitBuilder {
            actions: Vec::new(),
            app_metadata: HashMap::new(),
            app_transaction: Vec::new(),
            max_retries: DEFAULT_RETRIES,
            post_commit_hook: None,
            read_files: None,
        }
    }
}

impl<'a> CommitBuilder {
    /// Actions to be included in the commit
    pub fn with_actions(mut self, actions: Vec<Action>) -> Self {
        self.actions = actions;
        self
    }

    /// Metadata for the operation performed like metrics, user, and notebook
    pub fn with_app_metadata(mut self, app_metadata: HashMap<String, Value>) -> Self {
        self.app_metadata = app_metadata;
        self
    }

    /// Maximum number of times to retry the transaction before failing to commit
    pub fn with_max_retries(mut self, max_retries: usize) -> Self {
        self.max_retries = max_retries;
        self
    }

    /// Specify all the post commit hook properties
    pub fn with_post_commit_hook(mut self, post_commit_hook: PostCommitHookProperties) -> Self {
        self.post_commit_hook = Some(post_commit_hook);
        self
    }

    /// Files read by the transaction, checked against files removed by concurrent commits.
    ///
    /// If not set, all files matching the operation's read predicate are treated as read, or all
    /// files in the table if there is none. Concurrently added files are still checked against
    /// the read predicate. Files not listed are not checked, so an incomplete list can let a
    /// conflicting commit through.
    pub fn with_read_files(mut self, read_files: impl Into<Arc<[Add]>>) -> Self {
        self.read_files = Some(read_files.into());
        self
    }

    /// Prepare a Commit operation using the configured builder
    ///
    /// `log_store` is the store the commit is written through. Inside an operation this is the
    /// operation-scoped store; a standalone commit writes through the table's store directly.
    pub fn build(
        self,
        table_data: Option<&'a dyn TableReference>,
        log_store: LogStoreRef,
        operation: DeltaOperation,
    ) -> PreCommit<'a> {
        let data = CommitData::new(
            self.actions,
            operation,
            self.app_metadata,
            self.app_transaction,
        );
        PreCommit {
            log_store,
            table_data,
            max_retries: self.max_retries,
            data,
            post_commit_hook: self.post_commit_hook,
            read_files: self.read_files,
        }
    }
}

/// Represents a commit that has not yet started but all details are finalized
pub struct PreCommit<'a> {
    log_store: LogStoreRef,
    table_data: Option<&'a dyn TableReference>,
    data: CommitData,
    max_retries: usize,
    post_commit_hook: Option<PostCommitHookProperties>,
    read_files: Option<Arc<[Add]>>,
}

impl<'a> IntoFuture for PreCommit<'a> {
    type Output = DeltaResult<FinalizedCommit>;
    type IntoFuture = BoxFuture<'a, Self::Output>;

    fn into_future(self) -> Self::IntoFuture {
        Box::pin(async move { self.into_prepared_commit_future().await?.await?.await })
    }
}

impl<'a> PreCommit<'a> {
    /// Prepare the commit but do not finalize it
    pub fn into_prepared_commit_future(self) -> BoxFuture<'a, DeltaResult<PreparedCommit<'a>>> {
        let this = self;

        // Write delta log entry as temporary file to storage. For the actual commit,
        // the temporary file is moved (atomic rename) to the delta log folder within `commit` function.
        async fn write_tmp_commit(
            log_entry: Bytes,
            store: ObjectStoreRef,
        ) -> DeltaResult<CommitOrBytes> {
            let token = uuid::Uuid::new_v4().to_string();
            let path = Path::from_iter([DELTA_LOG_FOLDER, &format!("_commit_{token}.json.tmp")]);
            store.put(&path, log_entry.into()).await?;
            Ok(CommitOrBytes::TmpCommit(path))
        }

        Box::pin(async move {
            if let Some(table_reference) = this.table_data {
                PROTOCOL.can_commit(table_reference, &this.data.actions, &this.data.operation)?;
            }
            let log_entry = this.data.get_bytes()?;

            // The committer decides how the payload is prepared: conditional-put stores take the
            // bytes, rename-based stores need a temporary commit file first.
            let committer = this.log_store.committer();
            let commit_or_bytes = match committer.payload_kind() {
                PayloadKind::Bytes => CommitOrBytes::LogBytes(log_entry),
                PayloadKind::TmpCommit => {
                    write_tmp_commit(log_entry, this.log_store.object_store()).await?
                }
            };

            Ok(PreparedCommit {
                commit_or_bytes,
                committer,
                log_store: this.log_store,
                table_data: this.table_data,
                max_retries: this.max_retries,
                data: this.data,
                post_commit: this.post_commit_hook,
                read_files: this.read_files,
            })
        })
    }
}

/// Represents an inflight commit
pub struct PreparedCommit<'a> {
    commit_or_bytes: CommitOrBytes,
    committer: Arc<dyn Committer>,
    log_store: LogStoreRef,
    data: CommitData,
    table_data: Option<&'a dyn TableReference>,
    max_retries: usize,
    post_commit: Option<PostCommitHookProperties>,
    read_files: Option<Arc<[Add]>>,
}

impl PreparedCommit<'_> {
    /// The temporary commit file created
    pub fn commit_or_bytes(&self) -> &CommitOrBytes {
        &self.commit_or_bytes
    }
}

impl<'a> IntoFuture for PreparedCommit<'a> {
    type Output = DeltaResult<PostCommit>;
    type IntoFuture = BoxFuture<'a, Self::Output>;

    fn into_future(self) -> Self::IntoFuture {
        let this = self;

        Box::pin(async move {
            let commit_or_bytes = this.commit_or_bytes;
            let committer = this.committer;
            let log_store = this.log_store;
            let data = this.data;
            let post_commit = this.post_commit;
            let max_retries = this.max_retries;
            let read_files = this.read_files;

            // The version of the most recent commit attempt. Every non-success exit aborts that
            // attempt so that temporary commit files and staged commit entries do not leak.
            let mut attempted_version: Version = 0;

            let result: DeltaResult<PostCommit> = async {
                let mut attempt_number: usize = 1;

                // Handle the case where table doesn't exist yet (initial table creation)
                let read_snapshot: EagerSnapshot = if let Some(table_data) = this.table_data {
                    table_data.eager_snapshot().clone()
                } else {
                    debug!("committing initial table version 0");
                    match committer.commit(0, commit_or_bytes.clone()).await {
                        Ok(CommitResponse::Committed) => {
                            return Ok(PostCommit {
                                version: 0,
                                data,
                                create_checkpoint: false,
                                cleanup_expired_logs: None,
                                log_store,
                                table_data: None,
                                metrics: CommitMetrics { num_retries: 0 },
                            });
                        }
                        Ok(CommitResponse::Conflict { .. })
                        | Err(TransactionError::VersionAlreadyExists(_)) => {
                            // Table was created by another writer since the `table_data.is_none()`
                            // check. Load the current table state and continue with the retry loop.
                            debug!("version 0 already exists, loading table state for retry");
                            attempt_number = 2;
                            let latest_version: Version = log_store.get_latest_version(0).await?;
                            EagerSnapshot::try_new(log_store.as_ref(), Some(latest_version)).await?
                        }
                        Err(e) => return Err(e.into()),
                    }
                };

                let mut read_snapshot = read_snapshot;

                let commit_span = info_span!(
                    "commit_with_retries",
                    base_version = read_snapshot.version(),
                    max_retries = max_retries,
                    attempt = field::Empty,
                    target_version = field::Empty,
                    conflicts_checked = 0
                );

                async {
                    let total_retries = max_retries + 1;
                    while attempt_number <= total_retries {
                        Span::current().record("attempt", attempt_number);
                        let latest_version = log_store
                            .get_latest_version(read_snapshot.version())
                            .await?;

                        if latest_version > read_snapshot.version() {
                            // If max_retries are set to 0, do not try to use the conflict checker to resolve the conflict
                            // and throw immediately
                            if max_retries == 0 {
                                warn!(
                                    base_version = read_snapshot.version(),
                                    latest_version = latest_version,
                                    "table updated but max_retries is 0, failing immediately"
                                );
                                return Err(TransactionError::MaxCommitAttempts(
                                    max_retries as i32,
                                )
                                .into());
                            }
                            warn!(
                                base_version = read_snapshot.version(),
                                latest_version = latest_version,
                                versions_behind = latest_version - read_snapshot.version(),
                                "table updated during transaction, checking for conflicts"
                            );
                            let mut steps = latest_version - read_snapshot.version();
                            let mut conflicts_checked = 0;

                            // Need to check for conflicts with each version between the read_snapshot and
                            // the latest!
                            while steps != 0 {
                                conflicts_checked += 1;
                                let summary = WinningCommitSummary::try_new(
                                    log_store.as_ref(),
                                    latest_version - steps,
                                    (latest_version - steps) + 1,
                                )
                                .await?;
                                let conflict_read_set = read_snapshot
                                    .snapshot()
                                    .conflict_read_set(log_store.as_ref())
                                    .await?;
                                let transaction_info = TransactionInfo::try_new(
                                    conflict_read_set,
                                    data.operation.read_predicate(),
                                    &data.actions,
                                    data.operation.read_whole_table(),
                                )?
                                .with_read_files(read_files.as_deref());
                                let conflict_checker = ConflictChecker::new(
                                    transaction_info,
                                    summary,
                                    Some(&data.operation),
                                );

                                match conflict_checker.check_conflicts() {
                                    Ok(_) => {}
                                    Err(err) => {
                                        error!(
                                            conflicts_checked = conflicts_checked,
                                            error = %err,
                                            "conflict detected, aborting transaction"
                                        );
                                        return Err(TransactionError::CommitConflict(err).into());
                                    }
                                }
                                steps -= 1;
                            }
                            Span::current().record("conflicts_checked", conflicts_checked);
                            debug!(
                                conflicts_checked = conflicts_checked,
                                "all conflicts resolved, updating snapshot"
                            );
                            // Update snapshot to latest version after successful conflict check
                            read_snapshot
                                .update(&log_store, Some(latest_version))
                                .await?;
                        }
                        let version: Version = latest_version + 1;
                        attempted_version = version;
                        Span::current().record("target_version", version);

                        // Calculate current retry count (attempt 1 = 0 retries, attempt 2 = 1 retry, etc.)
                        let current_retries = (attempt_number - 1) as u64;

                        // Update operationMetrics.numRetries in the serialized bytes
                        let updated_commit_or_bytes = match &commit_or_bytes {
                            CommitOrBytes::LogBytes(bytes) => {
                                let updated_bytes = if current_retries > 0 {
                                    CommitData::update_retry_count_in_bytes(bytes, current_retries)?
                                } else {
                                    bytes.clone()
                                };
                                CommitOrBytes::LogBytes(updated_bytes)
                            }
                            CommitOrBytes::TmpCommit(_path) => {
                                // For TmpCommit stores, keep original behavior for now
                                // (these stores write to tmp file first, then rename)
                                commit_or_bytes.clone()
                            }
                        };

                        match committer.commit(version, updated_commit_or_bytes).await {
                            Ok(CommitResponse::Committed) => {
                                info!(
                                    version = version,
                                    num_retries = attempt_number - 1,
                                    "transaction committed successfully"
                                );
                                return Ok(PostCommit {
                                    version,
                                    data,
                                    create_checkpoint: post_commit
                                        .map(|v| v.create_checkpoint)
                                        .unwrap_or_default(),
                                    cleanup_expired_logs: post_commit
                                        .map(|v| v.cleanup_expired_logs)
                                        .unwrap_or_default(),
                                    log_store,
                                    table_data: Some(Box::new(read_snapshot)),
                                    metrics: CommitMetrics {
                                        num_retries: (attempt_number - 1) as u64,
                                    },
                                });
                            }
                            Ok(CommitResponse::Conflict { .. })
                            | Err(TransactionError::VersionAlreadyExists(_)) => {
                                warn!(
                                    version = version,
                                    attempt = attempt_number,
                                    "version already exists, will retry"
                                );
                                // If the version already exists, loop through again and re-check
                                // conflicts
                                attempt_number += 1;
                            }
                            Err(err) => {
                                error!(
                                    version = version,
                                    error = %err,
                                    "commit failed, aborting"
                                );
                                return Err(err.into());
                            }
                        }
                    }

                    error!(
                        max_retries = max_retries,
                        "exceeded maximum commit attempts"
                    );
                    Err(TransactionError::MaxCommitAttempts(max_retries as i32).into())
                }
                .instrument(commit_span)
                .await
            }
            .await;

            match result {
                Ok(post_commit) => Ok(post_commit),
                Err(err) => {
                    if let Err(abort_err) =
                        committer.abort(attempted_version, commit_or_bytes).await
                    {
                        warn!(error = %abort_err, "failed to abort commit attempt");
                    }
                    Err(err)
                }
            }
        })
    }
}

/// Represents items for the post commit hook
pub struct PostCommit {
    /// The winning version number of the commit
    pub version: Version,
    /// The data that was committed to the log store
    pub data: CommitData,
    create_checkpoint: bool,
    cleanup_expired_logs: Option<bool>,
    log_store: LogStoreRef,
    table_data: Option<Box<dyn TableReference>>,
    metrics: CommitMetrics,
}
