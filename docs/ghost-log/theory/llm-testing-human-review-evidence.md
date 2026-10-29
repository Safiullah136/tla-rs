# Human Bottlenecks in LLM-Assisted Testing and Vulnerability Discovery

Recorded and checked against the original sources on 2026-10-23. This document collects primary evidence for the paper's motivation and human auditability argument. The [contract framework](contract-framework.md) defines the proof interfaces, and the [verification guide](../verification-guide.md) explains how to organize the human review. All figures refer to the dates and versions stated by their sources, not subsequent developments.

## 1. Supported claims

LLMs expand the scale of bug discovery, but candidate validation, impact assessment, remediation, and disclosure still require human effort. Practitioners have explicitly reported human capacity as a bottleneck. This pressure can arise from both poor-quality reports and growth in high-quality, genuine findings.

| Evidence | Direct observation | Supported claim |
|---|---|---|
| [E1: Anthropic CVD][cvd] | Anthropic explicitly identifies human triage and review as the rate limiter; some confirmed issues have not reached maintainers because of capacity limits | Human handling is already a practical bottleneck |
| [E2–E5: curl][curl-pressure] | Higher-quality reports increase, displace maintenance work, and lead to a month-long pause in vulnerability intake | Better report quality can still create capacity pressure and prompt intake restrictions |
| [E6: Google OSS-Fuzz / CodeMender][google-patches] | Google acknowledges that AI submissions overwhelm maintainers and that review costs can outweigh the benefits of some patches | Report and patch generation must be matched by validation and review capacity |
| [E7: Google PageBreak][pagebreak] | Only dynamically validated vulnerabilities reach product teams, yet report volume remains unprecedented | Reducing false positives does not eliminate downstream work on genuine issues |
| [E8: Anthropic / Firefox][firefox] | The model finds 50 more distinct crashing inputs while humans validate and submit the first finding | Automated discovery and human handling can proceed at different speeds |
| [E9: Meta JiTTests][jit] | Automated filtering reduces human review load by about 70%; the paper does not report overwhelmed developers | Human evaluation is a cost to control, but this evidence does not establish a backlog |
| [E10: Microsoft FORGE][forge] | Microsoft identifies review capacity as a scaling constraint; deduplication reduces duplicate findings by about 45% in an internal project | More automated scanning does not automatically yield more validated or remediated findings |
| [E11: Bugcrowd][bugcrowd] | Queues grow by more than 334% in three weeks, prompting account and submission controls | Unvalidated reports have created measurable triage pressure |
| [E12: HackerOne][hackerone] | Submissions grow 76% year over year, while remediation throughput grows 19% and backlogs reach a record high | Discovery and downstream remediation capacity are growing at different rates |
| [E13: Linux][linux-mail] | Duplicate AI reports make the private security list nearly unmanageable | Routing, deduplication, and coordination can themselves become human bottlenecks |
| [E14: GNOME][gnome] | AI report volume leads to the closure of a bounty program; remaining acceptance decisions take months | A substantial backlog persists after intake stops |
| [E15: WordPress][wordpress] | An official backlog initiative plans to add team members and volunteers | Report growth prompts plans to increase staffing |
| [E16–E18: GitHub][github-feedback] | GitHub reports that a single review can take hours, separately documents publication delays, and deploys intake limits | Evidence covers review costs, throughput limits, and product responses; AI attribution differs across sources |
| [E19: Rust Foundation][rust-minutes] | The board discusses funding a dedicated role to ease the burden of AI reports | Staffing needs are formally recorded at the governance level |
| [E20: OpenSSF / CNCF guide][openssf-guide] | The guide estimates 1–8 hours per report, while tools can produce tens or hundreds at once | Practitioner guidance describes a speed mismatch; this is not a timing experiment |

The strongest evidence concerns AI-assisted vulnerability discovery and security testing. It does not establish that every LLM unit-test generation system faces the same bottleneck. The entries below distinguish original excerpts, context, and supported conclusions.

## 2. Direct evidence

### E1. Anthropic explicitly identifies human review as the rate limiter

**Source:** Anthropic, [Anthropic's coordinated vulnerability disclosure dashboard][cvd], using the update timestamp **2026-10-02 19:47 UTC**. See the opening overview and the **Triage** paragraph in the workflow description beneath the chart.

**Original excerpts:**

> “the process of independent human triage and review is the rate limiting step.”

> “not yet reported to maintainers, due to capacity limitations.”

**Context:** After models discover candidates, partner security firms reproduce them, assess validity and severity, and prepare reports. The page also states that some issues have been confirmed as genuine by researchers or partners but have not yet been reported to maintainers because of capacity constraints.

**Supported claim:** Human capacity limits delivery in this vulnerability discovery and disclosure workflow, both during candidate review and when reporting confirmed issues.

**Scope:** This is the company's direct account of its own workflow. The difference between candidate and reviewed counts cannot all be classified as backlog, and unfixed issues must not be equated with unconfirmed issues.

### E2. curl's report pressure extends beyond poor-quality AI output

**Source:** Daniel Stenberg, curl founder and lead maintainer, [High-Quality Chaos][curl-chaos], **2026-04-22**. See **Higher volume, higher quality**, **Everything is AI now**, and **Where does it end?**

**Original excerpts:**

> “The slop situation is not a problem anymore.”

> “This avalanche is going to make maintainer overload even worse.”

**Context:** Stenberg reports markedly better report quality since March, with submissions arriving at roughly twice the 2025 rate. About 15%–16% are confirmed as security vulnerabilities, with ordinary bugs accounting for additional findings. He judges that almost all reports use AI to some degree and expects the maintenance burden to increase.

**Supported claim:** Growth in high-quality findings can itself create processing pressure.

**Scope:** AI use is inferred by the maintainer from report characteristics, not established through a tool audit of every submission. The statement about future overload is a prediction; E3–E5 document actual pressure and responses. The security vulnerability confirmation rate is not the confirmation rate for all bugs.

### E3. Handling reports consumes the curl maintainer's working time

**Source:** Daniel Stenberg, [The pressure][curl-pressure], **2026-05-26**. See **Never-before experienced** and **A health concern**.

**Original excerpt:**

> “I spend almost all my days right now working through the list of reported security issues that we have on Hackerone.”

**Context:** Report volume reaches four to five times the 2024 level, averaging more than one per day. Handling includes validation, impact assessment, patching, identifying the version that introduced the issue, writing advisories, and coordination. Stenberg describes longer working hours and the displacement of other project work.

**Supported claim:** Human work spans validation, remediation, and disclosure, and has already affected the maintainer's allocation of time.

**Scope:** This is a firsthand account without task-level time measurements or vulnerability queue lengths. The entire workload cannot be attributed to identifying false positives.

### E4. curl pauses vulnerability intake and handling

**Source:** Daniel Stenberg, [curl summer of bliss][curl-pause], **2026-06-15**. See the opening announcement, **Side-effects**, and **Vulnerability rate**.

**Original excerpt:**

> “The curl project will not accept or otherwise handle any vulnerability reports during the month of July 2026.”

**Context:** The announcement schedules a pause in public vulnerability intake from **2026-07-01 00:00 CEST to 2026-08-03 09:00 CEST**, citing about four months of intense pressure and the team's need for rest. The planned 8.22.0 release is delayed by two weeks to accommodate a possible backlog after intake reopens.

**Supported claim:** The maintenance team has used a pause in new reports to control its workload.

**Scope:** Ordinary GitHub issues, pull requests, and paid support continue. This is not a halt to all project maintenance. The announcement's discussion of a possible August backlog is prospective.

### E5. curl's retrospective confirms that report handling displaced other maintenance

**Source:** Daniel Stenberg, [What the bliss taught us][curl-retro], **2026-08-03**. See **Bliss**; expectations about reopening appear in **Flood gates**.

**Original excerpt:**

> “We could now spend time reviewing some of the queued up pull-requests for features and changes we like.”

**Context:** Stenberg confirms that vulnerability report handling was paused throughout July. Within days, the team felt relief and resumed work on queued pull requests, previously deferred code, and documentation.

**Supported claim:** The intake restriction in E4 released maintenance capacity. Together with E2 and E3, this shows observable displacement of other work as higher-quality report volume grew.

**Scope:** Queued pull requests are not queued vulnerabilities. The article does not quantify the vulnerability backlog; a possible rush of reports after reopening remains a prediction.

### E6. Google acknowledges that AI submissions can overwhelm maintainers

**Source:** Alex Kilian and Dustin Ingram, Google, [From Finding to Fixing: Reducing maintainer burden with automated patches][google-patches], **2026-07-29**. See **Ensuring quality**; the reporting and repair workflow is described in **How it works: combining OSS-Fuzz with the power of CodeMender**.

**Original excerpt:**

> “We know that open source maintainers are overwhelmed with AI submissions.”

**Context:** Google notes that some AI patches have a negative net benefit once triage and review costs are included. Its OSS-Fuzz / CodeMender workflow therefore checks that patches compile, fix the crash, and pass functional tests. During the beta, Google engineers review patches before submission.

**Supported claim:** The company explicitly acknowledges that human handling costs can outweigh the benefits of automated generation and adjusts its delivery workflow accordingly.

**Scope:** These submissions include patches. The passage describes maintainers' circumstances broadly and does not provide backlog data for Google's own reporting queue.

### E7. Google PageBreak's validated vulnerabilities still generate substantial downstream work

**Source:** Michał Bentkowski, Google Product Security, [Agentic Hacks, Real Proofs: Inside Google's PageBreak Project][pagebreak], **2026-09-24**. See the final two paragraphs of **The present and the future**. Validation mechanisms appear in **How Agent Validators Work** and **Internal Feedback Loop: Non-Deterministic Findings**.

**Original excerpt:**

> “product teams continue to face an unprecedented volume of reports.”

**Context:** PageBreak uses validators to execute actual payloads in running environments. It reports more than 500 XSS vulnerabilities with a near-zero false-positive rate; unvalidated candidates are not forwarded to product teams. Despite this, teams still face the stated report volume, prompting integration with automated repair tools such as CodeMender.

**Supported claim:** In an internal dynamic security validation workflow, substantial work on genuine issues remains after false positives have been reduced.

**Scope:** The article does not report backlog size, waiting time, or review hours, so it cannot alone establish that teams cannot keep up. Reducing product teams' work to validating fixes is a future goal.

## 3. Supporting evidence and a contrasting case

### E8. The Firefox experiment illustrates the speed difference between automated discovery and human validation

**Source:** Anthropic, [Partnering with Mozilla to improve Firefox's security][firefox], **2026-03-06**. See the paragraphs describing the first use-after-free in **From model evaluations to a security partnership**.

**Original excerpt:**

> “Claude had already discovered fifty more unique crashing inputs.”

**Context:** One researcher validated the first finding in an independent virtual machine, followed by two other researchers. While humans completed validation and submission, the model found 50 additional distinct crashing inputs. Mozilla subsequently suggested bulk submissions, with maintainers continuing triage.

**Supported claim:** Automated discovery can produce many new candidates while humans complete one report, prompting changes in how triage work is divided.

**Scope:** Fifty crashing inputs do not imply fifty distinct, confirmed vulnerabilities. This single episode does not establish a sustained backlog, and bulk submission does not eliminate human judgment.

### E9. Meta JiTTests establishes the importance of review costs, but not overload

**Source:** Matthew Becker et al., Meta, [Just-in-Time Catching Test Generation at Meta][jit], **2026-01-30, arXiv v1**. See the **Abstract**, **§1 Scaling Human-in-the-loop**, **§5.1**, and **§6**.

**Original excerpt:**

> “These assessors reduce human review load by 70%.”

**Context:** Following a human study of 600 code changes with candidate failures, the authors report that automated filtering reduces review load by about 70% and increases evaluation capacity. Of 41 candidates reported to engineers, eight were confirmed. The authors also report that developers receiving notifications typically dismiss false positives within a few minutes, with little effect on development speed.

**Supported claim:** Human evaluation is a deployment cost that needs to be controlled, and automated filtering can reduce it.

**Scope:** The 70% figure is not a reduction in review hours measured by a timing experiment. The background evaluation team and the developers receiving notifications should be distinguished; the paper does not show that the latter are overwhelmed by reports.

## 4. Additional independent evidence from companies, platforms, and maintenance teams

These entries were added on 2026-10-23. Platform-wide statistics, individual teams' experiences, and industry guidance are distinguished below. Multiple reports from one organization provide complementary information and are not counted as independent experiments.

### E10. Microsoft FORGE identifies human review capacity as a scaling constraint

**Source:** Taesoo Kim, Microsoft Vice President of Agentic Security, [3 lessons from frontier AI vulnerability research][forge], **2026-10-07**. See **Shift 1. From frontier capability to scale**.

**Original excerpt:**

> “More candidates do not create more throughput when the review queue grows faster than fixes ship.”

**Context:** Microsoft explains that adding scanning agents can increase candidate volume without increasing validation or remediation throughput. Duplicate reports and reports with weak evidence consume MSRC review capacity. In one internal project, AST-based deduplication reduces duplicate findings by about 45%, lowering downstream proof-of-concept generation and human triage work.

**Supported claim:** Review capacity is a scaling consideration in a major company's AI vulnerability research workflow.

**Scope:** The discussion of queue growth is conditional and does not provide an actual queue length. The 45% figure measures fewer duplicate findings, not fewer working hours. The automated validation runtimes reported elsewhere in the article also exclude human investigation.

### E11. Bugcrowd reports queue growth of more than 334% in three weeks

**Source:** Trey Ford, Bugcrowd, [Bugcrowd policy changes to address “AI slop” submissions][bugcrowd], **2026-03-10**. See the fourth opening paragraph and **Addressing “sloptimism” and its impact**.

**Original excerpt:**

> “Over the past three weeks alone, our queues have increased by more than 334%”

**Context:** The article states that this growth remains after excluding legitimate reports from traditional research workflows, and links many weak, unvalidated submissions to AI use. These reports interfere with the validation of legitimate submissions. The platform responds with stronger account review, suspensions, and submission restrictions.

**Supported claim:** Insufficiently validated automated reports have created measurable pressure on triage queues and prompted concrete restrictions.

**Scope:** This is a platform-reported increase over three weeks, without absolute queue sizes or human working hours. It does not mean that vulnerability counts increased by 334%, nor does it characterize rigorously validated LLM testing systems.

### E12. HackerOne reports discovery growth outpacing remediation and record backlogs

**Source:** Alex Rice, HackerOne cofounder, CTO, and CISO, [The Vulnerability Apocalypse Is a Remediation Crisis][hackerone], **2026-04-15**. See the opening statistics, **The Signal is Real**, and **The Remediation Crisis**.

**Original excerpt:**

> “backlogs have also reached an all-time high this month.”

**Context:** The platform receives **46,947 submissions in March 2026, up 76% year over year**. The share of valid, exploitable vulnerabilities remains around 25%. Remediation throughput grows only about **19%** over the same year-over-year period. The company connects this change to the expansion of AI-assisted research and describes investments in automated triage and validation.

**Supported claim:** Discovery and remediation capacity are growing at different rates. The backlog cannot be explained solely by a rising false-positive rate.

**Scope:** Not all submissions are AI-generated, and the article does not isolate AI's causal contribution. These figures describe the overall discovery-to-remediation bottleneck; the gap between 76% and 19% cannot be attributed directly to human review.

### E13. Duplicate AI reports make Linux's security list nearly unmanageable

**Source:** Linus Torvalds, [Linux 7.1-rc4 release announcement][linux-mail], sent to the Linux Kernel Mailing List on **2026-05-17 14:29:22 -0700**. This entry uses LWN's archive of the original email. See the paragraph discussing documentation updates.

**Original excerpt:**

> “continued flood of AI reports has basically made the security list almost entirely unmanageable”

**Context:** Torvalds describes different people using the same tools to discover the same issues, producing many duplicate reports. Maintainers spend time forwarding, routing, and explaining that issues are already fixed. The private list prevents reporters from seeing one another's findings, compounding duplicate work.

**Supported claim:** Human bottlenecks include deduplication and coordination. Reports about real issues can still impose repeated handling costs.

**Scope:** This is a qualitative statement by the project leader, without queue or time statistics. Duplicate reports are not all false positives, and the account does not imply that every security issue is suitable for public disclosure.

### E14. GNOME spends months clearing a backlog after closing its bounty program

**Source:** Michael Catanzaro, GNOME security maintainer, [The Era of Software Quality, or the Era of Ostriches?][gnome], **2026-10-02**. See **Announcing the GNOME Bug Bounty Program and Announcing the End of the GNOME Bug Bounty Program**.

**Original excerpt:**

> “I requested that the bug bounty program end because I was overwhelmed with incoming AI-generated issue reports.”

**Context:** The last report was submitted on **February 23**. A long queue remained after closure: acceptance decisions for the final February reports were not completed until **September**, and the last bounty was paid on **October 2**. Even with professional preliminary triage by YesWeHack, the maintainer could not keep pace.

**Supported claim:** This is a concrete sequence of AI report overload, intake closure, and a persistent backlog after closure.

**Scope:** The bounty channel included many quality problems, so its entire backlog cannot be described as high-quality findings. Acceptance rates are not detection precision. The closure of this bounty program should be distinguished from the later suspension of GNOME security tracking work for other reasons.

### E15. WordPress plans to add people to clear its report backlog

**Source:** Rudy Faile, WordPress security team, [The Core Security Initiative][wordpress], **2026-08-28**. See the introduction and **Breaking the backlog**.

**Original excerpt:**

> “Bringing on more team members and volunteers to work through the queue of open reports and known issues”

**Context:** The official announcement identifies improved AI model capabilities as an important contributor to the sharp rise in reports over the preceding year. It launches an initiative covering release improvements, backlog reduction, and AI scanning.

**Supported claim:** The team explicitly acknowledges a queue and plans to add members and volunteers to address it.

**Scope:** No queue length or handling time is reported. The queue includes both open reports and known issues. The announcement does not establish that recruitment or backlog reduction targets have been met.

### E16. GitHub explicitly describes the human cost of validating a single report

**Source:** GitHub Community Admin, official announcement [Investing in the security advisory experience on GitHub][github-feedback], **2026-03-16**. See the second paragraph of **We hear you: the signal-to-noise problem is real**.

**Original excerpt:**

> “Validating even a single poor-quality report can take hours”

**Context:** Drawing on maintainer feedback, GitHub describes a substantial increase in private vulnerability reports. Some AI reports have not been checked by a person; others misclassify program behavior as a vulnerability. Ruling out a report can require substantial investigation, and the accumulated volume consumes maintainer time.

**Supported claim:** The company explicitly acknowledges that report volume and human validation costs jointly create maintenance pressure.

**Scope:** The reference to hours is experiential, without a timing sample or average. Measures still being explored in the March announcement cannot be treated as deployed; E18 documents actual rate limits.

### E17. GitHub documents processing delays without quantifying AI's contribution

**Source:** Madison Ficorilli, GitHub, [Inside the Advisory Database and what happens when vulnerability volume breaks records][github-volume], **2026-06-29, updated 2026-07-01**. See **Record output and unprecedented input**, **The impact**, and **What’s still working**.

**Original excerpt:**

> “Processing times extended first to about a week, then to multiple weeks for a meaningful share.”

**Context:** Private vulnerability reports rise from about **550 per week in January** to more than **3,000 per week for most of May**. In May, the team publishes **1,560 reviewed advisories**, more than five times its typical monthly output, but still cannot keep up. From mid-April onward, it does not consistently meet its internal publication targets.

**Supported claim:** Validation, information curation, and publication face an actual capacity shortfall and longer waiting times.

**Scope:** The article does not causally attribute the increase to AI, so it provides supporting evidence about processing capacity. Advisory review is not the same as reproducing an original bug. These figures cannot all be counted as LLM reports or as one maintainer's workload.

### E18. GitHub deploys daily limits on new reports

**Source:** GitHub Changelog, [Rate limits for private vulnerability reports][github-limits], **2026-10-01**. See the opening paragraph and feature list.

**Original excerpt:**

> “more low-quality and automated vulnerability reports, which can bury the reports that matter.”

**Context:** The feature limits new reports per account per day, both within a repository and across the platform. Repository administrators can also set an overall cap and exempt trusted reporters. Comments on existing reports are unaffected.

**Supported claim:** Report volume and quality concerns have prompted deployed intake restrictions.

**Scope:** This announcement refers to automated reports and does not independently establish that they all originate from LLMs; E16 supplies the AI connection. It provides no measurements of review cost reductions after rate limits were introduced.

### E19. The Rust Foundation formally records a staffing proposal to ease AI report burdens

**Source:** Rust Foundation, [Minutes of Regular Meeting of the Board of Directors][rust-minutes], meeting held **2026-05-12**. See **PDF page 2, item 4, A-O Funded AI Security Work**.

**Original excerpt:**

> “increased security reports as a result of AI tooling were placing a significant burden on maintainers”

**Context:** The board discusses, and broadly supports, a proposal for an Alpha-Omega-funded short-term AI Security Engineer in Residence. Easing the stated burden is among its reasons.

**Supported claim:** Staffing needs arising from increased AI reports have reached the project's formal governance agenda.

**Scope:** The minutes record a proposal and support, not a completed hire. They neither quantify a backlog nor establish that all affected work concerns the Rust compiler.

### E20. OpenSSF / CNCF guidance gives an experience-based range for human handling time

**Source:** Chris Aniszczyk (CNCF), David A. Wheeler, and Christopher “CRob” Robinson (OpenSSF), [Securing Open Source in the Age of AI: A Practical Guide for Maintainers, Security Engineers, Researchers, and the Communities That Depend on Them][openssf-guide], **Version 1.0, May 2026**. See the second paragraph of **Researchers’ Guide: Coordinated AI-Assisted Disclosure**, **PDF page 14**.

**Original excerpt:**

> “Each vulnerability report can take a developer between 1-8 hours to review and evaluate.”

**Context:** The same paragraph notes that tools can produce tens or hundreds of reports at once with insufficient context. Their speed, verbosity, and lack of project context add to maintainers' workload.

**Supported claim:** Industry guidance explicitly discusses the mismatch between automated generation speed and human handling costs.

**Scope:** The passage provides no sample, timing method, or distribution. It can be cited as guidance stating that a report may take 1–8 hours, not as an experimentally measured average. It cannot be used to estimate total working hours for the projects above.

## 5. Use in the paper

Select evidence according to the claim; the paper need not cite every entry.

- **Human review as a scaling constraint:** E1 (Anthropic) and E10 (Microsoft), both from actual company workflows.
- **Measurable queue pressure:** E11 (Bugcrowd); E12 (HackerOne) separately documents the growth gap between discovery and remediation. They concern different stages of the workflow.
- **Concrete intake restrictions and backlog consequences:** E3–E5 (curl) and E14 (GNOME); E18 documents restrictions at the platform level.
- **Downstream costs of high-quality, validated findings:** E7 (PageBreak) and E12 (HackerOne).
- **Explicit staffing plans and proposals:** E15 (WordPress) and E19 (Rust Foundation).

E8 offers an intuitive example, while E9 cautions against assuming that every testing system is overloaded. E17's observed delays do not quantify AI's contribution, and E20's time range is experience-based; both serve as supporting evidence.

Suggested framing:

> LLMs are expanding the scale of software bug discovery, but findings still require validation, assessment, and handling. Industrial and open-source practitioners report that human capacity limits delivery and has prompted maintenance teams to restrict new reports. This pressure arises from both unreliable candidates and growth in high-quality findings.

Concise version:

> AI-assisted bug discovery can outpace human triage and review. Industrial and open-source reports identify human validation and downstream handling as practical bottlenecks, even as the quality of findings improves.

This synthesis draws on [Anthropic's direct account][cvd], [curl's maintenance pressure][curl-pressure], and its [intake restrictions][curl-pause]. [PageBreak][pagebreak] adds an internal company account of substantial report volume after dynamic validation.

For ghost log, the implication is that growing automated output calls for a clear account of what humans must ultimately review and how that work can be kept manageable. Our framework can organize stable review interfaces around the spec, implementation–log coupling, I/O bindings, trusted assumptions, and final guarantees. See the [proof framework](contract-framework.md) and the [verification guide's review process](../verification-guide.md#10-give-reviewers-a-single-starting-point).

This is our design motivation drawn from the evidence. The external reports do not compare the human costs of testing and ghost-log verification, nor do they establish that ghost log has eliminated review bottlenecks. Those claims still require evidence from our own audit surface and case studies.

## 6. Citation and statistical discipline

- Candidates, reproducible failures, confirmed bugs, confirmed security vulnerabilities, disclosed issues, and fixed issues are distinct stages and must not be used interchangeably.
- Unconfirmed findings are not automatically false positives, and unfixed issues are not automatically unconfirmed. Differences between stage counts do not automatically constitute a backlog caused by limited human capacity.
- Report quality, report count, human review volume, and review time should be cited separately. Do not infer measurements that the source does not provide.
- Distinguish official company statements, maintainer experience, and experimental results. Also distinguish AI code scanning, dynamic security testing, and ordinary unit-test generation.
- Web pages may change. This document preserves titles, authors or organizations, dates, source sections, and short excerpts. Recheck sources and statistical reference dates before submission.

[cvd]: https://red.anthropic.com/2026/cvd/
[curl-chaos]: https://daniel.haxx.se/blog/2026/04/22/high-quality-chaos/
[curl-pressure]: https://daniel.haxx.se/blog/2026/05/26/the-pressure/
[curl-pause]: https://daniel.haxx.se/blog/2026/06/15/curl-summer-of-bliss/
[curl-retro]: https://daniel.haxx.se/blog/2026/08/03/what-the-bliss-taught-us/
[google-patches]: https://blog.google/security/from-finding-to-fixing-reducing-maintainer-burden-with-automated-patches/
[pagebreak]: https://blog.google/security/agentic-hacks-real-proofs-inside-googles-pagebreak-project/
[firefox]: https://www.anthropic.com/news/mozilla-firefox-security
[jit]: https://arxiv.org/html/2601.22832v1
[forge]: https://www.microsoft.com/en-us/security/blog/2026/10/07/3-lessons-from-frontier-ai-vulnerability-research/
[bugcrowd]: https://www.bugcrowd.com/blog/bugcrowd-policy-changes-to-address-ai-slop-submissions/
[hackerone]: https://www.hackerone.com/blog/continuous-threat-exposure-management-remediation-crisis
[linux-mail]: https://lwn.net/Articles/1073192/
[gnome]: https://blogs.gnome.org/mcatanzaro/2026/10/02/the-era-of-software-quality-or-the-era-of-ostriches/
[wordpress]: https://make.wordpress.org/security/2026/08/28/the-core-security-initiative/
[github-feedback]: https://github.com/orgs/community/discussions/189802
[github-volume]: https://github.blog/security/supply-chain-security/inside-the-advisory-database-and-what-happens-when-vulnerability-volume-breaks-records/
[github-limits]: https://github.blog/changelog/2026-10-01-rate-limits-for-private-vulnerability-reports/
[rust-minutes]: https://rustfoundation.org/wp-content/uploads/2026/06/2026-05-12-minutes.pdf#page=2
[openssf-guide]: https://openssf.org/wp-content/uploads/2026/05/Securing-Open-Source-in-the-Age-of-AI.pdf#page=14
