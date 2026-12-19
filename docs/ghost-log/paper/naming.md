# Project and Paper Name Candidates

Last updated: September 30, 2026. This note records two candidate names for the ghost-log refinement project and possible titles for the paper. Both names remain provisional; we should repeat the collision and trademark search before submission.

## 1. GLIDER (Current Favorite)

### Expansion

> **G**host **L**ogs for **I**mplementation **D**iversity and **E**fficient **R**efinement

GLIDER captures the three ideas at the center of the project:

- **Ghost logs** record an abstract-execution witness alongside the concrete execution.
- **Implementation diversity** means that an implementation may organize its functions, state, control flow, and atomicity quite differently from the specification.
- **Efficient refinement** means that these differences can include performance techniques such as batching. The implementation need not mirror the specification, and the specification need not be rewritten around each optimization.

The image behind the name also fits the method. A glider has freedom to maneuver, but its motion remains governed by precise constraints. In the same way, an implementation can choose a flexible and highly optimized execution strategy while its observable behavior remains tied to an abstract specification.

GLIDER is easy to pronounce and remember. Our preliminary search found no prominent formal-verification or distributed-systems project with the same name, although this should be checked again before publication.

### Paper title

Preferred title:

> **GLIDER: Refining Flexible Distributed Systems Implementations with Ghost Logs**

A shorter alternative that puts optimization first:

> **GLIDER: Ghost-Log Refinement for Optimized Distributed Systems**

Possible one-line description:

> *Flexible implementations, verified against abstract specifications.*

## 2. REFLEX (Strong Meaning, Significant Name Collision)

### Construction

> **RE**finement of **FLEX**ible implementations

REFLEX states the main claim of the work almost verbatim: it proves that a flexible concrete implementation refines an independently written abstract specification. The ordinary meaning of “reflex” also suggests a correspondence or reflection between concrete and abstract executions, with the ghost log connecting the two.

### Paper title

> **REFLEX: Verifying Flexible Implementations with Ghost Logs**

### Collision risk

The name has a serious collision within the same research community. [Reflex DSL](https://reflex.goto.ucsd.edu/), published at PLDI 2014, is a formal-verification system for reactive applications. Other programming languages and verification projects have also used “Reflex.” Changing the capitalization to `ReFlex` or `REFLEX` would not meaningfully distinguish this project in searches, citations, or conversation.

REFLEX is therefore the sharper description of the central idea, but it is a poor choice for the final project name. It remains useful as an internal candidate or as wordplay when explaining the goal of the work.

## 3. Current Preference

1. **GLIDER** is the leading candidate. It covers the method and its practical value, reads naturally as a systems project name, and has relatively low collision risk in the relevant research areas.
2. **REFLEX** expresses the thesis more directly, but the existing verification project makes confusion too likely.
