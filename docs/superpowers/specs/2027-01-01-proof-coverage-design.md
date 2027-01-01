# Coverage for the run-all-proofs runs: design

## Intent and why

Developers running KeY's proof regression suites (the "run-all-proofs" / RAP tasks) want two
kinds of insight, both as reports only:

1. **Code coverage (JaCoCo).** Which KeY Java code is exercised when the proof suites run?
   Today JaCoCo is opt-in (`-DjacocoEnabled=true`) and wired only to `test` and `testFast`.
   The RAP tasks get no coverage, and even if the Gradle test JVM were instrumented, the proof
   processes started by `ForkedTestFileRunner` would be missed.

2. **Rule coverage.** Which taclets and built-in rules does the proof corpus apply, per proof and
   overall, and which *defined* taclets and built-in rules does no proof exercise? Nothing like
   this exists today.

Neither is a CI gate for now. Reports are for people to inspect.

## Goals

- An opt-in JaCoCo report for the RAP proof tasks: captures the Gradle test JVM(s) and every
  forked proof JVM, merges all exec data, and writes one HTML + XML report at the root.
- A rule-usage report for RAP runs:
  - per proof file: which rules were applied and how often;
  - corpus aggregate: per-rule application counts and number of proofs using it;
  - never-used list over the universe of all defined taclets and standard built-in rules.
- Delivered as **two separate commits**: (1) JaCoCo on the RAP tasks, (2) rule coverage tooling.
  Each commit is self-contained with its tests.

## Non-goals

- No CI gate, no threshold, no stored baseline of accepted gaps.
- No change to how unit-test JaCoCo coverage works when `-DjacocoEnabled=true`.
- No GUI integration (no new reports in Key UI, no change to the soundiness report).
- No coverage of proofs run outside the RAP machinery.

## Anti-goals

- Must not change proof results, proof search, default RAP runtime, or RAP pass/fail semantics.
- Must not have parallel JVMs write to one shared file (exec files and rule-usage fragments must
  be per process/proof and merged afterwards).
- Must not identify taclets by name alone (see identity scheme).

## Constraints found in the codebase

- `scripts/jacocokey.gradle` applies the JaCoCo plugin to subprojects and finalizes `test` and
  `testFast` with `jacocoTestReport`; root `build.gradle` applies it only when
  `-DjacocoEnabled=true`. Tools version there is 0.8.8.
- RAP tasks: `testRunAllFunProofs` and `testRAP` in `key.core`, plus `testRunAllProofs`
  (`testRunAllInfProofs` is infflow's, `testRunAllWdProofs` in wd; both have `testRAP`).
  `testRAP` runs generated JUnit tests (`ProveTest` subclasses) with `forkEvery = 1` and
  `maxParallelForks > 1`.
- Independently, `ForkedTestFileRunner` (in `key.core` testFixtures) starts a **child JVM** per
  proof group/file via `ProcessBuilder`, passing classpath, a few `-D` properties, stack size and
  debug options explicitly. `key.core` proof collections use `ForkMode.PERGROUP`/`PERFILE`, so
  most proof work happens in these child JVMs. `ForkMode.NOFORK` proofs (e.g. the MT smoke
  collection) run in the Gradle test JVM.
- A proof node exposes its applied rule via `Node.getAppliedRuleApp()`. `OneStepSimplifier` is
  a single `BuiltInRule` whose `OneStepSimplifierRuleApp.getProtocol()` is a list of the
  `RuleApp`s applied inside one OSS step; `Statistics.tmpOssCaptured` already shows this access.
- Rule objects (`Taclet` and `BuiltInRule`) have `name()`. Parsed taclets also have a recorded
  origin in `MetaSpace` (`services.getNamespaces().docs().findOrigin(taclet)`), formatted by
  `BuilderHelpers.getPosition` as `" <file>:<line>#<col>"`. Taclets generated programmatically
  (e.g. datatype axioms, `TacletGenerator`) have no origin.
- `InitConfig.getTaclets()` returns **all** taclets known to the environment, before choice
  filtering; `InitConfig.activatedTaclets()` is the filtered set. `InitConfig.builtInRules()`
  returns the profile's standard built-in rules.
- `ProveTest.runKey` loads a `.key` file, runs automode or a proof script, records statistics via
  `StatisticsFile` (one CSV per process, keyed by pid), and optionally saves and reloads the
  proof. The reload pass reconstructs the proof from the saved file and must not be counted as a
  second proof run.

## Approaches

### JaCoCo on the RAP runs

- **A (chosen): Gradle JaCoCo wiring + agent for forked proof JVMs + root merged report.**
  Extend `scripts/jacocokey.gradle` / the root property so that when JaCoCo is enabled, the RAP
  proof tasks are instrumented too. Gradle's JaCoCo plugin attaches the agent to its test JVMs
  (including parallel forks) and produces exec data per task. `ForkedTestFileRunner` is extended
  to add the JaCoCo agent to the child JVM command line, writing to its own exec file under the
  module build directory. A root task merges all exec files from the relevant modules and writes
  one HTML + XML report. Reuses Gradle's merge/report machinery; only the child-process launch
  needs new code.
- **B: standalone JaCoCo runner outside Gradle.** A custom task that spawns the proof runs with
  its own agent setup and uses the JaCoCo API/CLI to merge and report. Keeps the existing test
  coverage config untouched, but re-implements process handling, exec collection and merging
  that Gradle already provides.

### Taclet and built-in rule coverage

- **C (chosen): post-proof scan of the proof tree.** After each proof run in `ProveTest`, walk
  all nodes in the proof, collect each node's applied rule and the rule apps inside an OSS
  protocol, and write one fragment file per proof with counts plus the environment's universe.
  A Gradle finalizer merges fragments into aggregate, per-proof, and never-used reports. No
  prover changes; exact per-proof attribution; works with every fork mode.
- **D: record rule applications live in the prover.** Hook where rules are applied. Exact and
  reusable for other reports, but touches the prover hot path, must be safe under the multi-core
  prover, and still needs cross-process aggregation. Rejected for now.

## Design decisions

### JaCoCo (commit 1)

- Enabled by the existing opt-in property (`-DjacocoEnabled=true`). When enabled, RAP tasks
  (`testRunAllFunProofs`, `testRAP` in `key.core`; `testRAP` in `key.core.infflow` and
  `key.core.wd`; and the `testRunAll*Proofs` variants) are instrumented and finalized by the
  coverage report, like `test`/`testFast` are today. Default off.
- Each Gradle test JVM gets its exec data via the plugin. `ForkedTestFileRunner` adds
  `-javaagent:<jacocoagent>=destfile=<unique>.exec,append=false` to the child command and passes
  the exec directory or file path it was given by the parent; unique file names (pid or uuid)
  prevent concurrent child JVMs from clobbering each other. RAP exec data lives in its own
  directory, separate from unit-test exec files, and that directory is cleaned at the start of
  the report/run so a report never mixes in stale data from earlier invocations.
- A root aggregation task merges the exec files from `key.core`, `key.core.infflow`, and
  `key.core.wd` (whatever ran) and writes HTML + XML under `build/reports/jacoco/rap/` (the call
  settled at builder check: include the class dirs of every KeY module on the RAP tasks' runtime
  classpath, excluding third-party jars, so the report measures all KeY code exercised by
  proofs). Modules with no exec file are skipped.
- The existing per-subproject `jacocoTestReport` config is left as is for unit tests.

### Rule coverage (commit 2)

**Identity.** Every rule gets a stable key:

- Parsed taclet: `<taclet-name>:<filename>:<line>`, where `filename` and `line` come from the
  `MetaSpace` origin. This distinguishes same-named taclets with mutually exclusive choices, and
  same-named/same-line taclets defined in different files.
- Generated taclet (no origin): just `<taclet-name>`.
- Built-in rule: `builtin:<rule-name>`, a separate namespace so a taclet and a built-in rule with
  the same name cannot collide.

Column metadata may be kept for display, but not in the key.

**Universe.** All *defined* taclets from each proof environment's `InitConfig.getTaclets()` (not
choice-filtered) plus the profile's standard built-in rules. Same-named choice variants appear
as separate entries. Each fragment carries its environment's universe key set; the merger forms
the union across fragments, so choice-excluded taclets and never-loaded modules' rules are
still listed. The report shows the universe split into taclets and built-in rules, and states
which rules were never applied.

**Collection.** Rule coverage covers all RAP proof tasks: `testRunAllFunProofs`,
`testRunAllInfProofs`, `testRunAllWdProofs` (which exercise `TestFile.runKey`), and the generated
`testRAP` tests (which exercise `ProveTest.runKey`). Both paths get the same recording hook
(shared helper in `key.core` testFixtures). After the proving pass (automode or script) and
before proof disposal, count the applied rules over the proof tree: each node's
`getAppliedRuleApp()`, plus for OSS rule apps the entries of its protocol. The saved-proof reload
pass is not counted. Recording is opt-in via a Gradle property, forwarded as a system property
to the RAP test JVMs and (newly) forwarded by `ForkedTestFileRunner` to child JVMs. When
disabled, nothing is written and no tree walk happens. Only proof runs that actually attempted
proving (`PROVABLE`/`NOTPROVABLE` with a loaded proof, whether closed or open) contribute a
fragment; `LOADABLE`/`NOTLOADABLE` tests emit none and do not extend the universe.

**Fragments and merging.** One JSON fragment per proof, written to a per-task directory with a
unique name (safe under parallel JVMs). The directory is cleaned at the start of the proof task
so repeated/partial runs never merge stale fragments. A fragment contains: proof identifier
(collection/task name plus path relative to the examples directory, matching the existing
statistics convention, so the same file run by two tasks stays distinct), the per-rule counts,
and the universe key set (with names, and parsed origin metadata for display). "Proofs using a
rule" counts proof runs (fragments), not distinct file paths. A Gradle finalizer task (and/or
standalone main in `key.core` testFixtures) reads all fragments under the configured directory,
merges them, and writes the report artefacts: a machine-readable JSON, a human-readable HTML
(summary counts and percentages, unused taclets/built-ins, per-proof rule usage table), and a
JaCoCo-schema XML file.

**JaCoCo XML for rule coverage.** Next to the HTML/JSON, the merger writes a separate
`rule-coverage.xml` following the JaCoCo report XML schema (same shape as
`jacocoTestReport.xml`), so existing JaCoCo XML consumers can display it. Synthetic mapping:
one class per defining rule file (named from the file), one method per taclet keyed by its
identity at its definition line; built-in rules in a separate synthetic class with one method
per built-in; a method is `covered` when the rule was applied in the corpus, `missed`
otherwise. Counters (METHOD/LINE/INSTRUCTION, and the package/sourcefile/class roll-ups) are
synthetic one-unit counts per rule. It is a separate file, not merged into the Java coverage
XML; the exact synthetic class/package naming is left to the builder.

## Verification

- JaCoCo: unit-test the child-JVM command construction (agent argument present with unique
  destfile when enabled, absent when disabled). Verify end-to-end manually by running a RAP task
  with `-DjacocoEnabled=true` and checking the merged report contains classes reached only in
  forked proof JVMs; document the command.
- Rule coverage: unit tests for identity mapping (parsed origin with filename and line,
  generated fallback, built-in namespace), tree-scan counting including OSS protocol, fragment
  JSON round-trip, merger logic (aggregate/per-proof/unused and universe union) on synthetic
  fragments, JaCoCo XML well-formedness/schema checks, and a small proof that asserts a known
  taclet is reported used. Confirm a normal proof run without the opt-in writes nothing.

## What is left to the builder

- Exact Gradle property names and where the shared config lives.
- Exact JSON schema and HTML layout.
- Synthetic class/package/sourcefile naming and exact counters in the JaCoCo XML.
- Whether the root report task aggregates all three modules in one invocation or per module with
  a root roll-up.
- How the recording hook is shared between `TestFile.runKey` and `ProveTest.runKey` and where
  fragments/report directories live.
- Test packaging (JUnit 6, AssertJ allowed) and whether integration tests are tagged slow.
