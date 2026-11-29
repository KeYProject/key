# Proof-statistics gate

The gate compares the proof statistics produced by the RunAllProofs suites with the
committed reference in `baseline.csv`. It catches changes that make proofs larger while
they still close.

## What is gated

Hard failure:

- `Nodes` per proof
- `Total rule apps` per proof
- the suite total of both
- a proof that was closed in the baseline and is now open
- a proof that disappears from the suite
- missing/empty statistics

Allowed growth per proof:

```
current <= baseline + max(20, ceil(baseline * 1%))
```

The suite total may grow by at most 0.5 %. Both values are configurable on the command
line (`--max-relative`, `--max-absolute`, `--max-total-relative`).

Reported but never failing: branches, wall-clock time and memory. New proofs are listed
as a warning; they become gated after the next baseline update.

The multi-core suites (`testMt2w`, `testMt4w`) are not gated: their proof size varies by
design with the worker count and scheduling.

## Running locally

Run the suite and the gate in one command; the gate is ordered after the proof task:

```bash
./gradlew :key.core:testRunAllFunProofs :key.core:testProofStatisticsFunctional
./gradlew :key.core.infflow:testRunAllInfProofs :key.core.infflow:testProofStatisticsInfFlow
./gradlew :key.core.wd:testRunAllWdProofs :key.core.wd:testProofStatisticsWd
```

Each gate is a normal JUnit test in its own module. Point it at another statistics root
(for example downloaded CI artifacts) with `-PproofStatisticsRoot=<dir>`. The test
searches that directory recursively and matches the suite's file name, so a directory
containing several artifact trees works.

## Updating the baseline

Run the suite with the same settings and solvers as CI, then update one suite at a time:

```bash
./gradlew :key.core:testRunAllFunProofs :key.core:updateProofStatisticsBaseline
```

With CI artifacts:

```bash
gh run download <run-id> -p 'test-results-testRunAll*' -D /tmp/psgate/artifacts
./gradlew :key.core:updateProofStatisticsBaseline \
  -PproofStatisticsRoot=/tmp/psgate/artifacts
./gradlew :key.core.infflow:updateProofStatisticsBaseline \
  -PproofStatisticsRoot=/tmp/psgate/artifacts
./gradlew :key.core.wd:updateProofStatisticsBaseline \
  -PproofStatisticsRoot=/tmp/psgate/artifacts
```

Use separate invocations: the three modules must not write `baseline.csv` concurrently.

Review the `baseline.csv` diff and commit it. Updating one suite preserves the others.

To remove an intentionally deleted or renamed proof, delete/rename it in the proof
collection, run the suite, and update the baseline; the entry is removed automatically.

## Baseline format

```text
Suite|Name|Nodes|Total rule apps|Branches|Closed
functional|examples/heap/list/ArrayList_add.key|1234|2345|12|1
```

The file is a pipe-separated table, sorted by suite and name, UTF-8 with `\n` line
endings. Proof names are normalized by stripping everything before the last `examples/`
(or `src/test/resources/`, or the file name as a fallback), so the same proof gets the
same key on every checkout and operating system.

If a suite intentionally runs the same key file in several groups (the functional
collection does this for `jml-assert/assert.key`), the rows are summed; an accidental
duplicate therefore shows up as growth instead of being ignored.

## CI

The `proof-statistics-gate` job runs after `integration-tests`, downloads the
`test-results-testRunAll*` artifacts, and runs the three module gate tests against them.
The Markdown report is appended to the job summary. The job is blocking; require it in
the branch protection rules.

The baseline is tied to the solver versions pinned in the workflow
(`keyproject/setup-smt`). Re-baseline intentionally when bumping z3 or cvc5.

## Baseline drift

The separate `Proof statistics drift` workflow (`proof-statistics-drift.yml`) keeps the
committed baseline in sync with `main`. It is triggered by a successful `Tests` run on
`main`, downloads that run's statistics, and runs the gate with
`-PproofStatisticsFailOnAdded=true` (so new proofs also count as drift). It also checks
the conclusions of the three proof jobs explicitly, because the `Tests` workflow treats
those legs as non-gating; a green workflow conclusion alone would not prove that the
statistics are complete. If the baseline still matches, nothing happens.

If it is stale, the workflow runs the three `updateProofStatisticsBaseline` tasks and
opens or updates a PR against `main` from `automated/proof-statistics-baseline`. That PR
goes through the normal `proof-statistics-gate`, so the refreshed baseline is validated
on the same code before merge. Review the diff: a merge accepts the new reference;
closing the PR means the drift is a regression that must be fixed in `main`.

The drift workflow skips runs that are no longer the current `main` tip (for example an
old workflow re-run), so it cannot roll the baseline back to an older commit.

## Files

- `scripts/proofstatistics/baseline.csv` — committed reference values
- `key.core/src/testFixtures/java/de/uka/ilkd/key/proof/runallproofs/statistics/` — shared
  parser, baseline model, evaluator and JUnit helper
- `key.core/src/test/java/...`, `key.core.infflow/src/test/java/...`,
  `key.core.wd/src/test/java/...` — the per-module gate tests
- `key.core/build.gradle`, `key.core.infflow/build.gradle`,
  `key.core.wd/build.gradle` — the `testProofStatistics*` and
  `updateProofStatisticsBaseline` tasks
- `.github/workflows/tests.yml` — the PR gate
- `.github/workflows/proof-statistics-drift.yml` — the main drift job
