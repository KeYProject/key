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
- a proof that disappears from the suite (including one run of a repeated proof)
- missing/empty statistics, or several statistics files matching one suite

Allowed growth per proof:

```
current <= baseline + max(20, ceil(baseline * 1%))
```

The suite total may grow by at most 0.5 %. Both values are constants in
`GateTolerance.DEFAULT`; there are no command-line overrides for them.

Reported but never failing: branches, wall-clock time and memory. New proofs are listed
as a warning; they become gated after the next baseline update.

The multi-core suites (`testMt2w`, `testMt4w`) are gated too. The parallel prover is
designed to be deterministic and to produce the same proof sizes as the sequential
prover, so their baselines are checked the same way as the functional, inf-flow and WD
suites.

## Running locally

Run the suite and the gate in one command; the gate is ordered after the proof task and
both tasks always execute:

```bash
./gradlew :key.core:testRunAllFunProofs :key.core:testProofStatisticsFunctional
./gradlew :key.core:testMt2w :key.core:testMt4w :key.core:testProofStatisticsMt
./gradlew :key.core.infflow:testRunAllInfProofs :key.core.infflow:testProofStatisticsInfFlow
./gradlew :key.core.wd:testRunAllWdProofs :key.core.wd:testProofStatisticsWd
```

Each gate is a normal JUnit test in its own module. Point it at another statistics root
(for example downloaded CI artifacts) with `-PproofStatisticsRoot=<dir>`. The test
searches that directory recursively for the suite's file name and requires exactly one
matching file, so a directory containing the artifact trees of one CI run works while
two unpacked runs are rejected instead of being added together.

`testRAP` writes per-fork statistics files named `runStatistics.<pid>.csv` (and the
equivalent `*_infflow`, `*_wd` names) that the gate does not aggregate. Therefore
`testRAP` deletes the suite's base statistics file before it runs; after `testRAP`, run
the matching `testRunAll*Proofs` task before running the gate.

## Updating the baseline

Run the suite with the same settings and solvers as CI, then update one suite at a time:

```bash
./gradlew :key.core:testRunAllFunProofs :key.core:updateProofStatisticsBaseline
./gradlew :key.core:testMt2w :key.core:updateProofStatisticsBaselineMt2w
./gradlew :key.core:testMt4w :key.core:updateProofStatisticsBaselineMt4w
./gradlew :key.core.infflow:testRunAllInfProofs :key.core.infflow:updateProofStatisticsBaseline
./gradlew :key.core.wd:testRunAllWdProofs :key.core.wd:updateProofStatisticsBaseline
```

With CI artifacts:

```bash
gh run download <run-id> -p 'test-results-testRunAll*' -p 'test-results-mt-proofs' -D /tmp/psgate/artifacts
./gradlew :key.core:updateProofStatisticsBaseline \
  -PproofStatisticsRoot=/tmp/psgate/artifacts
./gradlew :key.core:updateProofStatisticsBaselineMt2w \
  -PproofStatisticsRoot=/tmp/psgate/artifacts
./gradlew :key.core:updateProofStatisticsBaselineMt4w \
  -PproofStatisticsRoot=/tmp/psgate/artifacts
./gradlew :key.core.infflow:updateProofStatisticsBaseline \
  -PproofStatisticsRoot=/tmp/psgate/artifacts
./gradlew :key.core.wd:updateProofStatisticsBaseline \
  -PproofStatisticsRoot=/tmp/psgate/artifacts
```

Use separate invocations: the suites must not write `baseline.csv` concurrently.

The update refuses to run if several statistics files match the suite, if the run has
no statistics, if a baseline proof is missing from the new run, or if a proof is new or
newly open. For an intentional proof deletion/rename pass
`-PproofStatisticsAllowRemoved=true`; for an intentional open proof pass
`-PproofStatisticsAllowOpen=true`. Both options are explicit so an aborted or broken
run cannot silently weaken the baseline.

**When a PR intentionally changes the proof collection or proof sizes, the PR author
updates `baseline.csv` in the same PR** with the commands above (including the explicit
option when a proof is removed or intentionally open), and commits the result. Review
the `baseline.csv` diff together with the proof change. Updating one suite preserves the
other suites.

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
collection does this for `jml-assert/assert.key`, and the multi-core collections repeat
some rows), the runs are stored as separate entries with `#2`, `#3`, ... suffixes. They
are not summed, so losing one of the runs is reported as a missing proof.

## CI

The `proof-statistics-gate` job runs after `integration-tests`, downloads the
`test-results-testRunAll*` and `test-results-mt-proofs` artifacts, and runs the module
gate tests against them. The Markdown report is appended to the job summary. The job is
blocking; require it in the branch protection rules.

The baseline is tied to the solver versions pinned in the workflow
(`keyproject/setup-smt`). Re-baseline intentionally when bumping z3 or cvc5.

## Baseline drift

The separate `Proof statistics drift` workflow (`proof-statistics-drift.yml`) keeps the
committed baseline in sync with `main`. It is triggered by a successful `Tests` run on
`main`, downloads that run's statistics, and always runs the update tasks. This also
captures proofs that became smaller, which the gate deliberately accepts. It then opens
or updates a PR against `main` from `automated/proof-statistics-baseline` if
`baseline.csv` differs. That PR goes through the normal `proof-statistics-gate`, so the
refreshed baseline is validated on the same code before merge. Review the diff: a merge
accepts the new reference; closing the PR means the drift is a regression that must be
fixed in `main`.

The update tasks in the drift workflow intentionally do not pass `--allow-removed` or
`--allow-open`. If a main run loses a proof or stores a newly open proof, the job fails
instead of silently weakening the baseline.

The workflow checks the conclusions of the four proof jobs explicitly, because the
`Tests` workflow treats those legs as non-gating; a green workflow conclusion alone
would not prove that the statistics are complete. It skips runs that are no longer the
current `main` tip (for example an old workflow re-run), so it cannot roll the baseline
back to an older commit.

The baseline PR is created with the optional `PROOF_STATISTICS_BASELINE_TOKEN` secret
(a PAT with `contents: write` and `pull-requests: write`). If the secret is not
configured, the workflow falls back to `GITHUB_TOKEN`, in which case the PR's CI checks
wait for manual approval.

## Files

- `scripts/proofstatistics/baseline.csv` — committed reference values
- `key.core/src/testFixtures/java/de/uka/ilkd/key/proof/runallproofs/statistics/` — shared
  parser, baseline model, evaluator and JUnit helper
- `key.core/src/test/java/...`, `key.core.infflow/src/test/java/...`,
  `key.core.wd/src/test/java/...` — the per-module gate tests
- `key.core/build.gradle`, `key.core.infflow/build.gradle`,
  `key.core.wd/build.gradle` — the `testProofStatistics*` and
  `updateProofStatisticsBaseline*` tasks
- `.github/workflows/tests.yml` — the PR gate
- `.github/workflows/proof-statistics-drift.yml` — the main drift job
