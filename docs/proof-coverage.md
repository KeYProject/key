# Coverage Reports for Run-All-Proofs Tasks

Two opt-in reports are available for the run-all-proofs (RAP) regression suites. Neither is part
of CI and neither changes proof results or RAP pass/fail semantics.

## CI artifacts

In the GitHub `Tests` workflow, the integration-test legs for `testProveRules`,
`testRunAllFunProofs`, `testRunAllInfProofs`, and `testRunAllWdProofs` run with
`-DjacocoEnabled=true -DruleCoverage=true` and upload their per-task coverage data as artifacts.
A `coverage-report` job downloads those artifacts, runs `:jacocoRapReport` and
`:ruleCoverageReport`, and uploads the combined reports as the `combined-coverage-report`
artifact (`build/reports/jacoco/rap/` and `build/reports/rulecoverage/`).

## JaCoCo Code Coverage

Enable JaCoCo with `-DjacocoEnabled=true`. When enabled, the RAP proof tasks
(`testRAP`, `testRunAllFunProofs`, `testRunAllInfProofs`, `testRunAllWdProofs`, `testProveRules`)
instrument both their Gradle test JVM and the forked proof JVMs started by
`ForkedTestFileRunner`. Each task
cleans its own RAP exec data (the task exec file and the `build/jacoco/rap/forked/<task>/`
directory with per-child-JVM exec files) before running, so repeated or partial runs never mix
stale data.

Each RAP task finalizes into the root task `:jacocoRapReport`, which merges all RAP exec files
and writes:

* `build/reports/jacoco/rap/jacocoRap.xml`
* `build/reports/jacoco/rap/html/index.html`

Run it directly after a RAP run with the same flag, for example:

```sh
./gradlew -DjacocoEnabled=true :jacocoRapReport
```

The report is also produced automatically when a RAP task runs with `-DjacocoEnabled=true`.
With no exec data yet it writes an empty report without failing.

## Taclet and Built-in Rule Coverage

Enable rule coverage with `-DruleCoverage=true`. Every proved `.key` file (and every taclet proof
in `testProveRules`) records one JSON fragment containing applied taclet/built-in rule counts and
the rule universe of its proof environment. Each covered task (`testRAP`,
`testRunAllFunProofs`, `testRunAllInfProofs`, `testRunAllWdProofs`, `testProveRules`) cleans its
fragment directory (`<module>/build/rulecoverage/<task>/`) before running.

Rule coverage has a separate root task `:ruleCoverageReport` that is **not** wired as an
automatic finalizer; invoke it manually after one or more RAP runs with the same flag:

```sh
./gradlew -DruleCoverage=true :key.core.wd:testRunAllWdProofs :ruleCoverageReport
```

The task merges fragments from `key.core`, `key.core.infflow`, and `key.core.wd` and writes:

* `build/reports/rulecoverage/rule-coverage.json` — aggregates, per-proof counts, unused rules
* `build/reports/rulecoverage/rule-coverage.html` — summary with counts/percentages, unused
  lists, all-rules table, and per-proof sections
* `build/reports/rulecoverage/rule-coverage.xml` — JaCoCo-schema XML for existing consumers

Rules applied outside the recorded profile universe (for example SMT built-ins absent from
`InitConfig.builtInRules()`) are still counted and reported with a definition derived from
their rule key.

### Fork modes and child JVMs

`key.core`'s `automaticJavaDL()` proof collection calls `setForkMode(NOFORK)`, so its proofs run
inside the Gradle test JVM and produce no forked child-JVM exec files. To exercise forked proof
JVMs, use a collection configured with a forking mode, such as `key.core.wd`
(`WdProofCollection` uses `ForkMode.PERGROUP`) or `key.core.infflow`. Only those runs populate
per-child-JVM JaCoCo exec files under
`<module>/build/jacoco/rap/forked/<task>/*.exec`.
