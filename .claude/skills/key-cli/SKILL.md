---
name: key-cli
description: Use when running KeY verification without the GUI, proving or listing JML contracts with the key.cli module, executing KeY proof scripts, replaying saved proofs, parsing KEY_RESULT JSON or exit codes, or diagnosing KEY_ERROR output from key-cli.
---

# KeY Headless CLI (`key.cli`)

## Overview

`key.cli` is KeY's headless, script/agent-friendly command-line interface. Its entry point is
`org.key_project.key.cli.Main` with subcommands `prove`, `list`, `script`, and `replay`.
Output and exit codes are a stable, byte-exact contract; prefer it over driving `key.ui`
whenever KeY verification must run unattended.

Authoritative references:

- Module overview: `key.cli/README.md`
- User documentation (all flags, formats, examples): `docs/cli.md`
- Normative interface contract: `docs/superpowers/specs/2026-11-14-key-cli-interface-spec.md`

## Build and run

Only a JDK is required (no GUI, no Android tooling):

```bash
./gradlew :key.cli:shadowJar
# Produces a versioned shadow jar, e.g. key.cli/build/libs/key-cli-3.1.0-dev.jar
java -jar key.cli/build/libs/key-cli-<version>.jar --help
java -jar key.cli/build/libs/key-cli-<version>.jar <subcommand> --help
```

Do not assume a fixed `key-cli.jar` name — the jar name includes the Gradle project version.

## Subcommands

| Command | Purpose |
|---|---|
| `list <files>...` | Print one tab-separated `<IDX>\t<target>\t<NAME>` line per contract, sorted by canonical name. Never prints `KEY_RESULT`; exits `0`. |
| `prove <files>...` | Prove selected contracts (`--choose-contract`), one `KEY_RESULT` JSON line per contract on stdout. Options: `--timeout <MS>`, `--proof <PATH>`, `--proof-dir <DIR>`, `--save-partial`, `--print-open-goals [<MAX>]`, `--no-truncate-formulas`, `--settings-file <PATH>`, `--strategy-option <KEY>=<VALUE>`. |
| `script <load-file> <script-file>` | Run a line-oriented proof script against exactly one obligation. Script commands: `proceed`, `apply <rule> [at <pos>] [for <term>]`, `auto [limit]`, `assert-closed`, `print-open-goals`. Prints `SCRIPT OK/FAIL <line> ...`, then `SCRIPT FINAL closed\|open <n>`, then one `KEY_RESULT`. |
| `replay <proof> [--contract <NAME>]` | Re-check a saved proof against its sources. Prints `REPLAY closed 0` (exit 0), `REPLAY unclosed <n>` (exit 1), or `REPLAY incompatible <reason>` (exit 3). |

`--config-dir <DIR>` is a root option accepted anywhere on the command line; it redirects all
KeY user persistence (`~/.key`) to `<DIR>` and leaves the real home untouched.

## Exit codes and result protocol

| Exit | Meaning | Result status |
|---|---|---|
| `0` | all selected contracts closed | `closed` |
| `1` | at least one contract left open | `open` |
| `2` | proof search abandoned by timeout (not "open") | `timed_out` |
| `3` | input error (missing file, parse error, unknown option/contract, bad settings) | `error` |
| `4` | internal error (unexpected exception) | `error` |

The exit code is the **worst** status among selected contracts (`error` dominates; `open` <
`timed_out` < input error). A proving run ends with one
`KEY_RESULT {"version":1,"contract":"...","status":"...","openGoals":0,"elapsedMs":123,
"proofFile":null,"smtCalls":0,"smtProved":0,"errorMessage":null}` line per contract on stdout.
Parse the last `KEY_RESULT` line(s) and the exit code — not human prose. Diagnostics are
single-line `KEY_ERROR ...` (or `KEY_WARN ...`) messages on stderr.

`list` output is `index<TAB>target<TAB>canonical-name`; `prove` prints its final
`KEY_RESULT` lines after any open-goal output. Every open-goal section starts with
`CONTRACT <NAME>`, then `OPEN-GOAL-COUNT <N>`, then up to `MAX` `GOAL <id> <position-path>`
blocks (`--print-open-goals` defaults to `MAX=10`; `0` means unlimited).

## Contract selection

A canonical contract name has the form `CLASS[METHOD].KIND[.INT]`, for example
`C[C::one()].JML normal_behavior operation contract.0`. Selection sources:

1. `--choose-contract <SELECTOR>` (repeatable, `prove` and `script`): bare index,
   `NAME.#<IDX>`, or exact canonical `NAME`.
2. Load-file directives `\chooseContract "<NAME>";` or `\proofObligation "<NAME>";`.
3. With no selector, all contracts of the file are selected (except `script`, which requires
   exactly one).

Never use the `<IDX>` from `list` as a stable identifier in a script: it is a position in the
name-sorted listing and shifts when contracts are added/removed/renamed. Select by canonical
`NAME` (or `NAME.#<IDX>` to disambiguate overloads/same-named contracts).

## Settings and proofs

- Strategy precedence (high to low): `--strategy-option <KEY>=<VALUE>` > `--settings-file
  <PATH>` > load-file `\settings { ... }` > KeY defaults. Invalid keys/values fail with exit
  `3` (`KEY_ERROR settings: '<...>' not understood`). Settings apply only to the run.
- Proof files are written **only** when requested with `--proof <PATH>` or `--proof-dir <DIR>`
  and require exactly one load file. `--save-partial` also writes unclosed proofs.
- Every written proof starts with a `//` comment marker: `// KEY_PROOF_STATUS closed 0` or
  `// KEY_PROOF_STATUS open <n>`.
- `smtCalls` counts sequents closed by an SMT rule application (KeY's `smtSolverApps`), not
  total solver invocations; `smtProved` equals `smtCalls` in a finished proof.

## Typical workflow

1. Discover contracts: `key-cli list problem.key`.
2. Prove by canonical name with a bound: `key-cli prove problem.key --choose-contract '<NAME>'
   --timeout 60000 --print-open-goals 0 --proof out.proof`.
3. Use `script` with `--choose-contract '<NAME>'` to apply targeted rules, and `replay` to
   re-check a saved proof. Re-run with `--config-dir <tmp>` when host-independent output is
   required.
4. Branch on exit code and the final `KEY_RESULT`; surface `KEY_ERROR` lines from stderr.

## Common mistakes

| Mistake | Fix |
|---|---|
| Looking for `key-cli.jar` | Use `key-cli-<version>.jar` from `:key.cli:shadowJar`. |
| Selecting contracts by listing ordinal | Use the canonical `NAME`; ordinals are not stable identifiers. |
| Expecting a `.proof` file by default | Request `--proof`/`--proof-dir`; use `--save-partial` for open proofs. |
| Treating timeout as an open proof | Exit `2` / status `"timed_out"` means no decision. |
| Reading proof success from stdout text | Use exit code plus the last `KEY_RESULT` JSON line. |
| Running `--proof` on several load files | One load file per invocation when writing proofs. |
| Touching `~/.key` for reproducible runs | Pass `--config-dir <DIR>`. |
| Missing truncated formulas in open goals | Use `--print-open-goals 0` and `--no-truncate-formulas`. |
| Assuming `smtCalls` is all solver invocations | It counts SMT-closed sequents (`smtSolverApps`). |

## Replay dump utility

The module also ships `org.key_project.key.cli.replay.ProofReplayDump`:

```bash
java -cp key.cli/build/libs/key-cli-<version>.jar \
  org.key_project.key.cli.replay.ProofReplayDump \
  [--format script|json] [--steps all|interactive] [--output FILE] <proof>
```

It emits an executable KeY proof script or the legacy diagnostic JSON; `--steps interactive`
keeps only `userinteraction` nodes.
