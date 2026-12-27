# Agent Instructions

KeY — deductive Java program verifier for the Java Modeling Language.
Using Java 21 and a Gradle multi-module build.

## Core Commands
Use the Gradle wrapper.

| Task | Command |
|------|---------|
| Compile all classes | `./gradlew testClasses` |
| Run GUI | `./gradlew key.ui:run` |
| Partial tests | `./gradlew :key.<module>:test --tests "<pattern>"` |
| Format file(s) | `./gradlew spotlessApply` |
| Format check | `./gradlew spotlessCheck` |
| Nullness check | `./gradlew -DENABLE_NULLNESS=true compileTestJava` |


## Project Layout
- `key.*` — modules are central
- `keyext.*` — optional extensions, never add them as a compile dependency in a central module
- Legacy code lives in `de.uka.ilkd.key.*`; new code should use `org.key_project.*` where possible
- Modules should have distinct packages
- KeY writes settings in `$HOME/.key`

## Key Conventions
- Spotless enforces style and file header.
- Tests are written in JUnit 6 tests, AssertJ assertions allowed; avoid tags `owntest`, `interactive`, `performance` in normal suites
- Test harnesses should state what they are testing: add a comment (in the test class or the test resource file, e.g. proof test cases under `test/resources/testcase/...`) describing the property or scenario being verified. See review discussion on PR #4141.
- Tests asserting on an old state (e.g. `\old(label, x)`) must modify the variable between the label/mark and the assertion, so the assertion actually distinguishes the old value from the current one. See review discussion on PR #4141.
- Prover tests assume the single-threaded prover (`key.prover.parallel=false`); multi-threaded gates live in `testMt*` Gradle tasks
- Install SMT z3 or CVC5 to run all tests

## Docs & Conventions
- Developer docs & code conventions: https://keyproject.github.io/key-docs/devel/CodingConventions/
- Contribution/licensing process: `CONTRIBUTING.md` (GPLv2-or-later)
- PRs are gated: unit tests, `spotlessCheck`, Checker Framework nullness build
- Use the template: `.github/pull_request_template.md` when you file a PR. Avoid unnecessary line breaks in PR description. 
- Branch should be linear, i.e. free of merges.
- `script/format_branch_with_spotless.sh` allows you to reformat a series of commits
- Avoid single spotless commits. The whole branch instead. 
- Commit regularly, only push and open PR if the user requests. 
- NEVER ever push on main. 
- Document on public classes, and public methods. Documentation on private methods is optional. 
  Avoid long comments, produce self-explanatory code. 
- Use slf4j, and LOGGER constants. Do not write on sysout/syserr. 
