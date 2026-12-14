# JMLTK_GAPS — JML that worked before the front-end takeover, and its status under JMLtk

This file is the **living status** record of JML constructs and test cases that
were possible with KeY's pre-takeover JML front-end (`PreParser` /
`TextualJML*` / `JmlParser.g4`) and are rejected, mis-parsed, or changed by the
JMLtk front-end shipped in PR #3997.

- Status below was first **measured at `53dcefd914`** (branch tip at the
  time, Nov 8 2026, jmltk `1.2.1-SNAPSHOT`) by running the named test
  classes (Appendix A). It supersedes the earlier historical triage in
  `HANDOFF.md §5.2` (which was recorded at an older baseline and is stale in
  both directions). The 2026-11-11 re-measurement below updates the status
  to the current tip.
- Re-measured at `53dcefd914`: the loop-invariant structural-lookup fix
  (`6a07c20e63`) resolved 3 previously-recorded reds — §9 (labeled
  break/continue) and 2 of the §5 `\sum` "proof doesn't close" cases
  (`arrayMax.key`, `polishFlagSort.key`, both loop proofs — mis-attributed to
  `\sum` fidelity). key.core red count is now **11** (was 14). See the
  per-section status for the re-measured state.
- 2026-11-08 CI-integration + RunAll-corpus triage (branch tip `4b62b1d6fa`;
  `testRunAll*` jobs are CI-only, so the per-proof triage was done with a
  **local** corpus run at the branch tip):
  - `testMt*` / `testRunAllWdProofs` — §18 (quicksort ghost locals, load
    failure, present at 1.1.0 **and** 1.2.1); Wd is now green.
  - `testRunAllFunProofs` (22 red groups) / `testRunAllInfProofs` (10–11 red
    groups) — **all PR-induced** (`origin/main`'s Tests workflow is fully
    green, incl. both RunAll jobs). New gaps recorded here: §17 upgraded to a
    **save→reload blocker** (RunAll `other`, `list_seq`), §19
    (`ensures_redundantly`, group `SmansEtAl`), §20 (`assignable_free`,
    group `javadl`), §21 (committed `perm.proof` replay drift, group
    `reload_examples`); the rest are §4 (comma `represents` → load failure:
    Fun `list`, `javaCard`, `funOfIF`, `simple_info_flow`, `simpleTests`; Inf
    `NewObjects`), §18 (Fun `quicksort`), §5 (`\sum` fidelity: Fun
    `comprehensions`), or proofs that simply no longer close under the new
    front-end (spec/sequent-shape drift — Fun `newBook`, `blockContracts`,
    `list_ghost`, `observer`, `example-algos`, `VACID0`, `VSTTE10`,
    `FM2024Tutorial`, `WeideEtAl`, `redux`; Inf `ToyVoting{,_fullmacro}`,
    `ConditionalConfidential`, `SumExample{,_nomacro,_fullmacro}`,
    `ToyBanking{,_fullmacro}`, `SimpleEvoting{,_fullmacro}`).
- Re-measured at `471381fc17` (current branch tip, 2026-11-11; local jmltk
  `1.2.1-SNAPSHOT` jar of 2026-11-07; full local `:key.core:test` run —
  4644 tests — plus fresh runs of the named gates): **§5, §10 and §15 are
  now RESOLVED** (see the sections). Expected key.core red count is **3**
  (was 11 at `53dcefd914`): §11 (block-contract combination,
  `ParallelProverDeterminismTest`) + the 2 known `JMLParserExceptionTest`
  cases. The load-time gaps (§17, §18, §19, §20) re-confirmed OPEN in the
  same run (generated RAP tests); the doesn't-close drift group is
  A/B-verified identical at `cfece36950`. Full per-failure breakdown:
  `TODO_CI.md`, "Local full-suite triage (2026-11-11)".
- Re-checked at the rebase tip (2026-11-15) against the **republished**
  `1.2.1-SNAPSHOT` (built from jmltk `49c108584`): the snapshot removed
  `ast.key.KeyMergePointStmt` (§1) and rejects `model` declarations in method
  bodies with targeted messages (the two `JMLParserExceptionTest` cases now
  pass after updating their expected message, so the expected key.core red
  count drops from 3 to 0; §11 (block-contract combination) is fixed by the
  same rebase — see §11). `MergeRuleTests`/`PredicateAbstractionLatticeTests`/
  `MtMergePointTest`, the whole `speclang.*` slice and `KeyJavaPipelineTest`
  are green again.
- Every entry has a fixture path so it can be re-verified.

## Status legend

| Mark | Meaning |
|---|---|
| ✔ **RESOLVED** | handled on the KeY side of the branch (fallback / guard / converter) |
| ✘ **OPEN** | a real remaining gap on the branch at HEAD |
| ⚠ **KeY-SIDE** | parses fine in JMLtk — the failure is in KeY's own name resolution / semantics layer, not JMLtk |
| ⚠ **ACCEPTED** | documented upstream gap accepted for this PR; not scheduled for a fix |
| ⚠ **REGRESSION** | red at HEAD and **not part of the recorded baseline** (uncovered while writing this file) |

---

## Summary table

| # | Construct | Example | Fixtures | Status at HEAD |
|---|---|---|---|---|
| 1 | comment-form `merge_point` — legacy `merge_proc`/`merge_params` **and** JMLtk 1.2.1 `\by`/`\lattice`/`\predicate` | `//@ merge_point \by "…" \lattice conjunctive \predicate (int x) : …;` | `testcase/merge/{A,Gcd}.java`, `testcase/merge/newsyntax/MergeNewSyntax.java` | ✔ RESOLVED (legacy → leftover fallback; 1.2.1 syntax → typed `JmlMergePointStmt`, `53dcefd914`, covered by `MergePointJmltkSyntaxTest`) |
| 2 | `\by {…}` assertion-proof scripts / `obtain` | `/*@ assert x > 2 \by {…} */` | `scripts/jml/*.java`, `exceptional/AssertProofScript.java` | ✔ RESOLVED (fallback) |
| 3 | `\seq(0)` inside a model-method body | `… : \seq_concat(b(n-1), \seq(0));` | `nparser/fix3452/fix/Issue3452Fixture.java` | ✔ RESOLVED — ⚠ was mis-attributed to JMLtk |
| 4 | comma-separated store-ref `represents` | `//@ represents footprint = this.*, o.*;` → `//@ represents footprint = \locset(this.*, o.*);` | 10 example files, 11 sites (`heap/{simple,list,javacard,information_flow,vacid0_05_RedBlackTrees}`, `InformationFlow/PasswordFile`) | ✔ RESOLVED by syntax adoption (2026-11-09); load failures cleared, residual drift recorded below |
| 5 | `\sum` comprehension fidelity | `ensures \result == (\sum int i; …)` | `comprehensions/{sum0,sum1}.key` | ✔ RESOLVED (2026-11-11: sum0/sum1 close again, `\bsum` term byte-identical to `origin/main`; restored by the jmltk `1.2.1-SNAPSHOT` line — see §5) |
| 6 | record-level `/*@ nullable */` + record pipeline output | `/*@ nullable */ record MyRecord(…)` | `pipelineTests/records/**` | ✔ RESOLVED — goldens regenerated for the JMLtk output; `KeyJavaPipelineTest` 142/0 |
| 7 | `spec_*_math` class/method pragmas | `/*@ spec_java_math @*/` | `testcase/specMath/{java,bigint}/Test.java`, `testPackage/TestClass.java` | ✔ RESOLVED (JML modifiers → `SpecMathMode`; `SpecMathModeTest` 2 + `ContractLoadingTests` 6 green) |
| 8 | `ensures \result = max;` (single `=`) | — | `exceptional/WrongEquals.java` | ✔ RESOLVED (guarded via `JmlSideEffectChecker`) |
| 9 | labeled `break`/`continue` proofs | — | `LoopScopeInvRuleTests` bench | ✔ RESOLVED (loop-invariant fix `6a07c20e63`) |
| 10 | `relax.proof` scripted-proof replay | — | `key.ui/examples/heap/verifyThis15_1_RelaxedPrefix/relax.proof` | ✔ RESOLVED (2026-11-10: loop invariant lost in `elim_double_block_3` rebuild; fixed via `#reattachLoopInvariant` — see §10) |
| 11 | block-contract combination | — | `Simple__addAbsoluteValues.key`, `ParallelProverDeterminismTest` | ✔ RESOLVED (2026-11-15, `acbe6aa3d2`: labeled blocks were extracted twice, with and without labels; see §11) |
| 12 | absent clause keywords | `when`, `duration`, `working_space`, `captures`, and the legacy clause-name `name "..."` | — | ⚠ **ACCEPTED** — `working_space`/`captures` are upstream-only gaps (`when`/`duration` were already unsupported by KeY); `name` replaced by the native `[behavior] <name>:` prefix (✔ RESOLVED) |
| 13 | pragma-statements | `//@ nowarn;`, `//@ debug;` | `exceptional/NowarnDebug.java`, `exceptional/NowarnDebugInMethod.java` | ⚠ **ACCEPTED** — class level loud (`ProofInputException`), method level dropped (fallback); behavior pinned, no upstream fix scheduled |
| 14 | datagroup / monitor clauses | `monitors_for`, `readable_if`, `writable_if`, `in_group`, `maps_into` | `exceptional/{Datagroup,MonitorsFor,ReadableIf,WritableIf,InGroup,MapsInto}.java` | ✔ RESOLVED (loud guard, no spurious fields) |
| 15 | `\strictly_nothing`, `\nothing`, `\everything` | — | `LocsetClauseTranslationTest` | ✔ RESOLVED (measured 2026-11-10: names re-lex to the special tokens; method-level `accessible` is parsed by JMLtk since the #185 full-lookahead dispatch fix) |
| 16 | assert label *after* `assert` | `//@ assert LAB: e;` | `JmlLabeledAssertTest` (jmltk) | ✔ RESOLVED (JMLtk stores it in `JmlExpressionStmt.getLabel()`; both `assert LAB: e;` and `LAB: assert e;` are covered — see §16) |
| 17 | origin-label file info for re-parsed JML | `Precondition @ [no file]` | any JMLtk-converted spec (assert/assume/set, contract clauses, fallback) | ✔ RESOLVED (2026-11-15, root cause: `JmlFacade.positionedString` propagates the JMLtk node's URI+line to every re-parse; origins now render as `ensures @ file Foo.java @ line N`. Legacy `[no file]` remains parseable for old proofs — see §17) |
| 18 | DL-typed ghost locals with initializer | `//@ ghost \seq x = \dl_array2seq(a);` | `key.ui/examples/heap/quicksort/{sort,split}{,-jmlscript}.key` | ✔ RESOLVED (2026-11-15, jmltk PR #99 / snapshot `1.2.1-20261115.031329-3`; `MtScriptStressTest` 2/2 — see §18) |
| 19 | `ensures_redundantly` clause kind | `@ ensures_redundantly e;` | `key.ui/examples/heap/SmansEtAl/src/Iterator.java:11` | ✔ RESOLVED (2026-11-15: translated exactly like `ensures`, matching the pre-takeover lexer where `_redundantly` was part of the token — see §19) |
| 20 | `assignable_free` clause body | `@ assignable_free \nothing;` / `@ assignable_free field;` | `key.ui/examples/standard_key/java_dl/jml-free/{AssignableFree,AssignableLoopFree}.java` | ✔ RESOLVED (2026-11-15, jmltk build 4 adds `ASSIGNABLE_FREE`; KeY maps it on method and loop contracts — see §20) |
| 21 | committed `.proof` replay drift | `heap/permutedSum/perm.proof` | the tracked proof (155 tracked `.proof` files total) | ✔ RESOLVED (2026-11-15: re-recorded under the JMLtk front-end, `bfa9004580`; replay 0 errors — see §21) |
| 22 | enhanced-for loop invariant lost across program copies | `for (int i : a)` with a `\index` invariant | `standard_key/java_dl/java5/{for_Array,for_Iterable,for_ReferenceArray}.key` | ✔ RESOLVED (`ddc3920e35`: recover the source spec and remap it to the current program variables through `for_to_while`; 331/164/301 nodes — see §22) |
| 23 | multiple heap qualifiers per clause | `assignable<heap><savedHeap> …`, `requires<savedHeap> …` | `heap/javacard/{updateBalance0,updateBalance1,setArray1,setArray2,arrayFillNonAtomic}.key` | ✔ RESOLVED (2026-11-15, republished `1.2.1-SNAPSHOT`; all five proofs close with main's node counts — see §23) |
| 24 | default/exceptional contract for the no-arg constructor | `LinkedList()` with an explicit `normal_behavior` contract | `key.ui/examples/heap/vstte10_05_Queue/src/LinkedList.java` | ⚠ **OPEN / NOT SCHEDULED** — `main` also generates `LinkedList[LinkedList::LinkedList()].JML operation contract.0` (`pre = true`, `post = exc == null ==> \inv(self)`, signals `Error`/`RuntimeException`); the JMLtk extractor only produces the explicit contract. Not selected by `LinkedList_LinkedList1/2`; tracked as a parity follow-up — see §24 |

| 25 | repeated `\declassifies` / `\erases` / `\new_objects` sections in an information flow clause | `determines X \by \itself \declassifies (…) \declassifies (…)` | `key.ui/examples/InformationFlow/ToyBanking/src/banking_example{2,}/UserAccount.java` (`tryLogin`) | ✔ RESOLVED (2026-12-06: the JMLtk AST keeps one list per section, so repeated sections are lost; inf-flow clauses are serialized from the JMLtk token stream instead — see §25) |

| 26 | single-binding **element quantifiers** (`(\binder T x : domain; …)` ranges, arrays, `Iterable`) | `(\forall int e : a; e > 0)`, `(\forall int i : 0..n; a[i] > 0)`, `(\sum int e : a; e)` | `testcase/jmltkfeatures/elementquantifier/ElementQuantifier.java`, `JmlElementQuantifiersTest`, `ElementQuantifierTranslationTest` | ✔ RESOLVED (2026-12-07: front-end desugars ranges/arrays into KeY's index form via jmltk's `JmlQuantifierDesugarer`; `Iterable` domains are rejected loudly — see §26) |
| 27 | JMLtk constructs **without a KeY translation** (model classes, class constraints) | `/*@ model class … @*/`, `constraint` | `testcase/jmltkfeatures/{lemma,modelclass,constraint,iterablequantifier}/`, `JmlUnsupportedFeatureTest` | ✔ REJECTED LOUDLY (2026-12-07: explicit diagnostic instead of silent drop/NPE — see §27; translating them remains follow-up work) |

| 28 | JML algebraic data types (`\datatype` + `\match`) | `\datatype Nat { zero(); succ(Nat pred); }`, `\match zero() { … }`, `succ(x).pred`, datatype functions/equations, `\datatype List<A>`, `\forall Nat n; …`, ghost fields typed with a datatype | `testcase/jmltkfeatures/datatype/DatatypeMatch.java`, `DatatypeBridge.java`, `ParametricList.java`, `JmlDatatypesTest`, `JmlMatchEliminationTest`, `JmlDatatypeTranslationTest` | ✔ SUPPORTED (2026-12-07: declarations + constructors/selectors + `\match` + datatype functions/equations, all lowered onto KeY's own `\datatypes`; parametric datatypes monomorphised from their single JML instantiation; datatype-typed program declarations and quantifier binders through the logic-type bridge — see §28) |

---

## 1. comment-form `merge_point`  — ✔ RESOLVED (fallback)

```java
//@ merge_point
//@ merge_proc "MergeByPredicateAbstraction"
//@ merge_params {conjunctive: (int x) -> {x >= 0, (x == \old(b) || x == -\old(b))}};
```
- Fixtures: `key.core/src/test/resources/testcase/merge/A.java:17`,
  `Gcd.java:38-71` (legacy form); `testcase/merge/newsyntax/MergeNewSyntax.java`
  (JMLtk 1.2.1 form).
- **Before:** KeY's `PreParser` produced `TextualJMLMergePointDecl` → merge contracts.
- **After (JMLtk 1.1.0):** the comment form does not exist in JMLtk's grammar at
  all — only the raw Java statement `merge_point(expr);` (`KeyMergePointStmt`).
  See `JML_MAPPING.md` §Part D.1.
- **JMLtk 1.2.1-SNAPSHOT of 2026-11-15 — `KeyMergePointStmt` removed:** the
  moving snapshot deleted `ast.key.KeyMergePointStmt` entirely and made
  `merge_point` a contextual keyword, so `merge_point(expr);` outside a JML
  comment now parses as an ordinary `MethodCallExpr`. KeY restores the
  statement semantics in `JP2KeYConverter.visit(ExpressionStmt)` (an unscoped
  one-argument call named `merge_point` becomes a `MergePointStatement`), which
  is what keeps the `deleteMergePoint` taclet in `javaRules.key` indexable.
  The JML comment form `//@ merge_point (expr);` is additionally accepted by
  KeY's own `JmlParser.g4` (`merge_point_statement` now takes an optional
  parenthesized expression). The typed comment form (below) is unchanged and
  still delivered as `JmlMergePointStmt`.
- **Status (1.1.0):** both forms work. The raw `KeyMergePointStmt` is translated
  back to KeY's `MergePointStatement` in `JP2KeYConverter`, and leftover
  unhandled `//@` comments are re-parsed with KeY's `JmlParser` and attached via
  `MarkerStatementHelper.KEY_JML_FALLBACK` (commit `251f945131`).
  Measured (Appendix A at `8fe1be5b6c`): `MergeRuleTests` (12) and
  `PredicateAbstractionLatticeTests` (3) green; `MtMergePointTest` (1) and
  `TestTacletEquality` (2137) were green at the original measurement.
- **JMLtk 1.2.1 (commit `53dcefd914`) — typed node, *different syntax*:**
  JMLtk now parses a comment-form merge point into a *typed*
  `JmlMergePointStmt` (`com.github.javaparser.ast.jml.stmt`, new in 1.2.1) —
  but the syntax is **not** the legacy KeY `merge_proc`/`merge_params` form.
  The 1.2.1 JML grammar (javacc `JmlMergePoint()`) accepts only:

  ```java
  //@ merge_point;
  //@ merge_point \by MergeByIfThenElse;                       // string literal or plain identifier
  //@ merge_point \by "MergeByPredicateAbstraction" \lattice conjunctive
  //         \predicate (int x) : x >= 0, x == \old(b) || x == -\old(b);
  ```

  i.e. `merge_point` followed by the options `\by <name>`, `\lattice <name>`
  and `\predicate (T v) : p1, p2, …`, each optional and in exactly that order;
  `\by`/`\lattice` values may be a string literal or a plain identifier
  (normalized to `StringLiteralExpr`). The node exposes `by`, `lattice`,
  `predicateVariable`, `predicates`. **The legacy multi-line
  `//@ merge_point` + `//@ merge_proc "…"` + `//@ merge_params {…};` form is
  *not* parsed by JMLtk** (JMLtk's own `FullExamplesTest` rewrites JMLtk's
  `firstTouch/11-StateMerging/Gcd.java` from it to the new form); it remains an
  unparsed leftover handled by the `KEY_JML_FALLBACK` re-parse. So at HEAD both
  comment forms work through different paths:
  - *new 1.2.1 syntax* → typed `JmlMergePointStmt` →
    `JP2KeYConverter.visit(JmlMergePointStmt)` (temp boolean location var) +
    `JMLSpecFactory#createJMLMergeContracts(JmlMergePointStmt)`, which
    re-serializes the node's `by`/`lattice`/`predicateVariable`/`predicates`
    to the **textual legacy form** `merge_point merge_proc "X" merge_params
    {L: (T v) -> {p1, p2}};` and re-parses it with KeY's `JmlParser`
    (`merge_point_statement`), reusing the shared translation.
  - *legacy syntax* → leftover `JmlDocStmt` → `KEY_JML_FALLBACK` re-parse →
    `createJMLMergeContracts(Merge_point_statementContext)`.
  A bare `merge_point;` (no options) is parsed typed in both versions.
- **Measured at HEAD:** `MergeRuleTests` (12) and
  `PredicateAbstractionLatticeTests` (3) green (legacy form, via fallback);
  `MergePointJmltkSyntaxTest` (3, new at `HEAD`) loads
  `testcase/merge/newsyntax/merge.newsyntax.{bare,byId,param}.key` and asserts
  the typed path end to end: bare → default `MergeByIfThenElse` contract,
  `\by MergeByFullAnonymization` → `MergeTotalWeakening` contract, full form →
  `PredicateAbstractionMergeContract` with lattice `conjunctive` and 2
  abstraction predicates. Note: contract extraction runs for *every* method of
  a loaded class, so an unknown procedure name in *any* method aborts every
  load of that class (`Unknown merge procedure: "…"`).

## 2. `\by {…}` assertion-proof scripts  — ✔ RESOLVED (fallback)

```java
/*@ assert x > 2 \by {
      assert x == 7 \by { assume x == 7; auto; }
      auto;
} */
```
- Fixtures: `key.core/src/test/resources/de/uka/ilkd/key/scripts/jml/*.java`
  (`NestedAssert.java`, `Obtain1.java`, …), `exceptional/AssertProofScript.java`.
- **Before:** KeY's `JmlParser.g4` `assertionProof` rule parsed `\by {…}`/`BY…`
  into proof scripts attached to the assert statement.
- **After (JMLtk):** no `\by`/`BY` in `JmlStatement` (`JML_MAPPING.md` §Part D.3);
  these leftovers would be dropped silently.
- **Status:** the fallback re-parse (see #1) translates assert/assume statements
  with proof scripts and obtain clauses from the `KEY_JML_FALLBACK` parse tree.
  Measured: `JmlScriptTest` (7) green.

## 3. `\seq(0)` in a model-method body  — ✔ RESOLVED (and mis-attributed before)

```java
@ public no_state static model \seq b(\bigint n) {
@   return n == 0 ? \seq_empty : \seq_concat(b(n-1), \seq(0));
```
- Fixture: `key.core/src/test/resources/de/uka/ilkd/key/nparser/fix3452/fix/Issue3452Fixture.java`.
- **CORRECTION:** the recorded failure text *"In an embedded DL expression,
  `\seq` is not a known DL function name."* was previously recorded as
  "jmltk rejects" (`HANDOFF.md §5.2` row (c)). It is **not a JMLtk parser
  problem**: JMLtk parses `\seq(0)` fine and delivers it as a
  `KeyEscapeExpression`. The message is emitted by **KeY's own**
  `JP2KeYConverter.handleSpecialFunctionInvocation`
  (`JP2KeYConverter.java:1896`) when
  `services.getNamespaces().functions().lookup(…)` fails — a KeY name
  resolution issue in the embedded-DL path.
- **Status:** resolved on the branch — `handleSpecialFunctionInvocation`
  special-cases `\seq(...)` and folds it into singleton-sequence concatenation
  mirroring `TermBuilder.seq` (`JP2KeYConverter.java:1854`, in the fallback
  commit `251f945131`). Measured: `Issue3452Test` 2/2 green.

## 4. comma-separated store-ref `represents`  — ✔ RESOLVED by syntax adoption (2026-11-09)

```java
//@ represents footprint = this.*, o.*;              // legacy KeY form (pre-takeover)
//@ represents footprint = \locset(this.*, o.*);     // JMLtk grammar
```
- Fixtures: `key.ui/examples/heap/simple/src/MySubclass.java:4`,
  `key.ui/examples/heap/list/src/ArrayList.java:6`.
- **Before:** KeY's grammar accepted comma-separated locset expressions in
  `represents`.
- **After (JMLtk):** no comma-separated store-ref `represents` form. JMLtk's JML
  grammar hits a hard problem (`Encountered unexpected token: ","`) on the first
  comma of the locset list, so the whole Java source fails to load. JMLtk's
  grammar instead models the store-set as `\locset(…)` — lexed as an identifier
  (the `LOCSET` token is not a JML keyword in JMLtk), i.e. a method call whose
  arguments are the store-refs; valid in `represents` **and** `set` statements.
- **Resolution (2026-11-09, user-directed adoption):** all affected example
  sources rewritten to the `\locset(…)` form — 11 sites in 10 files:
  `heap/simple/src/MySubclass.java`, `heap/list/src/{ArrayList,LinkedList,MySet}.java`,
  `heap/javacard/src/javacard/framework/{CardRuntimeException,OwnerPIN}.java`
  (OwnerPIN: 2 sites, incl. the multi-line `footprint` clause),
  `heap/information_flow/src/ArrayList.java`,
  `heap/vacid0_05_RedBlackTrees/src/vacid0/redblacktree/{Node,RedBlackTree}.java`
  (not in any CI corpus), `InformationFlow/PasswordFile/src/passwordfile/SecurePasswordFile.java`
  (nested `\locset(\locset(names, passwords), names[*], passwords[*])` — the
  mechanical wrap of the legacy list, term-identical to the old form).
  No test resources or READMEs used the legacy form.
- **Verification (scratch parse against the 1.2.1-SNAPSHOT in use):** JMLtk
  parses every rewritten form (incl. the exotic javacard arguments
  `_pin[0]`, `_pin.\transient`, `\transactionUpdated(_pin)`,
  `\reachLocs(first.next, first)`), `JmlToTextual.toRepresents` re-serializes it
  and KeY's own `JmlParser.g4` re-parses it (`represents_clause` →
  `primaryStoreRef` → `storeRefUnion`); the resulting term is **identical** to
  the legacy comma form (e.g. `MySubclass::footprint ==
  union(allFields(self), allFields(o))`), so no spec change. The old comma form
  is confirmed rejected by the same parser (`Encountered unexpected token: ","`).
- **Measured (2026-11-09 local corpus run at `20d361fa85`):** the 4
  `ScDeterminismTest` load failures cleared (`heap/list/ArrayList_add.key`,
  `heap/list/ArrayList_get_dep.key`, `heap/simple/dependency_contracts.key`,
  `heap/simple/selection_sort.key` now load — the first three close and are
  single-core reproducible). RunAll Fun **22 → 20 red groups**:
  - `funOfIF` (8/8) and `simple_info_flow` (2/2 notprovable) now **pass** —
    no drift in these groups.
  - `simpleTests`: 27/28 pass; only `selection_sort.key` doesn't close.
  - `list`: 25/29 pass; doesn't close: `ArrayList_concatenate`,
    `ArrayList_contains_dep`, `ArrayList_enlarge`, `LinkedList_get_normal`.
  - `javaCard`: 2/5 pass; doesn't close: `setArray1`, `setArray2`,
    `arrayFillNonAtomic` (all load; `updateBalance0/1` close).
  The §4 parse failure is gone from the corpus; the new doesn't-close proofs
  above are the front-end's spec/sequent-shape drift, same family as the
  pre-existing 11 drift groups (per-proof debugging pending — see
  `TODO_CI.md` §4).
  - **Residual detail for `selection_sort`:** A/B against `origin/main`
    (same file + same strategy closes there; the `MySubclass::footprint`
    represents axiom is term-identical on both sides, so the rewrite is not
    the cause). Open goal is the outer-loop exit obligation; its
    loop-invariant terms carry `<<origin(… ([loop_invariant @ [no file]]))>>`
    (cf. §17).
  - ~~`heap/comprehensions/sum1.key` remains a doesn't-close failure (gap
    §5).~~ — closes again as of 2026-11-11 (gap §5 re-measured RESOLVED).

## 5. `\sum` comprehension fidelity  — ✔ RESOLVED (re-measured 2026-11-11)

```java
@   ensures \result == (\sum int i; 0 <= i && i < a.length; a[i]);
```
- Fixtures: `key.ui/examples/heap/comprehensions/{sum0,sum1}.key`;
  `exceptional/SumClause.java`.
- **Before:** parsed and proved by KeY's own front-end.
- **After (JMLtk):** parses, but the resulting terms don't close automode
  proofs. Measured at `53dcefd914`: `ScDeterminismTest` 1 proof failure
  (`sum1.key`), `RealProofMtEquivalenceTest` 1 (`sum0.key`).
- **CORRECTION (re-measured at `53dcefd914`):** `arrayMax.key` and
  `polishFlagSort.key` (previously listed here) are **not** `\sum`-fidelity
  failures — they are loop proofs whose `loop_invariant` was lost to the
  fresh-substituted-loop regression, now resolved by the structural-lookup
  fix (`6a07c20e63`). They close again and are removed from this gap.
- Not strictly a "parse" gap — semantics/fidelity difference (same family as
  #3, but resolved).
- **Resolution 2026-11-11 (re-measured at tip `cfece36950`, local jmltk
  `1.2.1-SNAPSHOT` jar of 2026-11-07):** the `\bsum` fidelity is restored —
  no branch code change was needed. Verified three ways:
  - The two named gates are green in a fresh run: `ScDeterminismTest` 14/0
    (`sum1.key` closes in both runs, bit-identical) and
    `RealProofMtEquivalenceTest` 8/0 (`sum0.key` closes single-threaded and
    multi-threaded).
  - Term-level A/B against `origin/main`: the initial goal sequents of
    `sum0.key`/`sum1.key` carry the byte-identical `\bsum` term
    `bsum{i:int}(Z(0(#)), length(a), select<int>(heap,a,arr(i)))`; the only
    difference between the front-ends is the §17 `ensures @ [no file]` origin
    label.
  - The whole Fun `comprehensions` RunAll group matches its expectations: all
    10 `provable` fixtures close, `bsumSplitInvalid.key` stays open.
  No branch commit between the red measurement (`53dcefd914`, CI 2026-11-08)
  and the green re-measurement touches the JML-to-term path, so the fidelity
  improvement comes from the jmltk `1.2.1-SNAPSHOT` line itself (CI fetches
  the snapshot at build time; the exact fixing snapshot is unpinned).
  Caveat: `1.2.1-SNAPSHOT` is moving — re-verify on the next snapshot bump /
  release pin.

## 6. record-level JML (`/*@ nullable */` + spec comments on records)  — ✔ RESOLVED (goldens regenerated 2026-10-30; re-confirmed green in the 2026-11-11 full run)

```java
/*@ nullable */ record MyRecord(String test) { … }
record SimpleRecord(/*@ nullable */ String name, …) { … }
```
- Fixtures: `key.core/pipelineTests/records/input/**` +
  `expected/01…18/**` goldens (identical to `main`).
- **Before / on `main`:** `KeyJavaPipelineTest` → **136 tests, 0 failures**;
  goldens keep JML content (`//@ /*@ nullable */` at the textblock stage,
  `[[JML modifiers]]` markers and generated-member spec comments after
  `JMLTransformer`).
- **After (JMLtk front-end):** the record pipeline output differs from `main`'s
  goldens from stage 01 onward — the record-level annotation prints inline
  instead of being recategorized, and JML spec comments on synthesized record
  members are missing.
- **Status:** ⚠ **REGRESSION uncovered 2026-10-29 — not in the recorded
  baseline.** Measured at `bf7048ca5d`: **86 failures / 136 tests**
  (identical at the pre-rebase tip; `main` is green). The historical triage
  recorded only 1 failure for this class (the input-level `/*@ nullable */`
  rejection at `pipelineTests/records/input/RecordOverwriting.java:1`); that
  parse rejection is gone at HEAD, but the golden output now diverges broadly.
  Traceability: front-end parse/print + spec attachment differences, not a
  rebase artifact.
- **Resolution 2026-10-30 (HEAD `841b999eee`):** ✔ **RESOLVED — goldens
  deliberately regenerated.** `expected/` was promoted from the fresh
  `actual/` output (102 → 108 files, incl. the new `17_AnnotationMover`
  stage; `actual/` remains gitignored). The semantic differences are the
  faithful print of the current `RecordClassBuilder` template via JMLtk:
  `hashCode() == o.hashCode() ==> !\result` → `!=` and `o == null ==> !\result`
  → `o != null` (stages 05–16, 18; the old `==` forms came from the
  retired `PreParser` re-serialization), removed `[[JML modifiers]]`
  placeholder markers and inline nullable comments (01–06).
  `KeyJavaPipelineTest` is green **142/0** (byte-exact: `expected/` equals a
  fresh run's `actual/`, 108/108).

## 7. `spec_*_math` pragmas  — ✔ RESOLVED (JML modifiers → `SpecMathMode`)

```java
/*@ spec_java_math @*/
public class Test { … }
```
- Fixtures: `testcase/specMath/{java,bigint}/Test.java`,
  `testcase/speclang/testPackage/TestClass.java`.
- **Before:** class-level math-mode pragmas drove `SpecMathMode`.
- **After (JMLtk):** JMLtk parses the pragmas as JML modifiers; there is no
  `SpecMathMode`-specific clause or keyword.
- **Status:** RESOLVED at `242e6eb44d` (remediation R4) — the modifier keys map
  via `ModifierKind.JML_SPEC_*` to the type's `SpecMathMode` (`JMLInfoExtractor`),
  for class, method-level and inline model-method modes. The fixtures keep their
  `/*@ spec_java_math @*/` / `/*@ spec_bigint_math @*/` pragmas. Measured at
  `8fe1be5b6c`: `SpecMathModeTest` (2) and `ContractLoadingTests` (6, incl.
  `specMathJavaMathTest`/`specMathBigintMathTest`) all green.

## 8. single `=` in a JML expression  — ✔ RESOLVED (guarded)

```java
/*@ public normal_behaviour
  @   ensures \result = max;
  @*/
```
- Fixture: `exceptional/WrongEquals.java`.
- **Before:** KeY's grammar rejected it at parse time with
  *"Assignment operator '=' is not allowed in a JML specification expression."*
- **After (JMLtk):** accepted as an assignment expression — no parse error; the
  clause would be silently dropped by the re-serialization path.
- **Status:** guarded — the `JmlSideEffectChecker` now rejects the clause
  structurally (`WrongEquals` expects `JmlSideEffectException`).

## 9. labeled `break`/`continue` proofs  — ✔ RESOLVED (`6a07c20e63`)

- Test: `LoopScopeInvRuleTests.testDoAutomaticProofOfBenchmarkWithLabeledBreaksAndContinues`.
- **Before:** label-based benchmarks proved automatically.
- **After (at `8fe1be5b6c`):** parsed, but proof did not close.
- **Root cause (re-measured at `53dcefd914`):** not a parse gap and not a
  break/continue-specific difference — the benchmark's loop invariant was lost
  to the fresh-substituted-loop regression (the `loopScopeInvDia` family binds a
  structurally-equal, position-UNDEFINED loop on which the node-attached
  invariant is null). The structural-lookup fix (`6a07c20e63`) restores it.
  Measured at `53dcefd914`: `LoopScopeInvRuleTests` green.

## 10. `relax.proof` scripted-proof replay  — ✔ RESOLVED (2026-11-10)

- Tests: `TestCopyingReplayer.testJavaProof`,
  `TestEqualsModProofIrrelevancy.testJavaProof` (key.core), and
  `TestReferenceSearcher#testFindsReferenceInSameProof` (keyext.caching) — all
  load `key.ui/examples/heap/verifyThis15_1_RelaxedPrefix/relax.proof`.
- **Before:** replayed byte-identical.
- **After (pre-fix):** the load-time replay tracked the stored script
  node-for-node, then the **"Loop Invariant" rule** (`WhileInvariantRule`) at
  the loop-head goal aborted with `RuleAbortException("no invariant found")`;
  the step and its whole subtree were skipped and the proof loaded **not
  closed** (open node 40, 43 nodes vs. 4048 on `origin/main`).
- **Root cause (measured 2026-11-10 — supersedes the earlier `\strictly_nothing`
  frame attribution, which is wrong):** the goal program's `While` carried no
  attached `LoopSpecification` because the preceding
  `elim_double_block_3` step **rebuilds the `While` node** from the taclet
  pattern (`{ while(e) S }` → `while(e) S`) and the node-attached invariant was
  not carried over. Walked the replayed left spine with a scratch dump:
  - node 24 (after `methodBodyExpand`): `For plainInv=set` — PO init +
    `ProgVarReplaceVisitor` param substitution copy the invariant ✓
  - node 35 (after `for_to_while`): `While plainInv=set` —
    `ForToWhileTransformation` copies it ✓
  - nodes 35–39 (`i=0;` execution, OSS, `elim_double_block`): `While id=X
    plainInv=set` ✓
  - node 40 (result of `elim_double_block_3`): **`While id=Y
    plainInv=null`** ✗ — a fresh node, invariant lost.
  On `origin/main` the same reconstruction still resolves the invariant,
  because `SpecificationRepository.loopInvs` is keyed by
  `Pair<LoopStatement, Integer>` with **structural** `equals`/`hashCode`
  (`JavaProgramElement` hash = class + children; `LoopStatement.equals` = same
  class + position UNDEFINED or same line): the rebuilt While (UNDEFINED
  position) matches the registration of the original. The branch's
  node-attached design has no such fallback —
  `LoopInvariantBuiltInRuleApp.retrieveLoopInvariantFromSpecification` is a
  plain `loop.getLoopInvariant()` on the fresh node.
- **Fix:** re-attach the invariant in the reconstructing taclet, the same way
  `unwindLoopScope` already does: `elim_double_block_3`'s replacement now uses
  `#reattachLoopInvariant(while ( #e ) #s);` (the matched loop is the active
  statement, so `ReattachLoopInvariant` finds it in the match context and
  re-attaches it to the rebuilt node; no-op when no invariant is attached).
  `ReattachLoopInvariant` was generalized from `While` to `LoopStatement`
  (forward-compatible). The `for`/`do` variants (`elim_double_block_4..8`)
  have the same latent loss but are **not** extended yet: the JMLtk grammar
  (pinned `1.2.1-SNAPSHOT`) only accepts a `while` argument to
  `#reattachLoopInvariant`, so that needs a JMLtk grammar extension first
  (follow-up with the jmltk release pin).
- **Result (measured at the fix commit):** replay of `relax.proof`
  `closed=true nodes=4049`; `TestCopyingReplayer`, `TestEqualsModProofIrrelevancy`
  and `TestReferenceSearcher` all green. The `TestTacletEquality` golden
  (`key.core/src/test/resources/de/uka/ilkd/key/nparser/taclets.old.txt`) was updated
  for the new `elim_double_block_3` rendering (2137/2137 green).
- **Related (same commit):** `AnnotationMover` logged
  `ERROR "unexpected class: …JmlQuantifiedExpr"` for every JML bound variable
  (JMLtk parents the `VariableDeclarator` of a `\forall` under
  `JmlQuantifiedExpr`) — 116 errors per `relax.proof` load; the `Jmlish`
  parent is now skipped silently.

## 11. block-contract combination  — ✔ RESOLVED (2026-11-15, `acbe6aa3d2`)

- Tests: `ParallelProverDeterminismTest.sequentialAndOneWorkerProofsAreIdentical`,
  RunAll `blockContracts#Simple__addAbsoluteValues`.
- **Symptom:** `IllegalArgumentException: flags have to have the same size` in
  `ReplacementMap.replaceFlags` while combining block contracts.
- **Root cause (exposed by the JMLtk front-end, not a JMLtk parse gap):** a
  contract on a *labeled* block was extracted twice — once by the
  `StatementBlock` pass without labels and once by the `LabeledStatement` pass
  with the label list. JMLtk attaches the `JmlContract` to the `BlockStmt`, so
  both passes found it. The unlabeled copy has no `break`/`continue` flags,
  the labeled copy does, and `BlockContractImpl.Combinator` rejects the
  mismatch. The earlier “pre-existing” classification was an artifact of the
  old front-end attaching the contract to a different node.
- **Fix:** `SLEnvInput.addBlockAndLoopContracts` skips directly labeled blocks;
  `addLabeledBlockContracts`/`addLabeledLoopContracts` are the only pass for
  them (identity-based set, because `StatementBlock.equals` is structural).
  `Simple__addAbsoluteValues` now has one labeled contract per block and both
  the determinism test and the RunAll `blockContracts` group are green.

## 12.–16. JMLtk grammar tokens that are simply absent

(KeY's own `JmlParser.g4` had rules for all of these; see `JML_MAPPING.md`
Part C/D. Gaps first reported there are re-listed here with their status.)

### 12. clause keywords `when`, `duration`, `working_space`, `captures`, and legacy `name "..."`  — ⚠ ACCEPTED (upstream)
`when`/`duration` were already rejected by KeY's own `TextualTranslator`
("not supported by KeY"), so the real losses are `working_space` and
`captures`. The clause-name (`name "..."`) is **replaced, not lost**: named
spec cases are written in the JMLtk-native form `[behavior] <name>:` (an
identifier prefix, e.g. `public normal_behavior CaseA: ...`), which JMLtk
parses into `JmlContract.name`; `JmlToTextual.toSpecCase` carries it to the
spec-case name and `JMLSpecFactory.generateName` to the operation contract
name (fixture `testcase/speclang/njml/NameClause.java`, test
`ContractLoadingTests.nameClauseCarriesContractName`). The legacy string form
is still rejected loudly by `JmlDocRemoval` with a migration hint, because a
silent drop would weaken the specification.

### 13. pragma-statements `//@ nowarn;`, `//@ debug;`  — ⚠ ACCEPTED (pinned level-dependent)
Tokens absent from JMLtk. At class level the unparseable comment surfaces loudly as a
`ProofInputException` ("Encountered unexpected token"); at method level the leftover falls back to
KeY's own grammar (`nowarn_pragma`/`debug_statement`) and unparseable leftovers are dropped
silently. Status quo pinned by `exceptional/NowarnDebug.java` (class, loud) and
`exceptional/NowarnDebugInMethod.java` (method, drop).

### 14. datagroup / monitor clauses  — ✔ RESOLVED (loud guard)
```java
//@ monitors_for g;   // mis-parses into a spurious JmlFieldDeclaration
//@ readable_if g;    // same
//@ writable_if g;  in_group g;  maps_into g;  datagroup g;
```
JMLtk fabricates a `JmlFieldDeclaration` (keyword as bogus type). The `JMLTransformer` guard
(`DATAGROUP_FAMILY`: `datagroup`, `in_group`, `maps_into`, `monitors_for`, `readable_if`,
`writable_if`, `mapped_by`, `repr`) rejects them loudly with an `IllegalArgumentException` instead
of installing spurious fields; pinned per keyword by
`exceptional/{Datagroup,MonitorsFor,ReadableIf,WritableIf,InGroup,MapsInto}.java`.

### 15. `\strictly_nothing`, `\nothing`, `\everything`  — ✔ RESOLVED (measured 2026-11-10)
**Stale — the names work.** JMLtk lexes all three locset names as
`JML_IDENTIFIER` into a `NameExpr` **that keeps the leading backslash**;
`JmlToTextual.exprList` re-serializes them verbatim, and KeY's own `JmlLexer`
(expr mode) re-lexes them to the special tokens `STRICTLY_NOTHING` (211),
`NOTHING` (179) and `EVERYTHING` (133). The parse then takes the
`storeRefUnion → storeRefList → storeref` production (not the assignable-clause
`STRICTLY_NOTHING` alternative) and the `Translator` maps them to
`tb.strictlyNothing()` / `tb.empty()` / `tb.createdLocs()` respectively —
identical to the pre-takeover translation. Measured in every clause position
(`assignable`, `modifies`, `represents`, loop contracts); pinned by
`LocsetClauseTranslationTest` (5 tests).

Residual (upstream, was mitigated): JMLtk used to have **no method-level
`accessible` clause** — its class-level `JmlClassAccessible` production was
selected for every comment starting with `accessible` and requires the
`accessible <var> : <exprs>;` form, so the KeY method-level forms
(`accessible this.x;`, `accessible \nothing;`) were a hard JMLtk error. The
`KEY_JML_FALLBACK` re-parse with KeY's own grammar recovered them. jmltk #185
fixes the dispatch with a full syntactic lookahead, so a leading
`accessible <locs>;` clause reaches the method-contract production; JMLtk's
`LeadingAccessibleClauseTest` guards that form. Class-level `accessible` stays
JMLtk-native (via `JmlToTextual.toDepends`).

### 16. assert label after `assert`  — ✔ RESOLVED (JMLtk)

Both forms are parsed:

```java
//@ assert LAB: e;    // KeY form — label stored in JmlExpressionStmt.getLabel()
//@ LAB: assert e;    // JML-standard prefix form — parsed as JmlLabelStmt
```

`JmlLabeledAssertTest` (jmltk) pins the postfix form, the prefix form, labels on
`assume`/`set`, and a scripted `assert LAB: e \by { … }`.

## 17. origin-label file info for re-parsed JML  — ✔ RESOLVED (2026-11-15, root cause: position propagation)

- **Symptom (display):** origin labels on JML terms re-parsed from the JMLtk AST render
  as e.g. `Precondition @ [no file]` instead of the pre-takeover
  `Precondition @ file Foo.java @ line 42`.
- **Symptom (reload — found 2026-11-08 in the RunAll triage):** a proof
  **saved** under the JMLtk front-end contains origin strings like
  `requires @ [no file]`; reloading that proof **fails**, because
  `OriginTermLabelFactory.parseOrigin` accepts only `(implicit)`,
  `@ file <name> @ line <n>` and `@ node <n> (<rule>)` — it throws
  `TermLabelException("Malformed origin string: \"requires @ [no file]\"")`
  on the `[no file]` form that `FileOrigin.toString()` itself renders for
  null-URI origins (`OriginTermLabel.java:743`). The renderer and the parser
  are asymmetric.
- **Mechanism:** the converter re-serializes clause text from the typed JMLtk
  AST and re-parses it with `JmlFacade.createLexer(String)`, whose
  `CharStreams.fromString` carries **no URI** (the `createLexer(PositionedString)`
  overload does carry URI + line/column, but the re-parse sites —
  `JP2KeYConverter.visit(JmlExpressionStmt)`, `toProofScript`, the
  `JmlDocStmt` fallback, `JMLTransformer`'s fallback re-parse — use the
  no-URI variant). `LabeledParserRuleContext.constructTermLabel` then reads
  `SourceNames.getURIFromTokenSource(...)` → null and builds
  `OriginTermLabel.FileOrigin(specType, null, line)`; `OriginTermLabel` renders
  the null-URI case as `specType + " @ [no file]"`.
- **Impact:**
  - *Display:* cosmetic — `OriginTermLabel.isProofRelevant()` is `false` and
    replay compares via `EqualityModuloProofIrrelevancy`.
  - *Save→reload (NEW, 2026-11-08):* **blocker**. The RunAll corpus saves
    proofs and reloads them in the same run (reload-enabled groups); the
    saved file carries `requires @ [no file]` origins and the reload aborts
    with the `Malformed origin string` above. Measured (local run at branch
    tip, Fun corpus): group `other`
    (`heap/verifyThis26_01_hIndex/update.key.proof`, saved proof line 4806)
    and group `list_seq`
    (`heap/list_seq/SimplifiedLinkedList.remove.key.proof`, line 1575).
    Any saved proof that contains a JMLtk-converted spec (contract clauses
    included — the failing origins are `requires` clauses of operation
    contracts) fails to reload; this is a branch-side round-trip bug, not a
    defect of the recorded recordings.
- **Root cause (fixed 2026-11-15):** the re-parse sites discarded the JMLtk
  node's position by calling `JmlFacade.createLexer(String)`
  (`CharStreams.fromString`), so the lexer had no URI and started at line 1.
  The positional information *is* present and preserved in the AST classes
  (`Node.getRange()` + `CompilationUnit.getStorage()`); it simply was not
  forwarded.
- **Fix:** new `JmlFacade.positionedString(Node, String)` builds a
  `PositionedString` from the node's source URI and 1-based start line/column.
  All re-parse sites now pass the originating node: `JmlToTextual.parse(...)`
  (contract clauses and class-level declarations), `JP2KeYConverter`
  (`assert`/`assume` expressions, `set`, proof scripts), `JMLTransformer`'s
  `JmlDocStmt` fallback, and `JMLSpecFactory`'s merge-point re-serialization.
  Origins now render as e.g. `ensures @ file ArrayList.java @ line 16`
  (verified on the SmansEtAl fixture).
- **Backward compatibility:** `OriginTermLabelFactory.parseOrigin` still
  accepts the legacy `<specType> @ [no file]` rendering (mapped to
  `FileOrigin(specType, null, 0)`), so proofs saved before this fix reload.
  `OriginTermLabelTest#testNoFileOriginRoundTrips` and
  `JmlFacadeTest#positionedStringPreservesSourceAndLine` pin both directions.
- **Fix options (recorded):** (a) propagate the JMLtk node's position to the
  re-parse (URI via `CompilationUnit.getStorage().getPath()` + line/column) so
  origins carry a real file — fixes display *and* round-trip; (b) make
  `parseOrigin` accept the `[no file]` rendering (map it to a null-URI
  `FileOrigin`); (c) render null-URI origins as `(implicit)`.
  Option (a) is implemented; (b) is kept for old proofs.

## 18. DL-typed ghost locals with initializer (quicksort)  — ✔ RESOLVED (2026-11-15)

```java
//@ ghost \seq seq3 = \dl_array2seq(array);
```
- Fixtures: `key.ui/examples/heap/quicksort/{sort,sort-jmlscript,split,split-jmlscript}.key`
  (all load `Quicksort.java`).
- **Symptom:** the proof fails to **load** (`ProblemLoaderException` ←
  `BuildingExceptions`) — it is never proved or replayed.
- **Root cause (JMLtk parse dump, `53dcefd914`):** JMLtk (both
  `1.1.0-SNAPSHOT` and `1.2.1-SNAPSHOT`) parses the KeY-specific ghost *local*
  `//@ ghost \seq <name> = \dl_array2seq(array);` as a class-level
  `JmlFieldDeclaration` (`ghost` is a field-level modifier in standard JML)
  and reports the hard problem *"Class-level JML declaration
  JmlFieldDeclaration is not allowed within methods"*. `JavaService.unwrapParseResult`
  only tolerates the method-level "Could not handle the JML comment" gap (plus
  the accompanying location-less ANTLR problems), so this hard problem aborts
  the load. (A plain `//@ ghost T x = plainCall();` without the DL-escape
  initializer does parse as `JmlGhostStmt`.)
- **Also in the file (tolerated, not fatal):** two `\by` proof scripts with
  KeY-specific commands (`oss;`, `rule "…";`, `case "…":`,
  `instantiate hide:true …`) → JMLtk "Could not handle the JML comment" →
  leftover handled by the `KEY_JML_FALLBACK` re-parse.
- **Pre-existing, not from the bump:** CI 2026-11-02 at `ed348636cb` (jmltk
  `1.1.0-SNAPSHOT`) failed identically (`MtScriptStressTest` ×2, same exception
  at the same line). Unrecorded until now because the `testMt*`/`testRunAll*`
  integration jobs were not part of the local Appendix-A baseline.
- **CI impact:** `testMtStress` (`MtScriptStressTest` ×2) and the `quicksort`
  group of `testRunAllFunProofs`.
- **RESOLVED (2026-11-15) — upstream fix + two KeY-side follow-ups:**
  - **jmltk PR #99** (`8f9ab4462`; snapshot `1.2.1-20261115.031329-3`) makes the
    grouped ghost-local + proof-script comment parse as method-level JML: the
    ghost becomes a `JmlGhostStmt` and the scripts become typed
    `JmlProofStmt`s. The misleading class-level diagnostic is gone.
  - `JP2KeYConverter.toProofScript` now serializes the `JmlProofStmt` AST
    directly instead of using `Node.toString()`: jmltk's pretty printer wraps a
    multi-command `case` branch in `{ … }`, which KeY's proof-script grammar
    does not accept (the source `Quicksort.java` has no braces there).
  - `OriginTermLabelFactory` accepts the `[no file]` origin rendering (§17), so
    the multi-core proof saved by the stress test reloads closed.
  `MtScriptStressTest` is **2/2 green**: `sort.script` closes under the
  single-core and 8-worker provers, and the saved multi-core proof reloads as a
  closed single-core proof. This also clears the `quicksort` group load failure
  in `testRunAllFunProofs`.
- **Fix options (recorded):** fix upstream in JMLtk (a `ghost` local with a DL
  type/initializer must parse as a statement, not a class-level field); or
  rewrite the example source; or (KeY-side) tolerate this specific hard problem
  and convert the statement-position `JmlFieldDeclaration` back into a ghost
  local — conflicts with the loud-failure policy and needs care.

---

## 19. `ensures_redundantly` clause kind  — ✔ RESOLVED (2026-11-15)

```java
@ ensures_redundantly l.footprint == \old(l.footprint);
```
- Fixture: `key.ui/examples/heap/SmansEtAl/src/Iterator.java:11`.
- **Original behavior (verified):** the pre-takeover `JmlLexer.g4` declared
  `ENSURES: ('ensures' | 'post') (Pfree|Pred)` with
  `fragment Pred: '_redundantly'?`, so `ensures_redundantly` lexed as a plain
  `ENSURES` token and was translated exactly like `ensures`.
  `requires_redundantly` worked the same way via `REQUIRES`.
- **Root cause:** JMLtk models the suffix as a distinct clause kind
  (`ENSURES_REDUNDANTLY`/`REQUIRES_REDUNDANTLY`), and
  `JmlToTextual.handleSimpleClause` only listed `ENSURES`/`ENSURES_FREE`
  (resp. `REQUIRES`/`REQUIRES_FREE`), so the dispatch threw
  `Unsupported clause kind: ENSURES_REDUNDANTLY`.
- **Fix (matching the original behavior, no warning needed):**
  `JmlToTextual` now maps `ENSURES_REDUNDANTLY` and `REQUIRES_REDUNDANTLY` to
  the plain clause path. The `_redundantly` suffix is a soundness hint, not
  extra semantics; dropping it preserves the pre-takeover translation.
  `ArrayList_add.key` (SmansEtAl) loads again.
- **CI impact:** clears the `testRunAllFunProofs` `SmansEtAl` load failure.

## 20. `assignable_free` clause body  — ✔ RESOLVED (2026-11-15, jmltk build 4)

```java
@ assignable_free \nothing;
@ assignable_free field;
```
- Fixtures: `key.ui/examples/standard_key/java_dl/jml-free/AssignableLoopFree.java:14,22`
  (and `AssignableFree.java` in the same directory); group = the 13 `.key`
  files of `key.ui/examples/standard_key/java_dl/jml-free/`.
- **RESOLVED (2026-11-15):** jmltk build `1.2.1-20261115045514-4` adds
  `JmlClauseKeyword.ASSIGNABLE_FREE` (the jmltk PR #100 reproducer merged as
  `e1dad353f`); the parser now emits a normal `JmlMultiExprClause` instead of a
  bogus field. KeY maps it to `TextualJMLSpecCase.ClauseHd.ASSIGNABLE_FREE`
  (and `TextualJMLLoopSpec.ClauseHd.ASSIGNABLE_FREE` for loop contracts),
  parsing the text with KeY's `assignable_clause`/`loop_assignable_clause`
  (the KeY lexer's `Pfree` suffix already accepts `assignable_free`).
  Re-tested locally: the `javadl` group now loads all `jml-free` files
  (`assignableFree*`, `loopInvFree`, `ensuresFree`); only the known
  doesn't-close drift (`for_Array`, `for_Iterable`, `for_ReferenceArray`)
  remains.
- **Historical symptom:** load failed with
  `UnsolvedSymbolException{context='null', name='assignable_free'}` thrown
  from `JP2KeYConverter`'s `ClassOrInterfaceType` handling
  (`getKeYJavaType` → `type.resolve()`, `JP2KeYConverter.java:1268`, via
  `visit(ClassOrInterfaceType)` at `:449`).
- **Root cause (upstream JMLtk):** JMLtk has no `assignable_free` clause
  keyword at all. In a **method contract** it recovers silently by treating
  `assignable_free field;` as a Java field declaration: the parse is
  *successful*, the clause is dropped, and a bogus
  `FieldDeclaration(type=assignable_free, vars=[field])` is inserted into the
  class body. KeY's converter then visits that field, resolves the "type"
  `assignable_free` and aborts with `UnsolvedSymbolException`. In a **loop
  contract** the same clause is rejected loudly (`Encountered unexpected
  token: "assignable_free"`), because the loop-clause rule has no class-level
  fallback.
- **Reproducer (jmltk):** branch `weigl/assignable-free` (from `origin/main`),
  `AssignableFreeClauseTest#assignableFreeInMethodContractIsNotAMisplacedField`.
  It asserted that `assignable_free` is either represented as a JML clause or
  rejected loudly, and that it never becomes a `FieldDeclaration`; merged as
  jmltk PR #100.
- **CI impact:** `testRunAllFunProofs` group `javadl` now loads; the remaining
  group failures are the known `for_*` doesn't-close drift, not a load error.
- **Fix (implemented upstream):** `assignable_free` was added to the JMLtk
  clause grammar/`JmlClauseKeyword` (mirrors `assignable`); KeY translates the
  new `ASSIGNABLE_FREE` kind on method and loop contracts.

## 21. committed `perm.proof` no longer replays  — ✔ RESOLVED (2026-11-15, re-recorded)

- Fixture: `key.ui/examples/heap/permutedSum/perm.proof` (tracked; 1 of the
  155 tracked `.proof` files under `key.ui/examples`), group
  `reload_examples` (`TestProperty.LOADABLE`).
- **RESOLVED (2026-11-15):** `perm.proof` was re-recorded under the JMLtk
  front-end (`bfa9004580`). Rechecked in isolation:
  `KeYEnvironment.load(perm.proof).getReplayResult()` reports status
  `Proof replayed successfully.` with **0 errors**, and the RunAll
  `reload_examples` group is green.
- **Historical symptom:** the proof **loads** (environment-level load succeeds) but the
  recorded replay reports **6 errors** → `replayResult.hasErrors()` → group
  fails. Error mix (reproduced locally at branch tip):
  - `IntermediateProofReplayer$TacletAppConstructionException: Could not
    reconstruct the rule application: the stored position does not fit the
    current sequent` (a `Perm::#pIdx`-heavy goal), and
  - `BuiltInConstructionException: One Step Simplification is missing …`
    (the replayer finds no reconstructable application for the stored
    built-in step — the generic "missing binary" wording of
    `IntermediateProofReplayer.java:735` for a not-reconstructable app).
- **Interpretation:** the proof was recorded with the pre-takeover front-end;
  under the JMLtk front-end the spec/sequent shape at some goals differs
  enough that recorded rule applications no longer reconstruct. Same family
  as the `relax.proof` replay gap (§10) — a committed proof whose recording
  is stale against the new front-end. Not a save/reload format bug: a plain
  `KeYEnvironment.load` of the file succeeds.
- **CI impact:** `testRunAllFunProofs` group `reload_examples`.
- **Fix options:** regenerate the recording under the JMLtk front-end
  (re-prove `perm.key` and re-record), or repair the drift at its source
  (whichever of the §4/§5/§17/§18-style shape differences feeds these goals).

## 22. `javadl` enhanced-for proofs lose their loop invariant  — ✔ RESOLVED

- Fixtures: `testRunAllFunProofs` group `javadl`,
  `standard_key/java_dl/java5/for_Array.key`, `for_Iterable.key`,
  `for_ReferenceArray.key`.
- **Symptom:** `for_Array` stopped after 49 nodes with one open goal; the
  invariant rule never saw the source invariant. `for_Iterable` and
  `for_ReferenceArray` failed similarly.
- **Cause:** after moving loop specifications from the repository to the loop
  AST nodes, the program copies built while instantiating the enhanced-for and
  `for_to_while` rules did not carry the specification. The `For` passed to
  `for_to_while` no longer had an invariant, and the invariant recovered from
  the enclosing method still used the original method variables (`a`, `s`)
  whereas the running program uses the parameter copy (`_a`) and copied locals.
- **Fix:** the enhanced-for elimination recovers the still-attached invariant
  from the enclosing method body (no central registry) and the
  `for_to_while` transformation receives the source invariant together with
  the current program's variable map. It instantiates `\index` with the
  generated while index and rewrites the invariant, free invariant,
  `modifiable`, and variant terms to the current program variables. The
  iterable branch applies the same variable remapping after replacing
  `\values`.
- **Result:** the three examples close with 331/164/301 nodes (upstream:
  333/164/303); `vararg.key` remains green.

## 23. multiple heap qualifiers per JML clause  — ✔ RESOLVED (2026-11-15, republished `1.2.1-SNAPSHOT`)

- Fixtures: `heap/javacard/updateBalance0.key`, `updateBalance1.key`,
  `setArray1.key`, `setArray2.key`, `arrayFillNonAtomic.key`; sources
  `heap/javacard/src/javacard/framework/{OwnerPIN,PIN,Util}.java`.
- **Syntax:** a clause may carry several heap qualifiers, e.g.
  `assignable<heap><savedHeap> validatedRep;`,
  `requires<savedHeap> …;`, `loop_invariant<savedHeap> …`.
- **Before:** JMLtk's grammar used `(heaps=JmlHeaps())*`, which reassigned
  the heap list on every match instead of appending. Only the last qualifier
  survived; `assignable<heap><savedHeap>` arrived in KeY as `savedHeap`
  only, producing a wrong frame (`allLocs`). Three of the five javaCard
  proofs (`setArray1`, `setArray2`, `arrayFillNonAtomic`) then failed to
  close (the other two passed).
- **Resolution:** fixed upstream in the republished `1.2.1-SNAPSHOT`
  (2026-11-15). No KeY-side workaround is needed. Verified with a refreshed
  dependency snapshot: all five proofs close with the same node counts as
  `origin/main` (`updateBalance0` 344, `updateBalance1` 314, `setArray1`
  516, `setArray2` 567, `arrayFillNonAtomic` 2626).

## 24. default/exceptional contract for the no-arg constructor — ⚠ OPEN / NOT SCHEDULED

- Fixture: `key.ui/examples/heap/vstte10_05_Queue/src/LinkedList.java`,
  constructor `LinkedList()`.
- **Old (`main`):** in addition to
  `LinkedList[LinkedList::LinkedList()].JML normal_behavior operation contract.0`,
  the specification repository also contains a default/exceptional contract

  ```text
  LinkedList[LinkedList::LinkedList()].JML operation contract.0
  pre:  {heap=true}
  post: {heap=and(
           imp(exc == null, \inv(self)),
           imp(exc != null, ... signals Error / RuntimeException ...))}
  ```

- **New (JMLtk branch):** only the explicit `normal_behavior` contract is
  extracted. The default/exceptional counterpart is missing.
- **Impact:** low. `LinkedList_LinkedList1.key` and `LinkedList_LinkedList2.key`
  select the `(int, LinkedList)` constructor and do not use this contract.
  The current VSTTE10 open goals are a class-invariant-cut/proof-strategy
  issue, not caused by this missing contract.
- **Status:** bucket-list parity follow-up; not scheduled. Re-check when the
  VSTTE10 proof-strategy work is finished, in case the no-arg constructor's
  default contract participates in an invariant cut.

## 25. repeated information flow sections — ✔ RESOLVED (token-text serialization)

- Fixture: `UserAccount.tryLogin` (ToyBanking) attaches two `\declassifies` sections to one
  `determines` clause; covered by the `ToyBanking_fullmacro` `RunAllProofsInfFlow` group
  (`banking_example` and `banking_example2`).
- **Old (`main`):** the clause text was parsed by KeY's own grammar, which accepts repeated
  `\declassifies`/`\erases`/`\new_objects` sections (`decl+=infflowspeclist`) and accumulates
  all of them (`Translator.visitDetermines_clause`).
- **JMLtk:** `JmlInfFlowClause` holds a single `NodeList` per section and the hand-written
  parser production (`GeneratedJavaParser`) assigns every `\declassifies` occurrence to the same
  field, so only the last section survives. Re-printing the AST silently weakened the contract
  and left the `tryLogin` non-interference proof open.
- **Status:** RESOLVED on the KeY side. `JmlToTextual.infFlowText` reconstructs information flow
  clauses from their JMLtk token range (`clauseTokenText`), so repeated sections survive
  verbatim; the AST-based serialization remains as the fallback for nodes without a token range.
  `ToyBanking_fullmacro` 11/11 green with unchanged example sources.
- The upstream AST limitation remains for other AST consumers. Suggested upstream fix:
  accumulate into the section lists instead of overwriting them.

## 26. element-domain quantifiers — ✔ RESOLVED (front-end desugaring, 2026-12-07)

- Fixture: `key.core/src/test/resources/testcase/jmltkfeatures/elementquantifier/ElementQuantifier.java`
  (`\forall`/`\exists` over an array, `\forall` over a range, `\sum` over an array); unit coverage in
  `JmlElementQuantifiersTest`, end-to-end coverage (load + proof obligation construction) in
  `ElementQuantifierTranslationTest`.
- **Before:** JMLtk parsed the element-domain form, but `JmlToTextual` re-serialized it verbatim into
  KeY's `JmlParser.g4`, which only knows the classic binder form — the load failed with a raw ANTLR
  error (`no viable alternative at input '(\forall int e :'`).
- **Status:** RESOLVED on the KeY side. `JmlElementQuantifiers` rewrites every
  `JmlQuantifiedExpr` that JMLtk classifies as an element quantifier through jmltk's core
  `JmlQuantifierDesugarer` (the implementation the JMLtk tool backends use as well), before the
  unsupported-feature guard runs:
  `(\binder int x : lo..hi; F…) ⇒ (\binder int x; lo <= x && x < hi; F…)` and
  `(\binder T x : a; F…) ⇒ (\binder int _i; 0 <= _i && _i < a.length; F[x := a[_i]])`.
  The walk is post-order, so nested element quantifiers are rewritten inside-out with a fresh index.
- **Limits (loud):** `Iterable` domains (and domains whose type cannot be resolved) have no KeY
  representation; they are left untouched and rejected with a dedicated diagnostic instead of
  reaching KeY's parser (§27).
- **Upstream edge case worked around:** jmltk's desugarer substitutes the bound variable only in
  *descendants* of the quantified expression, so a body that is exactly the bound variable
  (`(\sum int e : a; e)`) kept an out-of-scope `e` and failed later with
  "Cannot resolve 'e'". `JmlElementQuantifiers` wraps such a body in parentheses before the rewrite
  (`(\sum int _i; 0 <= _i && _i < a.length; (a[_i]))`), which is semantically neutral. Remove the
  workaround once the upstream desugarer substitutes at the expression root.

## 27. constructs without a KeY translation — ✔ REJECTED LOUDLY (2026-12-07)

JMLtk accepts more JML than KeY translates. Before this guard the unsupported constructs either
disappeared without a trace or failed with an opaque parser/NPE error further down the pipeline,
which contradicts the front-end takeover's "never drop or weaken a specification" rule.
`JmlUnsupportedFeatureChecker` now rejects each of them with one explicit diagnostic at load time
(construct and source line); tests: `JmlUnsupportedFeatureTest`, fixtures under
`key.core/src/test/resources/testcase/jmltkfeatures/`.

| Construct | Diagnostic | Translation status |
|---|---|---|
| `model class` type-level declarations | `JML model classes are not supported by KeY yet` | follow-up: decide spec-only semantics (exclude from `JavaInfo`/constructors) or keep rejecting |
| class `constraint` clauses | `JML class constraint clauses are not supported by KeY yet` | follow-up: wire `JmlBodyClauseKeyword.CONSTRAINT` to the existing `history_constraint` grammar and a class-axiom element |
| element quantifiers over `Iterable` (or unresolvable domains) | `JML element quantifier domains: only range (lo..hi) and array domains are supported by KeY; this domain is not` | see §26 |

Notes:
- Refining blocks left this table with the block-contract mapping (§29): snapshot
  `1.2.1-20261207.120740-8` parses the `begin`/`end` grouping (`6733eea82`), so the contract is
  translated instead of being rejected or dropped.
- **Upstream regression workaround:** snapshot `1.2.1-20261207.120740-8` attaches the modifiers of
  a JML comment that is grouped with a preceding class-level comment to that class-level
  declaration, so the following field silently loses e.g. `spec_public`
  ([jmltoolkit/jmltk#167](https://github.com/jmltoolkit/jmltk/issues/167)). `JMLTransformer` moves
  such field modifiers back to the field (`restoreGroupedFieldModifiers`, covered by
  `JmlGroupedDocModifierTest`); the workaround is removed once the snapshot is fixed.
- `\datatype` declarations and `\match` expressions moved out of this table with the first datatype
  lowering (§28); unsupported datatype variants are still rejected loudly.
- `\lemma` declarations left this table with the lemma translation (§30): a lemma is verified as
  a boolean model method, its `\by` script proves the contract obligation, and `use_lemma` is
  available as a proof-script command.
- Class `constraint` clauses were already dropped by the pre-takeover front end (`main` has the
  `history_constraint` grammar rule but no extraction path); the guard fixes that parity gap on
  the branch without changing the translation.

## 28. JML algebraic data types — ✔ SUPPORTED (declarations, `\match`, functions/equations, parametric monomorphisation, logic-type bridge, 2026-12-07)

- Fixture: `testcase/jmltkfeatures/datatype/DatatypeMatch.java`; unit coverage in
  `JmlDatatypesTest` and `JmlMatchEliminationTest`, end-to-end coverage (load + proof obligation)
  in `JmlDatatypeTranslationTest`.
- **Lowering:** a monomorphic JML declaration
  `\datatype Nat { zero(); succ(Nat pred); };` is rendered as KeY's own free-datatype declaration
  `\datatypes { Nat = zero | succ(Nat pred); }` and evaluated through `KeyIO` into the initial
  configuration before any contract is translated (`SLEnvInput#registerJmlDatatypes`). KeY's
  existing datatype machinery then provides the sort, the constructor and selector (destructor)
  functions and the derived induction/injectivity taclets — no parallel theory is introduced.
- **Expressions:** constructor and selector applications resolve through the new
  `SLFunctionResolver`, which is registered after the program-member resolvers (fields, model
  methods, types keep priority). `\match` — including constructor, variable and wildcard
  patterns and nested patterns — is eliminated into conditional expressions before the clauses are
  re-serialized: constructor patterns become constructor tests, pattern variables become selector
  applications, and the last arm (exhaustiveness is validated by JMLtk) is the default branch.
  JMLtk's selector syntax `C.sel(x)` (and `C(...).sel`) is rewritten to `sel(x)`.
- **Datatype functions and equations:** a declaration `int len(Nat n);` becomes a KeY function
  `int len(Nat);`, a definitional body `int one(Nat n) = 1;` becomes the axiom
  `\forall Nat n; one(n) = 1`, and each equation `len(zero()) = 0;` becomes an axiom in which the
  pattern variables are quantified over their inferred sorts (`\forall Nat p; len(succ(p)) =
  (1 + len(p))`). Nested constructor patterns and wildcards are supported; the axiom names are
  derived from datatype/function/index, so they are deterministic. JMLtk attaches the equations to
  the most recently declared function, so equations must follow the function they belong to.
- **Body expressions:** a function body or equation is rendered to KeY term syntax from the shared
  subset of JML and KeY terms (variables, constructor/function calls, `true`/`false`, int literals,
  `+ - *`, comparisons, `==`/`!=`, `&&`/`||`, `!` and conditionals). A `\match` in a body is first
  eliminated exactly as in contracts, so `\match n { case zero() => 0; case succ(p) => len(p); }`
  becomes `\if (n = zero()) \then (0) \else (len(pred(n)))`. Anything outside that subset (casts,
  arrays, `\old`, long/float literals, division, …) is rejected with an explicit message instead
  of being emitted as text KeY would misparse.
- **Java-type ↔ logic-sort bridge:** datatype names are registered as specification-only types
  (`Services#registerLogicType`). The registration happens early in
  `JavaService#transformModel`, before the Java AST is converted, because program declarations and
  quantifier binders may already use a datatype name. Three consumers make the names usable:
  `LogicalTypeSolver` teaches the JavaParser symbol solver the datatype types (so `Type.resolve()`
  works for ghost/model field types and method signatures), `JP2KeYTypeConverter` then produces the
  sort-backed `KeYJavaType`, and `SLLogicalTypeResolver` resolves the names in specification type
  positions such as `\forall Nat n; …`. `SLEnvInput` only adds the derived datatype taclets then,
  because the declarations are already in the namespaces.
- **Parametric datatypes:** monomorphised from the specification's own type uses. JMLtk's symbol
  solver does not resolve datatype types and KeY's JML grammar has no syntax for instantiating a
  generic logic function, so the instantiation is read from the JML type positions: a declaration
  `\datatype List<A> { nil(); cons(A head, List<A> tail); }` used as
  `\forall List<Integer> xs; …` is emitted as `List = nil | cons(int head, List tail)` and the
  type arguments are dropped from the JML type nodes, so constructor and function calls keep
  their names. `Integer`/`Boolean` map to `int`/`boolean`. A datatype must have exactly one
  instantiation per problem; different sort tuples for the same datatype, non-logic type
  arguments (`String`, …), nested generic arguments (`List<List<Integer>>`), and member types
  that instantiate *another* parametric datatype are rejected with an explicit message.
  A parametric datatype without any JML type use is not declared (warning).
- **Limits (loud diagnostics):** constructor/function arguments other than
  `int`/`boolean`/another datatype are rejected with an explicit message; datatype function
  names must not collide with existing logic functions (KeY reports the duplicate).
- **Robustness fixes that came with it:** `Translator` no longer casts every resolved call to
  `IProgramMethod` (a call may legitimately resolve to a logic function), and
  `SLMethodResolver` returns "not a program method" for arguments without a Java type instead of
  asserting inside `KeYJPMapping`.

## 29. JML refining blocks — ✔ SUPPORTED (2026-12-07)

- Fixture: `testcase/jmltkfeatures/refining/RefiningBlock.java`; end-to-end coverage in
  `JmlRefiningBlockTest`.
- **Mapping:** JMLtk groups `//@ refining <clauses> //@ begin … //@ end` into a
  `JmlRefiningStmt` whose contract clauses apply to the enclosed region. KeY maps the region to a
  **block contract**: the enclosed statements stay in the program (as a `StatementBlock`), and
  `JMLSpecExtractor` turns the refining contract into a `BlockContract`, so the region is verified
  against its own specification (`FunctionalBlockContractPO`) and can be used through the block
  contract in the enclosing method. `refining` is therefore no longer in the §27 reject list.
- **Implementation detail:** JavaParser's symbol resolver only understands real block scopes, so
  the pipeline replaces the `JmlRefiningStmt` by a `BlockStmt` with the same statements (marked
  with `MarkerStatementHelper.KEY_REFINING_BLOCK`). The JMLtk node stays registered as an alias in
  `KeYJPMapping`, so `JMLSpecExtractor` still sees the contract carrier while the statements
  resolve like ordinary Java code. The pipeline recurses into the replaced block, so
  assert/set/ghost statements and nested refining/loop specs inside a refining block are
  processed as usual.
- **Limits:** the contract may only refer to variables visible at the block entry (method
  parameters, fields, and locals declared before the block), matching KeY's block-contract
  scoping; a block-local variable declared inside the refining region is not visible in its
  `ensures` (declaration order in JMLtk's own example follows the supported form).

## 30. JML lemmas and `use_lemma` — ✔ SUPPORTED (2026-12-07)

- Fixture: `testcase/jmltkfeatures/lemma/LemmaExample.java`; end-to-end coverage in
  `JmlLemmaTest` (contracts found, each contract proof closed by its script, `use_lemma` used by
  one lemma's script, `\seq`-typed parameter).
- **Declaration:** JMLtk parses `/*@ requires …; ensures …; lemma L(…) \by { … }; @*/` into a
  `JmlLemmaDeclaration` with modifiers, parameters, a mandatory `\by` script and (since snapshot
  `1.2.1-20261207.120740-8`) the lemma's contract. `JMLTransformer` turns the declaration into a
  **`boolean` model method** named like the lemma, with the lemma's contract attached and a
  `lemma` JML modifier (`ModifierKind.JML_LEMMA`, `MethodDeclaration#isLemma`,
  `ProgramMethod#isLemma`). The following member does not inherit the lemma's contract or
  modifiers. Parameters may use KeY's logic types (`\seq`, `\bigint`, `\locset`, `\map`);
  `JP2KeYConverter` maps `\`-prefixed type names to the primitive `KeYJavaType`s.
- **Verification:** the lemma's proof obligation is the model-method contract PO
  (`…JML model_behavior operation contract.N`). `LemmaScriptMacro` recognises it by that name,
  re-parses the JMLtk `\by` script against KeY's proof-script grammar (its `use_lemma`
  arguments are translated in the lemma method's context) and executes it; it is chained into
  `ApplyScriptsMacro`, so lemma scripts run together with assertion scripts.
- **Using lemmas:** `use_lemma L(args);` is a proof-script command (`UseLemmaCommand`,
  registered as a script command). It introduces the lemma call as an equality with `intro`,
  applies the lemma's `Contract_axiom_for_*` taclet to add the instantiated postcondition to the
  antecedent, and hides the temporary equality again. A lemma without a contract is still
  verified (default contract) but provides no assumption. JMLtk only accepts `use_lemma` inside
  proof scripts, not as a method-body or contract statement; that remains the supported form.
- **Limits (loud diagnostics):** `\seq_length`-style built-in functions in a lemma's contract are
  not resolved by KeY's JML term translation yet (pre-existing limitation of the contract
  translation, independent of lemmas); equality and ordinary expressions over such parameters
  work.

## Appendix A — how to re-measure

Measured with the standard suite commits/config used for the PR:

```sh
JAVA_HOME=/home/weigl/.gradle/jdks/eclipse_adoptium-21-amd64-linux.2 ./gradlew --offline \
  :key.core:test \
  --tests "de.uka.ilkd.key.rule.merge.*" \
  --tests "de.uka.ilkd.key.scripts.JmlScriptTest" \
  --tests "de.uka.ilkd.key.nparser.Issue3452Test" \
  --tests "KeyJavaPipelineTest" \
  --tests "de.uka.ilkd.key.prover.mt.ScDeterminismTest" \
  --tests "de.uka.ilkd.key.prover.mt.RealProofMtEquivalenceTest" \
  --tests "de.uka.ilkd.key.rule.loop.LoopScopeInvRuleTests" \
  --tests "de.uka.ilkd.key.proof.replay.TestCopyingReplayer" \
  --tests "de.uka.ilkd.key.util.TestEqualsModProofIrrelevancy" \
  --tests "de.uka.ilkd.key.prover.mt.ParallelProverDeterminismTest"
```
