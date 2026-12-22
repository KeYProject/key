# Ghost Labels and `\old(label, expr)` Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Add JML ghost label statements (`//@ label_name:`) and `\old(label_name, expr)` snapshots of heap and local variables.

**Architecture:** Parse the label into a dedicated Java AST statement (`GhostLabelStatement`). During JML setup, create fresh ghost snapshot variables for heaps and visible locals/parameters and register a per-label mapping. A built-in rule applies a parallel snapshot update when symbolic execution reaches the label. `\old(label, expr)` translates `expr` normally and substitutes the snapshotted variables.

**Tech Stack:** Java 21, ANTLR JML grammar, JavaParser JML front end, KeY JavaDL AST/visitors, JUnit 5.

**Spec:** `docs/superpowers/specs/2026-12-22-ghost-label-old-design.md`

## Global Constraints

- Work in the new worktree `/home/local/weigl/oc-trees/ghost-label` on branch `weigl/ghost-label-old`, based on `origin/pr-4132`.
- Remove the two-argument `\at(expr, heap)` construct.
- Use slf4j/LOGGER where logging is needed; document public classes/methods.
- Format check: `./gradlew spotlessCheck`; tests run via `./gradlew :key.core:test --tests "<pattern>"`.

## Review Focus

- Duplicate ghost label names in one method must be rejected during specification loading.
- `\old(label, expr)` referencing an unknown label must be rejected with a translation error.
- Local variables and parameters must be snapshotted, not only the heap.
- A ghost label statement must be transparent for symbolic execution (auto mode must apply its rule and continue).
- Variable renaming/collection for method body expansion must keep snapshot mappings consistent.

---

### Task 1: Parse ghost labels into a Java AST node

**Files:**
- Modify: `key.core/src/main/antlr4/JmlParser.g4`
- Create: `key.core/src/main/java/de/uka/ilkd/key/speclang/jml/pretranslation/TextualJMLLabelStatement.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/speclang/njml/TextualTranslator.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/java/transformations/pipeline/JMLTransformer.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/java/transformations/MarkerStatementHelper.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/java/loader/JP2KeYConverter.java`
- Create: `key.core/src/main/java/de/uka/ilkd/key/java/ast/statement/GhostLabelStatement.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/java/visitor/Visitor.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/java/visitor/JavaASTVisitor.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/java/visitor/CreatingASTVisitor.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/pp/PrettyPrinter.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/java/SpecialJavaPrinter.java`

**Interfaces:**
- Produces: `GhostLabelStatement` with `GhostLabelStatement(String label, PositionInfo positionInfo)`, `GhostLabelStatement(GhostLabelStatement copyFrom)`, `String getLabel()`.
- Produces: `TextualJMLLabelStatement` with `String getLabel()`.
- Produces: JML context `Label_statementContext` with `IDENT()` and `COLON()`.

- [ ] **Step 1: Add grammar rule**

Add `label_statement: IDENT COLON;` to `methodlevel_element` and a grammar alternative in JmlParser.g4. Keep the rule out of `classlevel_element`.

- [ ] **Step 2: Add textual construct and visitor**

Create `TextualJMLLabelStatement extends TextualJMLConstruct` storing the label string and parser location. In `TextualTranslator`, override `visitLabel_statement` to add `new TextualJMLLabelStatement(ctx)` via `finishConstruct`.

- [ ] **Step 3: Add marker, AST node, conversion, and visitors**

In `JMLTransformer.transformMethodLevelCommentsAt`, handle `TextualJMLLabelStatement` by creating a `JmlExpressionStmt` (kind `SET`, boolean literal true) tagged with a new `MarkerStatementHelper.KEY_GHOST_LABEL` data key. In `JP2KeYConverter.visit(JmlExpressionStmt)`, check `KEY_GHOST_LABEL` first and return `new GhostLabelStatement(label, pi)`. Add class-level rejection message in JMLTransformer's class-level switch for `TextualJMLLabelStatement`.

Create `GhostLabelStatement extends JavaStatement` with no children, identity hash/equals like `SetStatement`, label accessor, copy constructor, and `visit` calling `performActionOnGhostLabelStatement`. Add the visitor method to `Visitor`; implement `doDefaultAction` in `JavaASTVisitor`, copy in `CreatingASTVisitor`, print `//@ label:` in `PrettyPrinter`, and parser printing in `SpecialJavaPrinter`.

- [ ] **Step 4: Add loading test**

Add `key.core/src/test/java/de/uka/ilkd/key/speclang/njml/GhostLabelTest.java` with a test loading `testcase/ghostlabel/structure/Structure.java` and asserting the method body contains a `GhostLabelStatement` with label `mark` (use `JavaASTCollector`). Add the resource file with a method containing `//@ mark:` and a trivial true contract.

- [ ] **Step 5: Run test**

Run: `./gradlew :key.core:test --tests "de.uka.ilkd.key.speclang.njml.GhostLabelTest"`
Expected: PASS (compile succeeds and AST contains `GhostLabelStatement`).

- [ ] **Step 6: Commit**

```bash
git add key.core/src/main/antlr4/JmlParser.g4 key.core/src/main/java/de/uka/ilkd/key/speclang/jml/pretranslation/TextualJMLLabelStatement.java key.core/src/main/java/de/uka/ilkd/key/speclang/njml/TextualTranslator.java key.core/src/main/java/de/uka/ilkd/key/java/transformations/pipeline/JMLTransformer.java key.core/src/main/java/de/uka/ilkd/key/java/transformations/MarkerStatementHelper.java key.core/src/main/java/de/uka/ilkd/key/java/loader/JP2KeYConverter.java key.core/src/main/java/de/uka/ilkd/key/java/ast/statement/GhostLabelStatement.java key.core/src/main/java/de/uka/ilkd/key/java/visitor/Visitor.java key.core/src/main/java/de/uka/ilkd/key/java/visitor/JavaASTVisitor.java key.core/src/main/java/de/uka/ilkd/key/java/visitor/CreatingASTVisitor.java key.core/src/main/java/de/uka/ilkd/key/pp/PrettyPrinter.java key.core/src/main/java/de/uka/ilkd/key/java/SpecialJavaPrinter.java key.core/src/test/java/de/uka/ilkd/key/speclang/njml/GhostLabelTest.java key.core/src/test/resources/testcase/ghostlabel/structure/Structure.java
git commit -m "feat(jml): parse ghost label statements"
```

---

### Task 2: Snapshot state at ghost labels with a built-in rule

**Files:**
- Create: `key.core/src/main/java/de/uka/ilkd/key/speclang/GhostLabelSpec.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/proof/mgt/SpecificationRepository.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/speclang/jml/translation/JMLSpecFactory.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/speclang/SLEnvInput.java`
- Create: `key.core/src/main/java/de/uka/ilkd/key/rule/GhostLabelRule.java`
- Create: `key.core/src/main/java/de/uka/ilkd/key/rule/GhostLabelBuiltInRuleApp.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/proof/init/JavaProfile.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/macros/SymbolicExecutionOnlyMacro.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/java/visitor/ProgramVariableCollector.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/java/visitor/ProgVarReplaceVisitor.java`

**Interfaces:**
- Consumes: `GhostLabelStatement` from Task 1.
- Produces: `GhostLabelSpec(String label, Map<LocationVariable, LocationVariable> snapshots)`.
- Produces: `SpecificationRepository.addGhostLabelSpec(GhostLabelStatement, GhostLabelSpec)`, `getGhostLabelSpec(Statement)`, `getGhostLabels(IProgramMethod)`.
- Produces: `JMLSpecFactory.translateGhostLabel(GhostLabelStatement, IProgramMethod)`.
- Produces: `GhostLabelRule.INSTANCE` built-in rule and `GhostLabelBuiltInRuleApp`.

- [ ] **Step 1: Add specification storage and snapshot translation**

Add `GhostLabelSpec` record holding label and immutable original->snapshot map. In `SpecificationRepository`, add synchronized identity map statement->spec and synchronized map `IProgramMethod -> Map<String,GhostLabelSpec>` with getter/adder methods.

In `JMLSpecFactory`, implement `translateGhostLabel(GhostLabelStatement stmt, IProgramMethod pm)`: reject duplicate label names in the method; collect all heaps (`HeapLDT.getAllHeaps()`), `pm.collectParameters()`, and `collectLocalVariablesVisibleTo(stmt, pm)`; create fresh ghost `LocationVariable` snapshots with unique names registered in `services.getNamespaces().programVariables()`; store the resulting `GhostLabelSpec` for statement and method/label.

In `SLEnvInput.createSpecs`, before method/constructor spec extraction and loop contracts, walk each method body and call `translateGhostLabel` for every `GhostLabelStatement` (do this for constructors too). This ensures label maps exist before translating contracts/assertions.

- [ ] **Step 2: Add built-in rule**

Implement `GhostLabelRule` analogous to `SetStatementRule`: applicable when active statement is `GhostLabelStatement`; in `apply` fetch spec, build `tb.parallel(...)` of `tb.elementary(tb.var(snapshot), tb.var(original))` updates, remove active statement, and apply the snapshot update to the remaining modality term. Register `GhostLabelRule.INSTANCE` in `JavaProfile` and include it in `SymbolicExecutionOnlyMacro`'s allowed built-in rules. Add `GhostLabelBuiltInRuleApp`.

Add visitor handling in `ProgramVariableCollector` (collect snapshot keys/values) and `ProgVarReplaceVisitor` (clone statement, rename mapping keys/values and ensure snapshot vars get fresh copies under `replaceAllByNew`, register cloned spec).

- [ ] **Step 3: Add transparency/duplicate tests**

Extend `GhostLabelTest`:
- load and prove `testcase/ghostlabel/transparent/Transparent.java` where a method contains `//@ mark:` between assignments and a postcondition on the final value; assert proof closes (verifies the rule runs in auto mode).
- load `testcase/ghostlabel/duplicate/Duplicate.java` with two `//@ dup:` labels; assert `ProblemLoaderException` is thrown.

- [ ] **Step 4: Run tests**

Run: `./gradlew :key.core:test --tests "de.uka.ilkd.key.speclang.njml.GhostLabelTest"`
Expected: PASS.

- [ ] **Step 5: Commit**

```bash
git add key.core/src/main/java/de/uka/ilkd/key/speclang/GhostLabelSpec.java key.core/src/main/java/de/uka/ilkd/key/proof/mgt/SpecificationRepository.java key.core/src/main/java/de/uka/ilkd/key/speclang/jml/translation/JMLSpecFactory.java key.core/src/main/java/de/uka/ilkd/key/speclang/SLEnvInput.java key.core/src/main/java/de/uka/ilkd/key/rule/GhostLabelRule.java key.core/src/main/java/de/uka/ilkd/key/rule/GhostLabelBuiltInRuleApp.java key.core/src/main/java/de/uka/ilkd/key/proof/init/JavaProfile.java key.core/src/main/java/de/uka/ilkd/key/macros/SymbolicExecutionOnlyMacro.java key.core/src/main/java/de/uka/ilkd/key/java/visitor/ProgramVariableCollector.java key.core/src/main/java/de/uka/ilkd/key/java/visitor/ProgVarReplaceVisitor.java key.core/src/test/java/de/uka/ilkd/key/speclang/njml/GhostLabelTest.java key.core/src/test/resources/testcase/ghostlabel/transparent/Transparent.java key.core/src/test/resources/testcase/ghostlabel/duplicate/Duplicate.java
git commit -m "feat(jml): snapshot state at ghost labels"
```

---

### Task 3: Translate `\old(label, expr)` using label snapshots

**Files:**
- Modify: `key.core/src/main/antlr4/JmlParser.g4`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/speclang/jml/translation/Context.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/speclang/njml/JmlIO.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/speclang/njml/Translator.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/speclang/jml/translation/JMLSpecFactory.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/java/SpecialJavaPrinter.java`

**Interfaces:**
- Consumes: `GhostLabelSpec` and `SpecificationRepository.getGhostLabels(IProgramMethod)` from Task 2.
- Produces: `Context` carries `Map<String, GhostLabelSpec> ghostLabels` with `withGhostLabels(...)`; `JmlIO.ghostLabels(...)`; `Translator` uses it in `visitOldexpression`.

- [ ] **Step 1: Change `\old` grammar and printer**

Change `oldexpression` to:
`oldexpression: (PRE LPAREN expression RPAREN | OLD LPAREN (label=IDENT COMMA)? expression RPAREN);`
Update `SpecialJavaPrinter.visitOldexpression` to print `\old(label, expr)` when label is present.

- [ ] **Step 2: Plumb label snapshots through translation**

Add `Map<String, GhostLabelSpec> ghostLabels` to `Context` record with default empty map, preserving it in `orWithSpecMathMode` and a `withGhostLabels` method. Add field/builder to `JmlIO` and pass to `Translator` constructor. In `JMLSpecFactory`, create helper contexts carrying `services.getSpecificationRepository().getGhostLabels(pm)` and use them for method contracts, loop invariants/contracts, block contracts, merge contracts, `translateJmlAssertCondition`, and `translateSetStatement`.

In `Translator.visitOldexpression`: if `ctx.label != null`, look up label in `ghostLabels`; raise error for unknown label; translate expression and replace snapshotted variable terms with `tb.var(snapshot)` using `OpReplacer`. If no label, keep existing `convertToOld` behavior (and do not warn for the removed old optional trailing label).

- [ ] **Step 3: Add heap/local/parameter/unknown tests**

Extend `GhostLabelTest`:
- `testcase/ghostlabel/heap/HeapLabel.java`: label between `x = 1;` and `x = 2;`, contract `ensures \old(mid, this.x) == 1 && this.x == 2;`; assert proof closes.
- `testcase/ghostlabel/local/LocalLabel.java`: `int y = 0; //@ mark: y = 10; //@ assert \old(mark, y) == 0 && y == 10;`; assert proof closes.
- `testcase/ghostlabel/parameter/ParameterLabel.java`: `requires p == 0; //@ mark: p = 5; ensures \old(mark, p) == 0 && p == 5;`; assert proof closes.
- `testcase/ghostlabel/unknown/UnknownLabel.java`: contract uses `\old(missing, this.x)`; assert `ProblemLoaderException`.

- [ ] **Step 4: Run tests**

Run: `./gradlew :key.core:test --tests "de.uka.ilkd.key.speclang.njml.GhostLabelTest" --tests "de.uka.ilkd.key.speclang.njml.DroppedJmlFeaturesTest"`
Expected: PASS.

- [ ] **Step 5: Commit**

```bash
git add key.core/src/main/antlr4/JmlParser.g4 key.core/src/main/java/de/uka/ilkd/key/speclang/jml/translation/Context.java key.core/src/main/java/de/uka/ilkd/key/speclang/njml/JmlIO.java key.core/src/main/java/de/uka/ilkd/key/speclang/njml/Translator.java key.core/src/main/java/de/uka/ilkd/key/speclang/jml/translation/JMLSpecFactory.java key.core/src/main/java/de/uka/ilkd/key/java/SpecialJavaPrinter.java key.core/src/test/java/de/uka/ilkd/key/speclang/njml/GhostLabelTest.java key.core/src/test/resources/testcase/ghostlabel/heap/HeapLabel.java key.core/src/test/resources/testcase/ghostlabel/local/LocalLabel.java key.core/src/test/resources/testcase/ghostlabel/parameter/ParameterLabel.java key.core/src/test/resources/testcase/ghostlabel/unknown/UnknownLabel.java
git commit -m "feat(jml): evaluate \\old with ghost label snapshots"
```

---

### Task 4: Client use, formatting, and regression verification

**Files:**
- Modify: `key.core/src/test/java/de/uka/ilkd/key/speclang/njml/GhostLabelTest.java`
- Create: `key.core/src/test/resources/testcase/ghostlabel/client/Client.java`

**Interfaces:**
- Consumes: all previous tasks.

- [ ] **Step 1: Add client/inlining test**

Create `Client.java` with a callee method containing a ghost label and a simple contract, and a caller method whose contract is proved by calling it (exercise body expansion/contract use and program-variable handling). Assert both contracts prove.

- [ ] **Step 2: Run broader tests and formatting**

Run: `./gradlew :key.core:test --tests "de.uka.ilkd.key.speclang.njml.*"` and `./gradlew spotlessCheck`.
Expected: PASS/format clean.

- [ ] **Step 3: Commit**

```bash
git add key.core/src/test/java/de/uka/ilkd/key/speclang/njml/GhostLabelTest.java key.core/src/test/resources/testcase/ghostlabel/client/Client.java
git commit -m "test(jml): cover ghost labels in client proofs"
```
