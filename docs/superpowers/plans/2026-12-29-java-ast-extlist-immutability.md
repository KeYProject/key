# ExtList Removal and Java AST Immutability Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Delete `ExtList`, replace Java AST heterogeneous constructors/change lists with typed canonical/copy constructors and typed visitor frames, and enforce AST node immutability.

**Architecture:** Keep the existing hand-written AST hierarchy and visitors. Add typed constructors/copy constructors to AST nodes first, migrate visitors and translation/loader call sites to typed APIs, then remove `ExtList` constructors and the class last. Immutability is enforced with final fields, removed lazy caches, defensive comment-array copies, and a reflection regression test.

**Tech Stack:** Java 21, Gradle, JUnit 5/AssertJ, JSpecify/Checker Framework nullness build, Spotless.

**Spec:** `docs/superpowers/specs/2026-12-28-java-ast-extlist-immutability-design.md`

## Global Constraints

- Work on branch `refactor/java-ast-extlist`; do not push or open a PR.
- KeY is null-marked; annotate new nullable parameters/returns with `@Nullable` from JSpecify.
- Run `./gradlew spotlessApply` on changed files (whole-branch formatting is acceptable) and `./gradlew spotlessCheck` before completion.
- Keep nullness gate valid: `./gradlew -DENABLE_NULLNESS=true compileTestJava`.
- No Lombok dependency in this plan.
- Preserve existing AST equality/hash-code and visitor semantics unless the spec explicitly changes metadata preservation.
- Commit after each task; keep commits focused.

## Review Focus

- **Ambiguous child types**: `Assert` has two `Expression` children (condition, message), `MethodReference`/`New`/`SuperConstructorReference` have optional prefix plus arguments, and declarations mix names/modifiers/members. Tests in Task 3/4 must confirm ordered child results are not swapped or dropped.
- **Multi-result child replacement**: schema-variable and `ProgramTransformer` replacements can produce several statements inside a `StatementBlock`; Task 3 must test that all results remain in order.
- **Position reset**: visitors with `preservesPositionInfo=false` must produce `PositionInfo.UNDEFINED`; Task 3 must test this on a rebuilt node.
- **Metadata/derived invariants**: copy constructors must keep `StatementBlock` attached JML/prefix data, `MethodBodyStatement` resolved-method compatibility, `VariableSpecification` dimensions/type, and `NewArray` dimensions; Task 2 tests these.
- **Mutable array leak**: mutating the array returned by `getComments()` must not change the AST, for both `JavaProgramElement` and `ProgramElementName`; Task 1 tests this.

---

### Task 1: Enforce AST immutability

**Files:**
- Create: `key.core/src/test/java/de/uka/ilkd/key/java/ast/AstImmutabilityTest.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/java/ast/JavaProgramElement.java`, `JavaSourceElement.java`, `PositionInfo.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/java/ast/abstraction/PrimitiveType.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/java/ast/declaration/ArrayDeclaration.java`, `SuperArrayDeclaration.java`, `MethodDeclaration.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/java/ast/statement/MethodBodyStatement.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/logic/ProgramElementName.java`

**Interfaces:**
- Produces: AST node classes under `de.uka.ilkd.key.java.ast` (excluding `KeYJavaType`, `SourceData`), plus `ProgramElementName` and `ProgramTransformer`, have only final instance fields and no public `set...` mutators (except non-mutating `ProgramTransformer.setReferencePrefix` returning `this`).
- Produces: `JavaProgramElement.getComments()` and `ProgramElementName.getComments()` defensively copy arrays; constructors copy incoming comment arrays.
- Produces: `PositionInfo.parentClassURI` final; remove unused `PositionInfo.setParentClassURI` and `JavaSourceElement.setParentClass`.

- [ ] **Step 1: Write failing immutability test**

Create `AstImmutabilityTest` with:
- `@Test void astFieldsAreFinal()`: discover classes from the main classpath directory of package `de.uka.ilkd.key.java.ast` and subpackages; include `ProgramElementName` and `ProgramTransformer`; exclude `KeYJavaType`, `SourceData`, interfaces, enums, annotations, and synthetic classes. For each class assignable to `SourceElement` or `ProgramTransformer`, assert every declared non-static non-synthetic field `Modifier.isFinal(field.getModifiers())`, with failure message naming class and field.
- `@Test void commentsAreDefensivelyCopied()`: create `SingleLineComment`/`Comment` instances, pass an array to `ProgramElementName` and to a concrete `JavaProgramElement` (for example `EmptyStatement(PositionInfo, List<Comment>)` or construct via an existing constructor accepting comments), mutate the input array and the array returned by `getComments()`, and assert the stored comments are unchanged. Use `assertNotSame(input, getComments())` as well.
- `@Test void astHasNoPublicMutators()`: for the same AST classes assert no public non-static method named `set...` returns `void` except `ProgramTransformer.setReferencePrefix` (which returns `this`).

- [ ] **Step 2: Run test and verify failures**

Run: `./gradlew :key.core:test --tests "de.uka.ilkd.key.java.ast.AstImmutabilityTest"`
Expected: FAIL naming `hashCode`, `parentClassURI`, `arrayElementName`, `altNameRepresentation`, `length`, and `method`/comment array behavior.

- [ ] **Step 3: Implement immutability changes**

- `JavaProgramElement`: remove `private int hashCode`; make `hashCode()` compute `computeHashCode()` each call (map `-1` to `1` as before); copy incoming comments and return a clone from `getComments()`.
- `JavaSourceElement`/`PositionInfo`: make `parentClassURI` final initialized to `null` by existing constructors; remove `setParentClassURI` and `setParentClass` (no callers).
- `PrimitiveType`: replace lazy `arrayElementName` field with a final field initialized in the constructor from the same switch (`byte`→`[B`, ..., `\real`→`[R`, default `null`).
- `ArrayDeclaration`: remove `altNameRepresentation` field and compute the value in `getAlternativeNameRepresentation()` each call.
- `SuperArrayDeclaration`: make `length` final.
- `MethodBodyStatement`: make `method` final `@Nullable IProgramMethod`; constructors set it (existing copy constructor preserves it only under the current compatibility check); `resolveMethod(Services)` becomes `private IProgramMethod resolveMethod(Services)` returning the result; `getBody`/`getProgramMethod`/`isStatic` use `method != null ? method : resolveMethod(services)` without assigning.
- `ProgramElementName`: defensive copy incoming `Comment[]` arrays and clone in `getComments()`.
- `MethodDeclaration.getVoidComments()`: return `voidComments.clone()`; copy or null-normalize incoming `voidComments` consistently with existing behavior.

- [ ] **Step 4: Run test and compile**

Run: `./gradlew :key.core:test --tests "de.uka.ilkd.key.java.ast.AstImmutabilityTest"` and `./gradlew :key.core:testClasses`
Expected: PASS and compile.

- [ ] **Step 5: Commit**

```bash
git add key.core/src/test/java/de/uka/ilkd/key/java/ast/AstImmutabilityTest.java key.core/src/main/java/de/uka/ilkd/key/java/ast key.core/src/main/java/de/uka/ilkd/key/logic/ProgramElementName.java
git commit -m "refactor(java): enforce AST immutability"
```

---

### Task 2: Add typed canonical and copy constructors to AST nodes

**Files:**
- Modify: AST classes under `key.core/src/main/java/de/uka/ilkd/key/java/ast/` that have `ExtList` constructors and/or are rebuilt by visitors (at minimum: base classes, `If`, `Then`, `Else`, `Case`, `Catch`, `Ccatch`, `StatementBlock`, `LocalVariableDeclaration`, `ParameterDeclaration`, `VariableSpecification`, `MethodFrame`, `MethodReference`, `ArrayReference`, `New`, `NewArray`, `SuperConstructorReference`, `FieldReference`, `TypeRef`, `ArrayLengthReference`, `ArrayInitializer`, `BinaryOperator`, `UnaryOperator`, `LogicFunctionalOperator`, `BinaryAssignment`, `UnaryAssignment`, `Conditional`, `ParenthesizedExpression`, `PassiveExpression`, `TypeCast`, `ExecutionContext`, `PackageReference`, `PackageSpecification`, `MergePointStatement`, `LoopScopeBlock`, `SynchronizedBlock`, `LabeledStatement`, `Switch`, `Try`, `Throw`, `Return`, `Break`, `Continue`, `Default`, `Finally`, `Exec`, `For`, `While`, `Do`, `EnhancedFor`, `LoopInit`, `ForUpdates`, `Guard`, `MethodBodyStatement`, `JmlAssert`, `ClassInitializer`, `MetaClassReference`, `ThisReference`, `SuperReference`, `ThisConstructorReference`, `ArrayDeclaration`).
- Create: `key.core/src/test/java/de/uka/ilkd/key/java/ast/AstCopyConstructorTest.java`

**Interfaces:**
- Produces canonical constructors: every AST class rebuilt by `CreatingASTVisitor`/loop transforms has an explicit typed constructor taking its fields plus `PositionInfo`/`List<Comment>` (and attached-JML `ImmutableList<TextualJMLConstruct>` where applicable), without `ExtList`.
- Produces copy constructor convention: `X(X source, ...replacement fields...)` copies `PositionInfo`, comments, attached JML, flags/kinds/dimensions/auxiliary state from `source` and recomputes derived fields (`StatementBlock` prefix/inner-most method frame, `MethodFrame` first-active-child/prefix, etc.). Replacement parameters mirror the child/field values currently taken from `ExtList` in visitor actions. Add a `PositionInfo` overload where callers must reset position.
- Produces `ArrayDeclaration` explicit canonical/copy constructor replacing `ArrayDeclaration(ExtList, TypeReference, KeYJavaType)`.

- [ ] **Step 1: Write failing copy-constructor tests**

Create `AstCopyConstructorTest` covering:
- `If`: source with non-null comments/position; copy with new condition/then/else; assert new children returned and same `PositionInfo`/comments.
- `StatementBlock`: copy with new body; assert body replaced, `PositionInfo`/comments/attached JML preserved, and prefix-derived methods still work.
- `New`, `ArrayReference`, `SuperConstructorReference`, `MethodReference`: copy with changed prefix/arguments; assert prefix and all arguments are retained in order (including null prefix where applicable).
- `JmlAssert` and `MethodBodyStatement`: copy preserves non-child fields (`kind`/label/condition/proof; resolved method when name and body source match, otherwise clears it).
- `VariableSpecification`, `NewArray`: copy preserves dimensions/type while replacing initializer/arguments.
Use existing `KeYJavaASTFactory`/simple literal nodes for setup where possible.

- [ ] **Step 2: Run test to verify failure**

Run: `./gradlew :key.core:test --tests "de.uka.ilkd.key.java.ast.AstCopyConstructorTest"`
Expected: FAIL compile, missing copy constructors.

- [ ] **Step 3: Add constructors and copy constructors**

For each class in **Files**, keep existing canonical typed constructor if present; add missing explicit constructor and `X(X source, ...)` copy constructor. Ensure `@Nullable` on nullable child/prefix/initializer parameters. Preserve existing validation (`Objects.requireNonNull`, `Debug.assertTrue`, `checkValidity`) in copy constructors. Keep existing `ExtList` constructors temporarily so the tree keeps compiling.

- [ ] **Step 4: Run tests**

Run: `./gradlew :key.core:test --tests "de.uka.ilkd.key.java.ast.AstCopyConstructorTest"` and `./gradlew :key.core:testClasses`
Expected: PASS and compile.

- [ ] **Step 5: Commit**

```bash
git add key.core/src/main/java/de/uka/ilkd/key/java/ast key.core/src/test/java/de/uka/ilkd/key/java/ast/AstCopyConstructorTest.java
git commit -m "refactor(java): add typed AST copy constructors"
```

---

### Task 3: Replace ExtList change lists in CreatingASTVisitor and direct subclasses

**Files:**
- Create: `key.core/src/main/java/de/uka/ilkd/key/java/visitor/ChangeFrame.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/java/visitor/CreatingASTVisitor.java`, `FieldReplaceVisitor.java`, `ProgramReplaceVisitor.java`, `ProgVarReplaceVisitor.java`, `ProgramElementReplacer.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/java/JavaTools.java`
- Modify: `key.core/src/test/java/de/uka/ilkd/key/java/visitor/TestProgVarReplaceVisitor.java` (add position/multi-result regression tests)

**Interfaces:**
- Produces `public final class ChangeFrame` in `de.uka.ilkd.key.java.visitor` with:
  - `ChangeFrame(ProgramElement original, PositionInfo position)`
  - `ProgramElement original()`, `PositionInfo position()`
  - `void addChild(@Nullable ProgramElement child)`, `void addChildren(ImmutableList<ProgramElement> children)`
  - `List<@Nullable ProgramElement> children()` (ordered, immutable snapshot or live read-only view)
  - `<T extends ProgramElement> T child(int index, Class<T> type)`, `<T extends ProgramElement> @Nullable T optionalChild(int index, Class<T> type)`
  - `boolean isChanged()`, `void markChanged()`, `int childCount()`
- Produces `CreatingASTVisitor` fields/methods: `protected final Deque<ChangeFrame> stack = new ArrayDeque<>()`; `protected void addChild(@Nullable ProgramElement x)`; `protected void addChildren(ImmutableList<ProgramElement> arr)`; `protected void changed()`; `DefaultAction.createNewElement(List<@Nullable ProgramElement> children)`.

- [ ] **Step 1: Add regression tests in TestProgVarReplaceVisitor**

Add tests:
- `replacementPreservesPositionAndComments`: construct an AST node with known `PositionInfo`/comment, run a replacement, assert resulting node keeps position and comment (or `PositionInfo.UNDEFINED` for visitor constructed with `preservesPositionInfo=false`).
- `schemaListReplacementKeepsAllStatements`: use `ProgramReplaceVisitor`/schema-variable instantiation or `ProgramTransformer` returning multiple statements inside a `StatementBlock`; assert all resulting statements remain in order.
- `orderedExpressionsNotSwapped`: replace an `Assert(condition, message)` where condition/message variables map to distinct expressions; assert result condition/message match respective replacements.

- [ ] **Step 2: Run tests to verify baseline/expected behavior**

Run: `./gradlew :key.core:test --tests "de.uka.ilkd.key.java.visitor.TestProgVarReplaceVisitor"`
Expected: new tests pass on current behavior or expose ordering issues to preserve while refactoring.

- [ ] **Step 3: Implement ChangeFrame and migrate direct visitors**

Implement `ChangeFrame` with explicit indexed typed accessors and count/type checks that throw `IllegalStateException` naming expected vs actual child count/type. Rewrite `CreatingASTVisitor.walk` to push `new ChangeFrame(node, node.getPositionInfo())`; rewrite `addChild`/`addChildren`/`changed`/`DefaultAction` to use `ChangeFrame`. Replace each `performActionOnX` `ExtList` extraction with explicit child positions/types and canonical/copy constructors from Task 2. Keep `preservesPositionInfo` behavior by choosing `PositionInfo.UNDEFINED` via copy constructor overload or canonical constructor. Migrate `FieldReplaceVisitor`, `ProgramReplaceVisitor`, `ProgVarReplaceVisitor`, `ProgramElementReplacer`, and the anonymous visitor(s) in `JavaTools` from `new ExtList()`/`stack` to `ChangeFrame`.

- [ ] **Step 4: Run tests**

Run: `./gradlew :key.core:test --tests "de.uka.ilkd.key.java.visitor.*" --tests "de.uka.ilkd.key.java.TestContextStatementBlock"`
Expected: PASS.

- [ ] **Step 5: Commit**

```bash
git add key.core/src/main/java/de/uka/ilkd/key/java/visitor/ChangeFrame.java key.core/src/main/java/de/uka/ilkd/key/java/visitor key.core/src/main/java/de/uka/ilkd/key/java/JavaTools.java key.core/src/test/java/de/uka/ilkd/key/java/visitor/TestProgVarReplaceVisitor.java
git commit -m "refactor(java): use typed change frames in AST visitors"
```

---

### Task 4: Migrate loop and metaconstruct visitors off ExtList

**Files:**
- Modify: `key.core/src/main/java/de/uka/ilkd/key/java/visitor/InnerBreakAndContinueReplacer.java`, `OuterBreakContinueAndReturnReplacer.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/rule/metaconstruct/ForToWhileTransformation.java`, `ReplaceWhileLoop.java`, `WhileInvariantTransformation.java`, `WhileLoopTransformation.java`, `EnhancedForElimination.java`

**Interfaces:**
- Consumes `ChangeFrame` and Task 2 copy constructors/canonical constructors.
- Produces: none of these classes import or reference `ExtList`; `WhileLoopTransformation` uses a local `Deque<ChangeFrame>` or ordered `List<ProgramElement>` frame with the same explicit child indexing.

- [ ] **Step 1: Add loop transformation regression tests**

In `TestProgramMetaConstructs` add/verify a test for a loop with a `for`/`while`/`enhanced for` transformation that preserves statement order and guard/body association (existing tests may cover; add a focused assertion on result `toString()` or child order for `ForToWhileTransformation`/`WhileLoopTransformation` if not already covered). Include an `InnerBreakAndContinueReplacer` case with a labeled break/continue.

- [ ] **Step 2: Run tests before refactor**

Run: `./gradlew :key.core:test --tests "de.uka.ilkd.key.rule.metaconstruct.TestProgramMetaConstructs"`
Expected: PASS (baseline).

- [ ] **Step 3: Migrate visitors**

Replace all `ExtList` stack/list fields/methods with `ChangeFrame` (or `List<ProgramElement>` where the class does not use `CreatingASTVisitor`). Update `DefaultAction` inner classes to `createNewElement(List<@Nullable ProgramElement> children)`. Replace `InternalBreakAndContinueReplacer`/`OuterBreakContinueAndReturnReplacer` custom loop reconstruction with Task 2 copy constructors. In `WhileLoopTransformation` replace `labelList` `ExtList` with `List<Label>`/`ImmutableList<Label>` and all change lists with typed frames. In `EnhancedForElimination` replace `new ExtList()` for `While` with explicit constructor `new While(itGuard, block, null, PositionInfo.UNDEFINED)` or equivalent canonical constructor.

- [ ] **Step 4: Run tests**

Run: `./gradlew :key.core:test --tests "de.uka.ilkd.key.rule.metaconstruct.TestProgramMetaConstructs"`
Expected: PASS.

- [ ] **Step 5: Commit**

```bash
git add key.core/src/main/java/de/uka/ilkd/key/java/visitor/InnerBreakAndContinueReplacer.java key.core/src/main/java/de/uka/ilkd/key/java/visitor/OuterBreakContinueAndReturnReplacer.java key.core/src/main/java/de/uka/ilkd/key/rule/metaconstruct key.core/src/test/java/de/uka/ilkd/key/rule/metaconstruct/TestProgramMetaConstructs.java
git commit -m "refactor(java): remove ExtList from loop and metaconstruct visitors"
```

---

### Task 5: Remove ExtList overloads from KeYJavaASTFactory

**Files:**
- Modify: `key.core/src/main/java/de/uka/ilkd/key/java/KeYJavaASTFactory.java` and all callers discovered by compile errors (including tests/examples using `new ExtList` or ExtList factory overloads such as `RecoderExample.java`, `TestContextStatementBlock.java`, `LoopContractImpl.java` if calling factory).

**Interfaces:**
- Produces: `KeYJavaASTFactory` has only typed factory methods; no `ExtList` import/parameter.
- Consumes: Task 2 typed constructors.

- [ ] **Step 1: Add compile-level regression / update test call sites**

Update `TestContextStatementBlock` and `RecoderExample` to use `List<Statement>`/`ImmutableList<Statement>` and canonical `StatementBlock` constructors instead of `ExtList` (these are existing tests; their compile success is the check). Add/keep factory tests if any exist under `de.uka.ilkd.key.java`.

- [ ] **Step 2: Remove ExtList overloads and migrate callers**

Delete every `public static ...(ExtList ...)` method from `KeYJavaASTFactory`; rewrite internal calls such as `assign(...)`, `new Break(...)` to typed constructors; migrate all callers reported by `./gradlew :key.core:compileJava :key.core:compileTestJava` to explicit typed calls.

- [ ] **Step 3: Compile and run affected tests**

Run: `./gradlew :key.core:testClasses :key.ui:compileJava`
Expected: compile succeeds with no `ExtList` uses in factory/test call sites.

- [ ] **Step 4: Commit**

```bash
git add key.core/src/main/java/de/uka/ilkd/key/java/KeYJavaASTFactory.java key.core/src/test/java/de/uka/ilkd/key/java/RecoderExample.java key.core/src/test/java/de/uka/ilkd/key/java/TestContextStatementBlock.java $(git diff --name-only)
git commit -m "refactor(java): remove ExtList factory overloads"
```

---

### Task 6: Replace ExtList in term translation and remaining helpers

**Files:**
- Modify: `key.core/src/main/java/de/uka/ilkd/key/logic/ProgramInLogic.java`, `op/ProgramMethod.java`, `op/ProgramVariable.java`, `sort/ProgramSVSort.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/ldt/AbstractLDT.java`, `JavaDLTheory.java`, `BooleanLDT.java`, `CharListLDT.java`, `DoubleLDT.java`, `FloatLDT.java`, `FreeLDT.java`, `HeapLDT.java`, `IntegerLDT.java`, `LocSetLDT.java`, `MapLDT.java`, `PSeqLDT.java`, `PermissionLDT.java`, `RealLDT.java`, `SeqLDT.java`, `SetLDT.java`, `SortLDT.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/java/TypeConverter.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/java/loader/JP2KeYTypeConverter.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/speclang/LoopContractImpl.java`
- Test: `key.core/src/test/java/de/uka/ilkd/key/ldt/RealLDTTest.java` and existing TypeConverter/Java/loader tests.

**Interfaces:**
- Produces: `ProgramInLogic.convertToProgram(JTerm t, ImmutableList<Expression> children)`
- Produces: `AbstractLDT.translateTerm(JTerm t, ImmutableList<Expression> children, Services services)` (use `@Nullable ImmutableList<Expression>` only if literal paths need null; otherwise pass empty `ImmutableList.of()`) across all LDT overrides.
- Produces: `ProgramSVSort.getSVWithSort(List<? extends ProgramElement> l, Class<?> alternative)` (no ExtList).
- Produces: `JP2KeYTypeConverter` accumulates `ImmutableList<ProgramElement>`/typed member lists; `LoopContractImpl` uses `List<Statement>`/`ImmutableList<Statement>` and explicit `StatementBlock` constructors.

- [ ] **Step 1: Update RealLDTTest and add type-conversion regression**

Update `RealLDTTest` to call `translateTerm(term, ImmutableList.of(), services)`. Ensure existing TypeConverter tests cover literal/operator/cast conversions; add a focused assertion if missing that `TypeConverter.convertToProgramElement` converts a binary operator with two subexpressions in left/right order.

- [ ] **Step 2: Change interfaces and implementations**

Change `ProgramInLogic` and all LDT method signatures; replace `children.removeFirst()`/`children.get(...)` with index reads from `ImmutableList<Expression>` (no mutation). In `TypeConverter`, collect children in an `ArrayList<Expression>`, convert to `ImmutableList.fromList`, pass to `convertToProgram`/`translateTerm`, and for `translateJavaCast` build `new TypeCast(ImmutableList.of(children..., new TypeRef(kjt)))`/equivalent canonical constructor then wrap in `ParenthesizedExpression`. In `ProgramMethod.convertToProgram` take prefix/args from the immutable list explicitly. In `ProgramVariable.convertToProgram` ignore the typed children list. In `HeapLDT.translateTerm` read the three child expressions by index and cast explicitly. Migrate `JP2KeYTypeConverter` members to `List<ProgramElement>`/`ImmutableList<MemberDeclaration>` and construct `ArrayDeclaration` via its new canonical constructor; migrate `LoopContractImpl` statement lists to `List<Statement>` + `StatementBlock` constructors.

- [ ] **Step 3: Run tests**

Run: `./gradlew :key.core:test --tests "de.uka.ilkd.key.ldt.RealLDTTest" --tests "de.uka.ilkd.key.java.TypeConverterTest" --tests "de.uka.ilkd.key.java.TestJavaInfo" --tests "de.uka.ilkd.key.java.TestPositions"`
Expected: PASS.

- [ ] **Step 4: Commit**

```bash
git add key.core/src/main/java/de/uka/ilkd/key/logic/ProgramInLogic.java key.core/src/main/java/de/uka/ilkd/key/logic/op/ProgramMethod.java key.core/src/main/java/de/uka/ilkd/key/logic/op/ProgramVariable.java key.core/src/main/java/de/uka/ilkd/key/logic/sort/ProgramSVSort.java key.core/src/main/java/de/uka/ilkd/key/ldt key.core/src/main/java/de/uka/ilkd/key/java/TypeConverter.java key.core/src/main/java/de/uka/ilkd/key/java/loader/JP2KeYTypeConverter.java key.core/src/main/java/de/uka/ilkd/key/speclang/LoopContractImpl.java key.core/src/test/java/de/uka/ilkd/key/ldt/RealLDTTest.java
git commit -m "refactor(java): use typed child lists in term translation"
```

---

### Task 7: Remove ExtList constructors from base, declaration, and statement AST classes

**Files:**
- Modify: all files under `key.core/src/main/java/de/uka/ilkd/key/java/ast/` root, `declaration/`, `statement/`, `declaration` subpackages that still have `ExtList` constructors/imports (including `JavaSourceElement`, `JavaProgramElement`, `JavaNonTerminalProgramElement`, `StatementBlock`, `CompilationUnit`, `Import`, `PackageSpecification`, `CCatch*`, etc.).
- Modify: any remaining callers reported by compile errors in these packages.

**Interfaces:**
- Consumes Tasks 2, 3, 4, 5, 6.
- Produces: no `ExtList` reference in `de.uka.ilkd.key.java.ast` root/`declaration`/`statement`; base classes expose only explicit metadata constructors (`PositionInfo`, comments/spec lists) instead of `ExtList`.

- [ ] **Step 1: Remove ExtList constructors and imports**

Delete all `(ExtList ...)` constructors and `import org.key_project.util.ExtList` from base/declaration/statement classes; replace internal `children.get(Class)`/`children.collect(Class)` logic with constructor field assignments or typed canonical/copy constructors. Keep validation/calculations (e.g. `StatementBlock` `ProgramPrefixUtil.computeEssentials`, `MethodFrame` invariants, `EnhancedFor`/`LoopStatement` attached JML) intact. Update remaining callers to Task 2 constructors.

- [ ] **Step 2: Compile and run AST/statement tests**

Run: `./gradlew :key.core:testClasses :key.core:test --tests "de.uka.ilkd.key.java.*"`
Expected: compile succeeds; tests pass.

- [ ] **Step 3: Commit**

```bash
git add key.core/src/main/java/de/uka/ilkd/key/java/ast key.core/src/main/java/de/uka/ilkd/key/java/ast/declaration key.core/src/main/java/de/uka/ilkd/key/java/ast/statement
git commit -m "refactor(java): remove ExtList from declaration and statement AST"
```

---

### Task 8: Remove ExtList from remaining AST classes and delete ExtList

**Files:**
- Modify: remaining AST classes under `key.core/src/main/java/de/uka/ilkd/key/java/ast/expression/`, `reference/`, `ccatch/`, `abstraction/`, `annotation/` and any remaining root files with `ExtList`.
- Delete: `key.util/src/main/java/org/key_project/util/ExtList.java`
- Modify: `key.util/src/test/java/org/key_project/util/testcase/collection/TestLeftistHeapOfInteger.java` (remove/update ExtList import if present) and any remaining references found by `grep -R "ExtList" --include='*.java' key.* keyext.*`.

**Interfaces:**
- Produces: `org.key_project.util.ExtList` no longer exists; no source file imports/references it; all AST constructors take explicit typed values/copy constructors.

- [ ] **Step 1: Remove remaining ExtList references**

Delete every remaining `ExtList` constructor/import/use in `ast/expression`, `ast/reference`, `ast/ccatch`, `ast/abstraction`, `ast/annotation`, and any remaining AST/root/test files. Replace expression/reference constructors with typed canonical/copy constructors (e.g. `Operator(ImmutableList<Expression>)`, `MethodReference(...)`, `TypeRef(...)`, `ArrayReference(...)`, `PackageReference(...)`). Update `LoopStatement`/`LoopInit`/`ForUpdates`/`Guard` attached-JML constructors to pass typed lists directly.

- [ ] **Step 2: Delete ExtList class and run repo-wide check**

Delete `ExtList.java`; run `grep -R "ExtList" --include='*.java' key.* keyext.* scripts` (excluding build directories) and ensure no matches.

- [ ] **Step 3: Run tests and checks**

Run:
`./gradlew :key.util:test :key.core:testClasses :key.core:test --tests "de.uka.ilkd.key.java.*" --tests "de.uka.ilkd.key.rule.metaconstruct.TestProgramMetaConstructs" --tests "de.uka.ilkd.key.ldt.RealLDTTest"`
Expected: PASS and no ExtList references.

- [ ] **Step 4: Commit**

```bash
git add key.core/src/main/java/de/uka/ilkd/key/java/ast key.util/src/main/java/org/key_project/util/ExtList.java key.util/src/test key.core/src/test
git commit -m "refactor(java): delete ExtList and migrate remaining AST users"
```

---

### Task 9: Final verification and cleanup

**Files:** no new files unless formatting fixes are needed.

- [ ] **Step 1: Run focused regression suite**

Run:
`./gradlew :key.core:test --tests "de.uka.ilkd.key.java.ast.AstImmutabilityTest" --tests "de.uka.ilkd.key.java.ast.AstCopyConstructorTest" --tests "de.uka.ilkd.key.java.visitor.TestProgVarReplaceVisitor" --tests "de.uka.ilkd.key.rule.metaconstruct.TestProgramMetaConstructs" --tests "de.uka.ilkd.key.ldt.RealLDTTest" --tests "de.uka.ilkd.key.java.TestContextStatementBlock"`
Expected: PASS.

- [ ] **Step 2: Run full compile, format, and nullness gates**

Run:
`./gradlew testClasses`
`./gradlew spotlessApply`
`./gradlew spotlessCheck`
`./gradlew -DENABLE_NULLNESS=true compileTestJava`
Expected: all succeed.

- [ ] **Step 3: Grep guard**

Run: `grep -R "ExtList" --include='*.java' --exclude-dir=build --exclude-dir=.gradle .`
Expected: no matches (except no matches at all; design doc mentions ExtList only in prose outside java).

- [ ] **Step 4: Commit any formatting/cleanup changes**

```bash
git add -A
git commit -m "chore(java): finalize ExtList removal and AST immutability"
```
