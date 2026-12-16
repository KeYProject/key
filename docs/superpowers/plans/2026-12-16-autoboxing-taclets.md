# Lazy Autoboxing Taclets Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Remove the eager `AutoboxingTransformer` from the Java pipeline and implement lazy JavaDL taclets (backed by small Java-type-aware variable conditions) that pass all active autoboxing proof and semantics tests.

**Architecture:** Source programs keep implicit boxing/unboxing conversions after `JP2KeYConverter`; a new `autoboxing.key` rule file rewrites conversions only when the active program construct is symbolically executed. Reusable variable conditions expose `KeYJavaType`-level boxing/unboxing/promotion checks and bind wrapper/primitive types for taclet replacements; a dedicated `autoboxing` heuristic keeps conversion rules ahead of generic assignment/attribute/operator rules. Method/constructor overload resolution becomes boxing-aware without eagerly rewriting arguments.

**Tech Stack:** Java 21, Gradle, KeY JavaDL taclets (`.key`), JavaParser-based Java model in `key.core`.

**Spec:** `docs/superpowers/specs/2026-12-16-autoboxing-taclets-design.md` (and background in `docs/autoboxing-knowledge-base.md`)

## Global Constraints

- Base branch: `weigl/autoboxing-taclets`; new PR targets `weigl/autoboxing` (PR #4056's branch).
- Keep `AutoboxingProofTest`, `AutoboxingSemanticsTest` (all cases active), and `AutoboxingWrapperModelTest`; convert/delete only the eager AST-rewrite `AutoboxingTransformerTest`.
- Preserve PR #4056's `JavaRedux` wrapper models and independent `TypeConverter`/`JP2KeYConverter`/`Conditional`/`FloatLiteral` fixes.
- Generated wrapper names in replacements are fully qualified (e.g. `java.lang.Integer`).
- Do not fire conversion rules for already-compatible primitive/reference expressions, and do not change illegal Java conversions into accepted ones.
- Formatting: run `./gradlew spotlessApply` on touched files/branch; no sysout/syserr logging (use `LOGGER`).
- Until Task 11, corpus tests outside a task's stated scope may still fail; each task verifies its own listed tests.

## Review Focus

- A conversion rule matching a compatible primitive expression, causing an infinite rewrite loop or altering existing proof shapes — test no-conversion cases in Task 5/6.
- Unboxing a `null` wrapper silently succeeding or losing the NPE branch — test null-unboxing split in Task 2 and keep `null-int` in Task 11.
- Illegal conversions (`Long l = 1`, `byte b = Integer.valueOf(1)`) being accepted by taclet firing — test invalid conversions in Task 10.
- Side-effecting targets in compound assignment/increment/array store evaluated twice or producing an illegal statement expression — test array-element/for-update increments in Task 7.
- Generic assignment/field/operator rules beating conversion rules and building an ill-sorted term, or boxing-aware overload resolution choosing the wrong method — test priority and overload cases in Task 2/Task 4.

---

### Task 1: Java-type autoboxing utility

**Files:**
- Create: `key.core/src/main/java/de/uka/ilkd/key/java/AutoboxingTypeUtils.java`
- Test: `key.core/src/test/java/de/uka/ilkd/key/java/AutoboxingTypeUtilsTest.java`

**Interfaces:**
- Consumes: `de.uka.ilkd.key.java.JavaInfo`, `KeYJavaType`, `PrimitiveType`, `Expression`, `Services`.
- Produces:
  - `public static @Nullable KeYJavaType wrapperFor(PrimitiveType primitive, JavaInfo javaInfo)`
  - `public static @Nullable PrimitiveType primitiveFor(KeYJavaType wrapper, JavaInfo javaInfo)`
  - `public static boolean isPrimitiveWidening(PrimitiveType from, PrimitiveType to)`
  - `public static @Nullable KeYJavaType boxingWrapper(KeYJavaType source, KeYJavaType target, JavaInfo javaInfo)`
  - `public static boolean isUnboxingConversion(KeYJavaType source, KeYJavaType target, JavaInfo javaInfo)`
  - `public static @Nullable PrimitiveType numericPromotion(PrimitiveType left, PrimitiveType right)`
  - `public static boolean isValidBoxingTarget(Expression source, KeYJavaType target, Services services)` (includes JLS 5.2 constant narrowing for `Byte`/`Short`/`Character`)

- [ ] **Step 1: Write failing unit tests** in `AutoboxingTypeUtilsTest` using a small `Services` setup patterned on `KeyJavaPipelineTest` (`new Services(JavaProfile.getDefaultProfile())`, `activateJava`, `parseSpecialClasses`). Assert:
  - `Integer` wrapper/primitive mapping for all 8 wrappers.
  - `boxingWrapper(int, Integer)` = `Integer`; `boxingWrapper(int, Object/Number)` = `Integer`; `boxingWrapper(int, Long)` = null.
  - `isUnboxingConversion(Integer, int/long/float/double)` true, `isUnboxingConversion(Integer, byte/short/char/boolean)` false; boolean wrapper only to boolean.
  - `isPrimitiveWidening(byte, short)` true, `(long, int)` false, identity true.
  - `numericPromotion(int, long)` = long, `(char, char)` = int, `(boolean, boolean)` = null.
  - `isValidBoxingTarget` accepts `Byte b = 1`, `Character c = 65`, rejects `Byte b = 128`, `Byte b = 1L`, `Long l = 1`.
- [ ] **Step 2: Run test to verify it fails** — `./gradlew :key.core:test --tests "de.uka.ilkd.key.java.AutoboxingTypeUtilsTest"`. Expected: compilation/test failure because utility is missing.
- [ ] **Step 3: Implement `AutoboxingTypeUtils`** with the exact signatures above. Delegate constant evaluation/range checks to `services.getConstantExpressionEvaluator()` and `TypeConverter.isImplicitNarrowing` where appropriate; keep wrapper names fully qualified via `javaInfo.getKeYJavaType("java.lang.Integer")` etc.
- [ ] **Step 4: Run test to verify it passes** — same command. Expected: PASS.
- [ ] **Step 5: Commit** — `git add key.core/src/main/java/de/uka/ilkd/key/java/AutoboxingTypeUtils.java key.core/src/test/java/de/uka/ilkd/key/java/AutoboxingTypeUtilsTest.java && git commit -m "feat(java): add autoboxing type conversion utility"`.

---

### Task 2: Variable conditions, assignment taclets, pipeline removal

**Files:**
- Create: `key.core/src/main/java/de/uka/ilkd/key/rule/conditions/BoxingConversionCondition.java`
- Create: `key.core/src/main/java/de/uka/ilkd/key/rule/conditions/UnboxingConversionCondition.java`
- Create: `key.core/src/main/resources/de/uka/ilkd/key/proof/rules/autoboxing.key`
- Create: `key.core/src/test/java/de/uka/ilkd/key/java/AutoboxingTacletTest.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/nparser/varexp/TacletBuilderManipulators.java`
- Modify: `key.core/src/main/resources/de/uka/ilkd/key/proof/rules/standardRules.key`
- Modify: `key.core/src/main/resources/de/uka/ilkd/key/proof/rules/ruleSetsDeclarations.key`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/strategy/SymExCost.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/strategy/SymExStrategy.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/proof/NodeInfo.java`
- Modify: `key.core/src/main/resources/de/uka/ilkd/key/macros/SymbolicExecutionOnlyMacro.admittedRuleSets.txt`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/java/transformations/KeYJavaPipeline.java` (remove `AutoboxingTransformer` step)
- Delete: `key.core/src/main/java/de/uka/ilkd/key/java/transformations/pipeline/{AutoboxingTransformer,AutoboxingRewriter,WrapperType}.java`
- Delete: `key.core/src/test/java/de/uka/ilkd/key/java/transformations/pipeline/AutoboxingTransformerTest.java`
- Delete/Rename: pipeline expected golden dirs under `key.core/pipelineTests/{simple,records,innerclass}/expected/` (drop `07_AutoboxingTransformer`, shift `08_`..`20_` down to `07_`..`19_`).

**Interfaces:**
- Consumes: `AutoboxingTypeUtils` from Task 1; `SVInstantiations`, `KeYJavaASTFactory.typeRef`, `SchemaVariable`.
- Produces:
  - Taclet conditions registered as `\boxingConversion(#source, #target, #wrapperType, #primitiveType)` and `\unboxingConversion(#source, #target, #primitiveType)` via `TacletBuilderManipulators`. Conditions accept expression/variable/field/type schema-var instantiations and bind `\program Type #wrapperType` / `\program PrimitiveType #primitiveType` (matching existing instantiation is accepted).
  - Rule set name `autoboxing`, cost constant `SymExCost.AUTOBOXING = PROGRAM_STEP - 10`, bound in `SymExStrategy.setupCostComputationF` to `longConst(AUTOBOXING)`.
  - `autoboxing.key` with schema variables (`#allmodal`, `#se`, `#nse`, `#v`, `#lhs`, `#t`, `#post`) and assignment rules:
    - `autoboxing_assignment_unbox`: `#v = #se` primitive target / wrapper source -> `#v = (#pt) #se.value` (via unboxing condition).
    - `autoboxing_assignment_box`: `#v = #se` wrapper/reference target / primitive source -> `#v = (#wt).valueOf((#pt) #se)` (via boxing condition; concrete syntax finalized as `#wt.valueOf(...)` or equivalent TypeRef receiver).
    - `autoboxing_static_assignment_unbox/box` for static `Variable` LHS if the generic `#v` rule does not cover it.
    - All with `\heuristics(autoboxing)`.

- [ ] **Step 1: Add infrastructure first** (small, checkable steps): register the two conditions, create `autoboxing.key` with only schema vars and a `\rules(programRules:Java) { }` section, include it from `standardRules.key`, add `autoboxing` rule set/cost/NodeInfo/macro admission. Run `./gradlew :key.core:compileTestJava` to confirm taclet parsing is wired (create a `TacletParserSmoke` assertion in `AutoboxingTacletTest` if needed).
- [ ] **Step 2: Write failing proof tests** in `AutoboxingTacletTest` (pattern from `AutoboxingProofTest`):
  - `localVariableUnboxing` proves `Integer a = 42; int i = a; //@ assert i == 42;`.
  - `localVariableBoxing` proves a contract for `Integer m() { return 42; }` with `ensures \result == 42` via `a.value`/field contract inquiry, or a local `Integer a = 42; //@ assert a != null;` plus `a.value == 42`.
  - `nullUnboxingSplits` creates a proof where `Integer a = null; int i = a;` leaves the NPE path (assert not closed and the NPE branch exists / matches existing `AutoboxingProofTest.nullUnboxingSplits` expectation).
  - `noConversionNoRewrite`: proof of `int i = 1 + 2;` does not reference `valueOf`/`value`.
- [ ] **Step 3: Remove the eager pipeline step and update goldens** as listed in Files. Delete eager AST test and update `AutoboxingSemanticsTest`-independent docs only later (Task 11). Run `./gradlew :key.core:test --tests "KeyJavaPipelineTest"`; expected PASS for all golden files after directory shifts.
- [ ] **Step 4: Run the new focused tests** — `./gradlew :key.core:test --tests "de.uka.ilkd.key.java.AutoboxingTacletTest"` and `./gradlew :key.core:test --tests "de.uka.ilkd.key.java.AutoboxingProofTest.localVariable"`; expected PASS. If rule priority fails, verify conversion rule cost beats generic `assignment` before proceeding.
- [ ] **Step 5: Commit** — `git add ... && git commit -m "feat(java): add lazy autoboxing assignment taclets and drop pipeline step"`.

---

### Task 3: Field, static-field, and array-element conversions

**Files:**
- Modify: `key.core/src/main/resources/de/uka/ilkd/key/proof/rules/autoboxing.key`
- Test: `key.core/src/test/java/de/uka/ilkd/key/java/AutoboxingProofTest.java` (or add cases to `AutoboxingTacletTest`)

**Interfaces:**
- Consumes: Task 2 conditions and rule set; existing `assignment_read_attribute*`, `assignment_write_attribute*`, static attribute and array rules.
- Produces: `autoboxing_field_read_*`, `autoboxing_field_write_*`, `autoboxing_static_field_*`, `autoboxing_array_store_*`, `autoboxing_array_read_*` rules using field/array element target type from field program variable or array sort.

- [ ] **Step 1: Add failing proof tests** for `field-int` (`f = 42; int i = f;` and `Integer f; int i = f;`), static field wrapper read/write, array `Integer[] a; a[0] = 42; int i = a[0];`, primitive array store from `Integer` (`int[] a; Integer x = 1; a[0] = x;`). Include a field-is-null split case for reading a wrapper field.
- [ ] **Step 2: Run tests to verify failure** — focused test methods fail with ill-sorted update/term or open obligation.
- [ ] **Step 3: Implement field/static/array conversion taclets** in `autoboxing.key`. For field targets resolve field `KeYJavaType` in conditions (support `FieldReference`/`ProgramVariable` targets; add a field-type resolver variant to the conditions if needed). Ensure array element conversions happen before array-store/read rules and preserve index evaluation order.
- [ ] **Step 4: Run focused tests** + `AutoboxingProofTest.fieldAssignment` and `arrayStoreAndRead`/`primitiveArrayStoreFromBoxed`; expected PASS.
- [ ] **Step 5: Commit** — `git commit -am "feat(java): convert field and array element autoboxing in taclets"`.

---

### Task 4: Boxing-aware method, constructor, and varargs resolution

**Files:**
- Modify: `key.core/src/main/java/de/uka/ilkd/key/java/ast/reference/MethodReference.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/java/KeYProgModelInfo.java`
- Modify: `key.core/src/main/java/de/uka/ilkd/key/rule/metaconstruct/MethodCall.java`
- Test: `key.core/src/test/java/de/uka/ilkd/key/java/AutoboxingTacletTest.java` / existing `AutoboxingProofTest`

**Interfaces:**
- Consumes: `AutoboxingTypeUtils`, `Services.getJavaInfo()`, JavaParser method resolution.
- Produces:
  - `KeYProgModelInfo.getProgramMethod(...)` tries exact/JavaParser resolution, then boxing-aware candidate matching for methods/constructors when the source call has implicit conversions; choose the most specific applicable method consistent with JLS 15.12 phase 1/2/3.
  - `MethodCall.assignmentCompatible(Expression, Type, Services)` treats boxing/unboxing conversions as compatible for varargs detection.
  - `MethodReference.getMethodSignature` unchanged in meaning; resolution helpers use Java types, not eager source rewrites.

- [ ] **Step 1: Add failing proof tests** for:
  - `boxesMethodArgument`: `static int id(Integer x) { return x; } int i = id(42);`
  - `unboxesMethodArgument`: `static int id(int x) { return x; } Integer a = 42; id(a);`
  - overload selection: `static int id(int)` + `static int id(Integer)` with int/wrapper arguments selects exact match each time.
  - constructor `new C(42)` to `C(Integer)` and varargs `static int first(Integer... xs) { return xs[0]; } first(42)`; unboxes varargs `static int sum(int... xs)` called with `Integer`.
- [ ] **Step 2: Run tests to verify failure** — method lookup returns null / wrong overload.
- [ ] **Step 3: Implement boxing-aware resolution** in `KeYProgModelInfo` for methods and constructor normal forms, plus varargs compatibility in `MethodCall`. Keep resolved parameter copies as ordinary declarations/assignments so Tasks 2/3 taclets convert them lazily.
- [ ] **Step 4: Run focused tests** including `AutoboxingProofTest.boxesMethodArgument`, `unboxesMethodArgument`, `boxesVarargsElements`; expected PASS.
- [ ] **Step 5: Commit** — `git commit -am "feat(java): make program method resolution boxing-aware"`.

---

### Task 5: Binary/unary operators, equality, and promotion

**Files:**
- Modify: `key.core/src/main/resources/de/uka/ilkd/key/proof/rules/autoboxing.key`
- Modify/Create: condition(s) in `key.core/src/main/java/de/uka/ilkd/key/rule/conditions/` for numeric/boolean promotion binding result primitive type
- Test: `AutoboxingTacletTest` / `AutoboxingProofTest`

**Interfaces:**
- Consumes: Task 1 `numericPromotion`, Task 2 boxing/unboxing conditions, Task 2 rule set.
- Produces: `autoboxing_binary_*` rules for arithmetic/shift/bitwise/comparison/boolean logical operators, `autoboxing_unary_*` rules for `-`, `~`, `!`, `+`, and equality rules that unbox only mixed wrapper/primitive equality while preserving wrapper/wrapper reference equality. Add `PromotedTypeCondition` (or equivalent) binding the promoted `\program PrimitiveType`.

- [ ] **Step 1: Add failing proof tests** for `Integer a = 42; int i = a + 1;`, `long v = a + 1L;`, `Integer a = 42; long v = a << 2;`, unary `-a`, `~a`, boolean `b & c`/`b | c`/`b == true`, wrapper result `Boolean r = b & c;`, and reference equality `Integer a = 42; Integer b = 42; boolean r = a == b;` (must stay reference equality, not unbox).
- [ ] **Step 2: Run tests to verify failure** — mismatched operator terms or open goals.
- [ ] **Step 3: Implement promotion condition and operator taclets**. Ensure rules do not match primitive-only operands and wrap boxed results via `valueOf` only when target context needs a wrapper. Avoid re-triggering after conversion (converted operands are primitive).
- [ ] **Step 4: Run focused tests** including `AutoboxingProofTest.arithmeticPromotion`, `mixedLongPromotion`, `booleanOperandsOfAnd`, plus the new wrapper-equality reference test in `AutoboxingTacletTest`; expected PASS.
- [ ] **Step 5: Commit** — `git commit -am "feat(java): lazily unbox and promote autoboxing operands in taclets"`.

---

### Task 6: Casts and conditional expressions

**Files:**
- Modify: `key.core/src/main/resources/de/uka/ilkd/key/proof/rules/autoboxing.key`
- Test: `AutoboxingProofTest` / `AutoboxingSemanticsTest` filtered cases

**Interfaces:**
- Consumes: Tasks 2/5 conditions; existing cast/conditional rules (`compound_*_cast_expression`, `conditional` rules).
- Produces: `autoboxing_cast_*` for boxing cast `(Integer) 42`, unboxing cast `(int) a`, widening reference `(Object) 42`, and illegal-cast no-match; `autoboxing_conditional_*` implementing JLS 15.25 boolean/numeric/reference/null-branch classification, boxing/unboxing branches, constant narrowing, and parenthesized `.value` access.

- [ ] **Step 1: Add failing proof tests** for `castBoxing`, `castUnboxing`, `castToObject`, `assignmentToNumber`, `numericConditional`, `conditionalBoxing`, mixed wrapper conditionals (`Integer:Long` -> `Long`), `null` branch conditional in operator position, and both-boxed conditional preserving reference identity.
- [ ] **Step 2: Run tests to verify failure**.
- [ ] **Step 3: Implement cast and conditional conversion taclets**. Reuse `PromotedTypeCondition`/type utility; for conditional with same wrapper branches keep reference conditional; for `null:primitive` box the primitive branch only when the target context needs a wrapper; when unboxing a conditional as a whole generate parenthesized receiver.
- [ ] **Step 4: Run focused tests** including `AutoboxingProofTest.castBoxing`, `castUnboxing`, `castToObject`, `numericConditional`, `conditionalBoxing`, `bothBoxedConditionalKeepsReferenceIdentity`, `unboxesBothBoxedConditionalToPrimitive`; expected PASS.
- [ ] **Step 5: Commit** — `git commit -am "feat(java): convert casts and conditionals lazily in taclets"`.

---

### Task 7: Compound assignment and increment/decrement

**Files:**
- Modify: `key.core/src/main/resources/de/uka/ilkd/key/proof/rules/autoboxing.key`
- Test: `AutoboxingProofTest` / `AutoboxingTacletTest`

**Interfaces:**
- Consumes: Tasks 2/5 conversions and existing compound/increment rules.
- Produces: rules that rewrite wrapper compound assignment (`+=`, `%=`, `&=` etc.), pre/post increment/decrement, boolean compound assignment, discarded-value forms (expression statements, for-init/update), and array-element/field targets before generic expansion, preserving single evaluation and statement-expression legality.

- [ ] **Step 1: Add failing proof tests** for `compoundAssignment`, `postIncrement`, `preIncrement`, `incrementInBinaryExpression`, `incrementInCall`, `booleanCompoundAssignment`, `arrayElementIncrement`, `forUpdateIncrement`, and `for-init increment`; include negative test ensuring `a + 1` on primitive variables is untouched (no top-level conversion rule applies).
- [ ] **Step 2: Run tests to verify failure**.
- [ ] **Step 3: Implement compound/increment taclet rules**, reusing evaluation-order temp lowering style from `javaRules.key`: save target/receiver/index into typed local variables once, unbox read, compute primitive op, box store, produce old/new value as required; discarded-value forms emit the assignment itself.
- [ ] **Step 4: Run focused tests** including existing `AutoboxingProofTest.compoundAssignment`, `postIncrement`, `preIncrement`, `arrayElementIncrement`, `forUpdateIncrement`; expected PASS.
- [ ] **Step 5: Commit** — `git commit -am "feat(java): handle boxed compound assignment and increments in taclets"`.

---

### Task 8: Arrays, array initializers, switch selectors, conditions, assertions

**Files:**
- Modify: `key.core/src/main/resources/de/uka/ilkd/key/proof/rules/autoboxing.key`
- Test: `AutoboxingProofTest` / `AutoboxingSemanticsTest`

**Interfaces:**
- Consumes: Tasks 2/3/6 conditions/rules; existing array, switch, condition, assertion rules.
- Produces: rules for array creation dimensions (`new int[n]`), array index unboxing, top-level/nested array initializer element boxing/unboxing, switch selector unboxing, `assert`/`if`/`while`/`do`/`for` condition unboxing (wrapper boolean -> primitive), preserving array annotations.

- [ ] **Step 1: Add failing proof tests** for `arrayIndex`, `switchSelector`, `arrayInitializer`, nested array initializers boxing/unboxing, `Boolean b = true; assert b;`, `if (Boolean z)`, `while`/`do`/`for` conditions; include annotated array dimension compile/load check from PR coverage.
- [ ] **Step 2: Run tests to verify failure**.
- [ ] **Step 3: Implement rules** using `\hasElementarySort`/array sort conditions or helper condition for array element Java type. Ensure existing array evaluation-order/null/index rules remain the lower-level lowering.
- [ ] **Step 4: Run focused tests** including `AutoboxingProofTest.arrayIndex`, `switchSelector`, `arrayInitializer`, `arrayStoreAndRead`, `boxedByteAndShortConditional`; expected PASS.
- [ ] **Step 5: Commit** — `git commit -am "feat(java): convert array and condition autoboxing before lowering"`.

---

### Task 9: Enhanced-for boxing/unboxing

**Files:**
- Modify: `key.core/src/main/resources/de/uka/ilkd/key/proof/rules/autoboxing.key`
- Test: `AutoboxingProofTest` / `AutoboxingSemanticsTest`

**Interfaces:**
- Consumes: existing `#enhancedforElim` (`EnhancedForElimination`) and conversion conditions.
- Produces: taclets that lower enhanced-for over arrays only when loop variable/element needs boxing/unboxing, bind iterable to fresh local once, wrap single-statement loop body positions in a block, and leave loops without conversion on existing enhanced-for elimination.

- [ ] **Step 1: Add failing proof tests** for `enhancedForBoxing` (`for (Integer x : intArray)`), `enhancedForUnboxing` (`for (int x : integerArray)`), `for (Integer x : a)` as body of `if`/`while`/label, and a no-conversion loop still proving with `\index` loop contracts (e.g. `key.ui/examples/heap/block_loop_contracts/SimpleVariants/sum_*` smoke test if available).
- [ ] **Step 2: Run tests to verify failure**.
- [ ] **Step 3: Implement enhanced-for conversion taclets** following PR #4056 semantics (fresh temp name, block wrapper in single-statement positions, indexed loop with converted element assignment).
- [ ] **Step 4: Run focused tests** including `AutoboxingProofTest.enhancedForBoxing`, `enhancedForUnboxing`; expected PASS.
- [ ] **Step 5: Commit** — `git commit -am "feat(java): lazily desugar enhanced-for autoboxing in taclets"`.

---

### Task 10: Constant narrowing, constant variables, shadowing, and lazy/priority regressions

**Files:**
- Modify: `key.core/src/main/resources/de/uka/ilkd/key/proof/rules/autoboxing.key`
- Modify: `AutoboxingTypeUtils` / conditions if constant narrowing needs refinement
- Test: `AutoboxingTacletTest`, `AutoboxingProofTest`, `AutoboxingSemanticsTest`

**Interfaces:**
- Consumes: Tasks 1–9 conversion rules and `ConstantExpressionEvaluator`; PR #4056 constant expression fixes.
- Produces: complete constant-narrowing support for `Byte`/`Short`/`Character` boxing and constant variables (`final int K = 5; Byte b = K;`), qualified wrapper names in all replacements, and no-match for invalid narrowing/range/long constants.

- [ ] **Step 1: Add failing tests** for `boxesNarrowedConstants`, `constantVariableNarrowing`, `narrowsCompoundAssignmentAndConstantExpression`, `shadowedWrapperName` (class declares local `Integer` shadowing `java.lang.Integer`), and invalid Java conversions (`Long l = 1;`, `Byte b = 128;`, `Character c = -1;`, `Byte b = 1L;`) remaining non-provable/malformed as expected.
- [ ] **Step 2: Run tests to verify failure**.
- [ ] **Step 3: Implement/refine narrowing and qualified-name replacements**; ensure conditions bind correct primitive cast TypeRef and reject out-of-range/long constants.
- [ ] **Step 4: Run focused tests** including `AutoboxingProofTest.boxesNarrowedConstants`, `constantVariableNarrowing`, plus the new `shadowedWrapperName` test in `AutoboxingTacletTest`; expected PASS.
- [ ] **Step 5: Commit** — `git commit -am "fix(java): complete lazy autoboxing narrowing and name qualification"`.

---

### Task 11: Full integration, docs, and PR readiness

**Files:**
- Modify: `key.core/src/test/resources/de/uka/ilkd/key/java/coverage/README.md`
- Modify: `docs/autoboxing-knowledge-base.md` (status/removal checklist marked done)
- Verify: pipeline goldens, all autoboxing tests, formatting, nullness compile.

**Interfaces:**
- Consumes: Tasks 1–10; existing `AutoboxingProofTest`, `AutoboxingSemanticsTest`, `AutoboxingWrapperModelTest`, `KeyJavaPipelineTest`.
- Produces: green full autoboxing suite, updated coverage docs, clean branch ready for PR targeting `weigl/autoboxing`.

- [ ] **Step 1: Run full autoboxing tests** — `./gradlew :key.core:test --tests "de.uka.ilkd.key.java.AutoboxingProofTest" --tests "de.uka.ilkd.key.java.AutoboxingSemanticsTest" --tests "de.uka.ilkd.key.java.AutoboxingWrapperModelTest" --tests "de.uka.ilkd.key.java.AutoboxingTacletTest" --tests "de.uka.ilkd.key.java.AutoboxingTypeUtilsTest"`. Fix all failures; no test may be disabled or removed (except the deleted eager `AutoboxingTransformerTest`).
- [ ] **Step 2: Run pipeline and rule tests** — `./gradlew :key.core:test --tests "KeyJavaPipelineTest" --tests "de.uka.ilkd.key.rule.*"`; expected PASS.
- [ ] **Step 3: Format and compile** — `./gradlew spotlessApply`, `./gradlew spotlessCheck`, `./gradlew testClasses`, `./gradlew -DENABLE_NULLNESS=true compileTestJava`; expected PASS.
- [ ] **Step 4: Update docs** (`coverage/README.md` remove pipeline claim; knowledge base status updated) and commit — `git commit -am "docs(java): update autoboxing coverage after lazy taclet migration"`.
- [ ] **Step 5: Prepare PR** — ensure branch linear/rebased on `weigl/autoboxing`, push `weigl/autoboxing-taclets`, open PR targeting `weigl/autoboxing` using `.github/pull_request_template.md` (mention depends on #4056, full lazy replacement, verification). Only after push/PR explicitly requested (already requested by partner).
