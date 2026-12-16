# Lazy autoboxing via taclets — design

Date: 2026-12-16\
Branch: `weigl/autoboxing-taclets` (base PR #4056, `weigl/autoboxing`)\
Target PR base: `weigl/autoboxing`\
Related knowledge base: `docs/autoboxing-knowledge-base.md`

## Intent and why

PR #4056 implements Java autoboxing/unboxing (JLS 5.1.7/5.1.8) with an eager
`AutoboxingTransformer` in the front-end pipeline. The conversion is applied to the
whole compilation unit before KeY sees the program, using JavaParser's symbol solver.
That is not lazy: it rewrites methods and branches that are never executed, changes
the source AST and printed obligations, ignores proof state, and duplicates language
semantics outside the calculus. The goal is to remove that pipeline step and handle
the same conversions inside JavaDL taclets, so a conversion is introduced only when
the active program point is symbolically executed and the existing field-access and
method-contract rules can handle it.

## Goals

- Remove `AutoboxingTransformer` from `KeYJavaPipeline` and delete its eager rewrite
  implementation (`AutoboxingRewriter`, `WrapperType`, `AutoboxingTransformer`) when
  no longer referenced by tests or production code.
- Keep the wrapper models and the independent general fixes from PR #4056
  (`JavaRedux` wrappers, `TypeConverter`, `JP2KeYConverter`, `Conditional`,
  `FloatLiteral`, constant-expression fixes).
- Implement lazy boxing/unboxing rules (taclets) covering every context exercised by
  the PR #4056 tests: assignment/initializer/return/argument contexts, field and
  static-field reads/writes, binary/unary/boolean operators, equality, compound
  assignment and increments, casts, conditionals, array creation/access/initializers,
  switch selectors, conditions/assertions, enhanced-for, varargs, and method/constructor
  overload resolution.
- Keep `AutoboxingProofTest`, `AutoboxingSemanticsTest`, and
  `AutoboxingWrapperModelTest` active and passing. Convert AST-rewrite tests into
  taclet/proof-level tests for the lazy behavior.
- Preserve Java semantics verified by the existing corpus: null unboxing splits into a
  null/NPE obligation, reference equality between two wrappers stays reference
  equality, constants narrow only in assignment contexts, wrapper names are fully
  qualified, and conversion rules do not fire on already-primitive operations.

## Non-goals

- Adding JML-specification-expression or string-concatenation autoboxing beyond what
  PR #4056 supports.
- Supporting enhanced-for over `Iterable` conversions or new Java language features.
- Moving general wrapper method implementations out of JavaRedux.
- Changing unrelated front-end transformations or the pipeline golden framework.

## Constraints

- Taclets run only during symbolic execution; the program reaching JavaDL keeps the
  source-level implicit conversions. Any rule that converts a mismatched
  assignment/expression must fire before the generic rule that would try to build an
  ill-sorted update or term (historical issue #1270).
- KeY's integral primitive sorts are coarse (`int` covers byte/short/char/int/long).
  Rules that need the exact Java type or legal widening must inspect `KeYJavaType`
  through small reusable variable conditions, not just `\typeof`.
- `#typeof(#e)` (the `TypeOf` metaconstruct) preserves the actual `Java` type
  reference and can be used in replacements for declarations and casts.
- The wrapper `value` field is already modeled as a `spec_public final` field; the
  existing field-read rules split on null exactly as required for unboxing.
- All wrapper `valueOf` methods have contracts from PR #4056; boxing taclets rewrite
  to calls to these methods and let the normal method-call rules apply lazily.
- The source-name shadowing fix from PR #4056 is preserved: generated wrapper type
  names are fully qualified (`java.lang.Integer`, etc.).

## Approaches considered

1. **Keep the eager pipeline step and add taclets only for new cases** — rejected: does
   not address the laziness problem and leaves two competing implementations.
2. **Incremental replacement (remove pipeline, land initial assignment rules only)** —
   rejected by the partner in favor of full replacement in this PR; the complete corpus
   must stay active.
3. **Full lazy replacement (chosen)** — remove the eager transformer and implement a
   complete set of JavaDL conversion rules for the PR #4056 semantics, backed by a
   small set of Java-type-aware taclet variable conditions. This is the selected
   approach.

## Design

### 1. Rule location and priority

Add a new rule file `key.core/src/main/resources/de/uka/ilkd/key/proof/rules/autoboxing.key`
with a `\schemaVariables` block and `\rules(programRules:Java, ...)` sections. Include
it from `standardRules.key` after `javaRules` (order of non-provable Java rules is
documented as unrelevant, but conversion rules must be reachable in the normal
strategy).

Add a dedicated heuristic rule set `autoboxing` in `ruleSetsDeclarations.key` and bind
it in the symbolic-execution strategy with a lower cost than the generic program
step, so a applicable conversion rule is preferred over generic `assignment`,
field-access, operator, cast, conditional, and compound-assignment rules. Include the
rule set in symbolic-execution macro admission lists as appropriate. If a conversion
rule can conflict with a generic rule in a way where both must not fire blindly, the
generic rule stays unchanged and the conversion rule uses this higher-priority set.

### 2. Small reusable variable conditions

Add a small focused set of variable conditions (Java classes in
`de.uka.ilkd.key.rule.conditions`, registered in `TacletBuilderManipulators`) that
expose Java-type information to taclets. Names are indicative and finalized with the
implementation, but the intended operations are:

- **Boxing conversion check/match**: given a source expression/variable and a target
  context (variable, field, cast type, or expression type), decide whether JLS boxing
  applies and optionally bind the natural wrapper type (`\program Type`) needed by the
  replacement. Handles primitive-to-own-wrapper, primitive widening-free boxing, and
  boxing followed by widening reference conversion (`Object`, `Number`, `Comparable`,
  `Serializable`, ...). Rejects behavior like `Long l = 1` while allowing `Long l = 1L`.
- **Unboxing conversion check/match**: given a wrapper expression and a target
  primitive type or expression, decide whether unboxing + primitive widening is legal
  (for example `Integer` -> `int`/`long`/`float`/`double` but not `byte`), and bind
  the target/unboxed primitive type where a replacement needs it.
- **Assignment/expression conversion dispatch**: possibly one combined condition with
  mode parameters (`boxing`, `unboxing`) so a small number of generic rules can cover
  all wrapper/primitive pairs and reference target supertypes. It must inspect
  `KeYJavaType`, not only sort, and handle `Null` and array/reference cases safely.
- **Constant narrowing check** (only if not expressible with existing constant
  evaluation/schema sorts): recognizes legal JLS 5.2 constant narrowing for
  `Byte`/`Short`/`Character` boxing and compound assignment.
- **Promotion/type resolution helper** for operators/conditionals where the result
  type is derived from operand types (numeric promotion, boolean promotion, JLS 15.25
  conditional rules). Prefer conditions/metaconstruct reuse over duplicating the
  `TypeConverter` promotion table in `.key` files.

Keep the condition API narrow and documented; they only answer type questions and bind
types, they do not rewrite the AST or replicate the eager rewriter.

### 3. Taclet rule categories

The implementation is organized by lowering point. Each rule is lazy because it
matches only an active program construct in a modality goal.

#### A. Assignment-like conversions

Match assignment-shaped program constructs and convert the right-hand side before the
generic assignment/attribute rule can build an ill-sorted update:

- local/static variable assignment (`#lhs = #se` / `#v = #se`): unbox wrapper to
  primitive target (`#v = (#typeof(#v)) #se.value`), box primitive to wrapper or
  wrapper-compatible reference target (`... java.lang.X.valueOf(#se)`), including
  constant narrowing casts.
- declaration initializer -> existing `variableDeclarationAssign` lowering into an
  assignment; conversion rules catch the resulting assignment.
- return value -> existing `methodCallReturn` lowering into assignment.
- argument/constructor/varargs parameter copies -> `MethodCall` parameter declarations
  are lowered to declarations/assignments; the boxing/unboxing rules catch those
  assignments. Ensure `MethodCall.assignmentCompatible` and varargs detection account
  for boxing when deciding whether an argument is the varargs array itself.
- field/static-field write: match `#v.#a = #se` / `#sv = #se` with field type resolved
  from the member program variable; rewrite RHS before
  `assignment_write_attribute*`.
- field/static-field read: match `#v0 = #v.#a` / `#v0 = #sv` where the target and
  source types differ; rewrite to `... .value` or a `valueOf` call before
  `assignment_read_attribute*`. Null splitting for `.value` remains the existing
  attribute rule's job.
- array element read/write and array initializer element conversion: rewrite element
  values/reads at the surrounding array construct so element evaluation order and
  null/index checks remain handled by existing array rules.

#### B. Expressions and operators

Add rules that rewrite wrapper operands lazily in operator positions, leaving
primitive-only expressions untouched (important for proof shape and existing tests):

- binary numeric/boolean/bitwise/shift/comparison operators: unbox wrapper operands,
  insert widening casts to the promoted primitive type, and for boxed results wrap the
  result with the correct `valueOf` when the surrounding context is a wrapper. Two
  wrapper operands of same type in `==`/`!=` stay reference comparisons; wrapper vs
  primitive unboxes both.
- unary numeric/boolean operators (`-`, `~`, `!`, `+`): unbox and promote operand.
- conditional expressions (`cond ? a : b`, JLS 15.25): classify per the JLS rules
  (boolean, numeric, reference, null/primitive pairs), unbox/box branches only as
  needed, preserve reference identity when both branches are same reference type, and
  handle constant narrowing.
- casts: exact boxing cast, unboxing cast to primitive (with widening rules), and
  boxing-then-reference widening (`(Object) 42`); leave illegal casts to the normal
  error path.
- array access index and array creation dimensions: unbox integer wrapper to `int`
  before the existing array rules.
- switch selector, assert/if/while/do/for conditions: unbox wrapper boolean/integral
  selector before existing lowering.
- compound assignment and increments/decrements: rewrite target read/write with
  unbox/box conversion around the arithmetic before existing compound/increment rules
  expand them; preserve single evaluation of side-effecting targets and array/field
  targets where Java requires it. Handle discarded-value positions (for-init/update,
  expression statements) so no non-statement expression is produced.

#### C. Enhanced-for

Keep existing enhanced-for elimination for loops without conversion. For array loops
that need boxing/unboxing, add lazy rules that lower the loop when the loop variable
and array element types require conversion, evaluating the iterable once into a
temporary and producing an indexed loop with the converted assignment (matching the
PR #4056 semantics, including single-statement loop bodies wrapped in a block). Handle
single-statement positions (`if`/`while`/label bodies) consistently.

### 4. Method and constructor overload resolution

Without the eager rewrite, source arguments keep their primitive or wrapper type until
taclets convert them. KeY's program-method lookup (`MethodReference.getMethodSignature`
and `KeYProgModelInfo.getProgramMethod`) must select methods using Java boxing/unboxing
rules rather than static argument sorts only. Implement boxing-aware resolution for
method calls, constructor normal forms, and varargs applicability, while preserving
existing resolution order and accessibility rules. This is resolution only; the
actual argument conversion remains in the lazy assignment/parameter taclets.

### 5. Lazy behavior expectations

- The pipeline no longer rewrites autoboxing; `KeYJavaPipeline` golden outputs after
  the removed step match the source expressions unchanged (until normal later
  transformations such as JML/constructor builders do their own work).
- A proof that never reaches a conversion point never generates a `.value` read or
  `valueOf` call.
- Unboxing a possibly-null wrapper in a reached statement reuses field-read rules and
  produces the same happy-path/NPE split as PR #4056.
- Boxing emits a `valueOf` call that is expanded/contracted lazily; its contract
  provides the value relationship.
- Conversion rules do not fire on compatible primitive expressions; existing proof
  shapes for non-autoboxing programs should remain unchanged apart from rule set
  bookkeeping.

## Removal and test changes

- Remove the pipeline registration and delete the eager transformer/rewriter/wrapper
  mapping files after no references remain.
- Update pipeline golden directories for `simple`, `records`, and `innerclass`: drop
  `07_AutoboxingTransformer`, shift `08_JMLTransformer`..`20_ConstantStringExpressionEvaluator`
  to `07_`..`19_`. Regenerate outputs after removal.
- Replace `AutoboxingTransformerTest` (which directly asserts rewritten JavaParser
  ASTs) with taclet/proof tests that verify the source stays unconverted until rule
  application and that the corresponding conversions happen for active program points.
  Keep/adapt conversion-matrix coverage by asserting on resulting proof obligations or
  rule applications.
- Keep `AutoboxingProofTest`, `AutoboxingSemanticsTest` (all cases active), and
  `AutoboxingWrapperModelTest`; fix implementation until they pass without the eager
  transformer.
- Update `key.core/src/test/resources/de/uka/ilkd/key/java/coverage/README.md` wording
  about autoboxing being supported by a pipeline transformation.
- Add regression tests for lazy behavior, rule priority (specific conversion before
  generic assignment), and Java-type width checks that sort-only conditions miss.

## Verification

- `./gradlew testClasses`
- `./gradlew :key.core:test --tests "KeyJavaPipelineTest"`
- `./gradlew :key.core:test --tests "de.uka.ilkd.key.java.Autoboxing*"`
- `./gradlew :key.core:test --tests "de.uka.ilkd.key.rule.*"`
- `./gradlew spotlessCheck`
- `./gradlew -DENABLE_NULLNESS=true compileTestJava`

## Risks and follow-ups

- Rule explosion if every wrapper/primitive combination is written manually; mitigate
  with the type-aware conditions and `#typeof`-based replacements.
- Strategy priority regressions if conversion rules compete with generic program
  rules; mitigate with dedicated rule set and tests covering assignments, fields, and
  operators.
- Method resolution edge cases (ambiguity, varargs, null arguments); cover with the
  existing corpus plus targeted tests.
- Compound assignment/increment target evaluation order is the most delicate part; add
  AST/proof tests for array-element and field targets.
