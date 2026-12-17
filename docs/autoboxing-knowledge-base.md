# Autoboxing knowledge base

Date: 2026-12-16
Branch base: `pr-4056` (`KeYProject/key#4056`, `weigl/autoboxing`)

This document records how autoboxing and unboxing (JLS 5.1.7/5.1.8) are currently
implemented in KeY, why the eager pipeline transformation is not ideal, and what is
needed to move the conversions into lazy taclets.

## Status

The lazy taclet implementation is complete on branch `weigl/autoboxing-taclets`
(targeting `weigl/autoboxing`, PR #4134). The eager pipeline transformation
described in section 1 is historical: it has been removed, and implicit
boxing/unboxing is now rewritten lazily by `autoboxing.key` and
`autoboxing_enhanced_for.key`, with boxing-aware method/constructor resolution.
Section 6 records the completed removal checklist.

## 1. Historical implementation on PR #4056

### Pipeline placement

`KeYJavaPipeline.createDefault` registers `AutoboxingTransformer` as step 07:

1. `TextblockTransformer`
2. `MultiCatchReducer`
3. `TryWithResourceReducer`
4. `ImplicitStaticModifierAdder`
5. `EnumClassBuilder`
6. `RecordClassBuilder`
7. **`AutoboxingTransformer`**
8. `JMLTransformer`
9. `JmlDocRemoval`
10. `ImplicitFieldAdder`
11. `InstanceAllocationMethodBuilder`
12. `ConstructorNormalformBuilder`
13. `ClassPreparationMethodBuilder`
14. `ClassInitializeMethodBuilder`
15. `PrepareObjectBuilder`
16. `CreateBuilder`
17. `CreateObjectBuilder`
18. `LocalClassTransformation`
19. `AnnotationMover`
20. `ConstantStringExpressionEvaluator`

The step runs on every `CompilationUnit` in the JavaParser AST before
`JP2KeYConverter` turns it into KeY's Java AST and before any symbolic execution.

### Files introduced by the pipeline approach

- `key.core/src/main/java/de/uka/ilkd/key/java/transformations/pipeline/AutoboxingTransformer.java`
  - `JavaTransformer` wrapper around the rewriter.
- `key.core/src/main/java/de/uka/ilkd/key/java/transformations/pipeline/AutoboxingRewriter.java`
  - The actual eager AST rewriter (~1.7k lines).
- `key.core/src/main/java/de/uka/ilkd/key/java/transformations/pipeline/WrapperType.java`
  - Primitive/wrapper pairing and primitive widening table.
- `key.core/src/main/java/de/uka/ilkd/key/java/JavaRedux/java/lang/*.java`
  - Completed wrapper models: each wrapper has a `value` field, `valueOf`, and its
    primitive `xxxValue`; `Byte`/`Short` were added; `Number` integral conversions
    were completed; wrapper `TYPE` fields are nullable; wrappers implement
    `Serializable`.
- Tests:
  - `AutoboxingTransformerTest` checks the eager JavaParser rewrite.
  - `AutoboxingProofTest` and `AutoboxingSemanticsTest` check KeY proofs versus the
    JDK on a corpus of programs.
  - `AutoboxingWrapperModelTest` checks the wrappers in JavaRedux.
- `keYJavaPipeline` golden tests gained `07_AutoboxingTransformer` directories and
  renumbered the later expected steps.

### What the eager rewriter does

The rewriter walks the whole compilation unit with an expected target type from the
enclosing context:

- variable initializers, assignments, returns use the declared/target/result type;
- method, constructor, and `this`/`super` call arguments use the resolved parameter
  types, including varargs;
- casts use the cast type;
- operators use the promoted type;
- array creation dimensions, array access indices, array initializers, enhanced for,
  assert/if/while/do/for conditions, and switch selectors are visited explicitly.

Conversions applied:

- Boxing: `Integer a = 42` -> `Integer a = Integer.valueOf(42)`. Constant narrowing
  in assignment context produces e.g. `Byte.valueOf((byte) 1)`.
- Unboxing: `int i = a` -> `int i = a.value`. Reading the private-but-spec-public final
  field deliberately reuses the existing field-access rules, so a possibly-null
  wrapper splits into the happy path and the non-null/NPE obligation.
- Numeric/boolean promotion: wrapper operands in arithmetic, shifts, bitwise/logical
  operators, equality, unary operators, and conditions are unboxed and widened with
  explicit casts where needed.
- Compound assignment and `++`/`--` are desugared around a temporary value, including
  array-element and field targets where side-effect free.
- Conditional expressions implement the JLS 15.25 type rules (constant narrowing,
  same-wrapper reference conditionals, mixed wrapper numeric conditionals, null
  branches).
- Enhanced-for over arrays is desugared only when the loop variable needs a
  conversion; otherwise the existing KeY enhanced-for elimination is preserved.
- JML specification expressions and string concatenation are left untouched.

Known limitations from the PR description that also matter for a taclet design:

- JML expressions and string concatenation are out of scope.
- Enhanced-for over `Iterable` is not desugared.
- Multi-dimensional array initializers hit a pre-existing converter limitation.
- Float/Double value equality is not provable with default float reasoning.
- Compound assignment/increment/fixed limitations around side effects and casts
  through non-wrapper reference types.
- Some cross-type wrapper conversions are unconstrained because KeY has no cast
  axiomatisation.

## 2. Why the pipeline transformation is not lazy

The pipeline rewrite is eager and syntactic:

- It runs once for the whole compilation unit, including methods and branches that
  are never symbolically executed in a proof.
- It depends on JavaParser's symbol solver for types and overload resolution, not on
  KeY's type information or the current proof state.
- It changes the program shown to KeY and the printed proof obligations/goldens; there
  is no source-level conversion left for rules or the user to see.
- It cannot use path conditions or updates. Every unboxing is materialized before
  symbolic execution even if the value is never needed or a branch is unreachable.
- All conversions become encoded as specific AST shapes; the calculus has no
  knowledge that a conversion took place.

A taclet-based implementation is lazy in the proof-search sense: a rule fires only
when the corresponding active program statement/expression is reached in a goal. It
already has the goal's updates and path conditions available, and it reuses existing
rules (for example field access for `.value` and method contracts for `valueOf`).

## 3. How KeY executes Java programs and where taclets intervene

`JP2KeYConverter` turns the JavaParser AST into KeY's Java AST. At symbolic
execution, program statements/expressions are rewritten by JavaDL taclets and then
converted to logic terms/updates as needed.

Important existing rules in
`key.core/src/main/resources/de/uka/ilkd/key/proof/rules/javaRules.key`:

| Construct | Rule(s) | Notes |
|---|---|---|
| Local/static assignment `#loc = #se` | `assignment` | Builds update `{#loc := #se}`; sorts of `#loc` and `#se` must match. |
| Declaration with initializer | `variableDeclarationAssign` | Unfolds to declaration + assignment. |
| Return into result variable | `methodCallReturn` | Unfolds to `#v0 = #se`. |
| Method parameter copy | `MethodCall.createParamAssignments` / `MethodCall.createParamSpecs` | Parameter declarations are initialized from arguments; they become declarations/assignments. |
| Field read `#v0 = #v.#a` | `assignment_read_attribute*` | Uses `select<G>(heap, #v, #memberPVToField(#a))`; splits on `#v == null`. |
| Field write `#v.#a = #se` | `assignment_write_attribute*` | Uses `store(heap, #v, #memberPVToField(#a), #se)`; splits on null. |
| Static field read/write | `assignment_read_static_attribute*`, `assignment_write_static_attribute*` | |
| Binary/unary operators, casts, conditionals, arrays | Various rules in `javaRules.key` | Operators are converted to LDT functions and expect compatible sorts. |
| Method call expansion | `staticMethodCall*`, `methodCall*`, `#methodCall` metaconstruct | `MethodReference.getMethodSignature` uses static argument types; method lookup uses JavaParser `MethodResolutionLogic`. |
| String assignment/concat | `String.key` (`stringAssignment`, `stringConcat*`) | Precedent for construction-specific rules matching the same program shape as generic `assignment`. |

When a source program contains an implicit conversion and no pipeline rewrite
happened, the JavaDL execution fails at the first rule that tries to build a term or
update with mismatched sorts (the historical issue #1270 error: update `#loc := #se`
for `Integer #loc` and `int #se`). The taclet must therefore fire *before* that generic
rule.

## 4. Taclet authoring notes relevant to autoboxing

### Matching concrete Java types

Taclet variable conditions can inspect the sort of a program expression:

- `\same(\typeof(#se), java.lang.Integer)` checks the sort of a program expression
  against a concrete sort name. `visitSortId` resolves `java.lang.Integer` via
  `lookupSort` (which also tries the `java.lang.` prefix for simple names).
- `\isReference(\typeof(#v))` / `\not \isReference(...)` distinguishes reference and
  primitive sorts.
- `\hasSort(#e, G)` ties a generic sort `G` to the sort of an expression; useful when
  the replacement needs `G` (e.g. `select<G>`).
- Primitive expression schema sorts such as `SimpleJavaLongExpression`,
  `SimpleJavaIntExpression`, `SimpleJavaBooleanExpression`, etc. restrict matches by
  the Java primitive type of the expression, which is finer-grained than the sort
  (KeY uses sort `int` for byte/short/char/int/long).
- `#typeof(#e)` is the `TypeOf` metaconstruct. It returns a `TypeReference` carrying
  the actual `KeYJavaType` (including long/byte/short/char and annotations). Existing
  rules use it both for declaring temporaries (`#typeof(#e) #v = #e`) and for casts
  (`(#typeof(#lhs))(#lhs + 1)`).

Important distinction: `\typeof(#e)` is a *sort* (coarse), while `#typeof(#e)` is a
*type reference* (preserves the Java primitive width). Assignment/unboxing rules may
need a new variable condition if they must check the exact `KeYJavaType` (for
example, to reject `byte b = integerWrapper` while allowing `long l = integerWrapper`).

### Field access and null handling

The wrapper models have `private /*@ spec_public @*/ final T value`. A program
expression such as `#se.value` in a taclet replacement is parsed as an attribute
access and then handled by the normal `assignment_read_attribute` rules. That gives
the desired lazy split:

- happy path: `#se != null`, read `#se.value`
- NPE path: `#se == null`, throw `NullPointerException`

`#se.value` is lazy because the field read rule fires only when the assignment/program
point is actually executed, and the existing proof state decides whether the null
branch closes immediately.

### Rule applicability and priority

Specific conversion rules and generic `assignment` / `assignment_write_attribute`
rules can both match a mismatched conversion. KeY's strategy selects rule
applications by cost/rule set; `simplify_prog` is the usual heuristic for program
unfolding. `String.key` is an existing example of more specific assignment rules
sharing `simplify_prog` with the generic rules. For autoboxing rules it must be
verified that the conversion rule is considered and preferred before the generic rule
tries to build an ill-sorted update/term; if not, use a dedicated rule set/cost or
make the generic rule's applicability exclude the conversion case.

### Expression positions are more than assignments

A single `#v = #se` rule covers every context that is lowered to an assignment
(variable initializers, returns, method/constructor parameter copies, static/local
assignment). It does *not* cover:

- field/static field reads and writes (`#v.#a = #se`, `#v0 = #v.#a`; need field type
  from `\fieldType(#a, G)` or `\hasSort(#a, G)`) because they use attribute rules;
- operands inside non-simple expressions (`#nse`): arithmetic, shifts, comparisons,
  logical/bitwise operators, unary operators, casts, conditionals, array indices and
  dimensions, array initializers, switch selectors, assert/if/loop conditions;
- method/constructor overload selection: `MethodReference.getMethodSignature` uses
  the static source argument types and `KeYProgModelInfo.getProgramMethod` delegates
  to JavaParser's `MethodResolutionLogic`. Without the eager rewrite, a call such as
  `g(42)` to `g(Integer)` or `new C(42)` may need boxing-aware method resolution
  before the call can expand into parameter assignments.
- varargs argument parsing and enhanced-for loop-variable conversion, which may need
  dedicated rules or extensions to existing metaconstructs.

### Qualified wrapper names

The rewriter uses fully qualified `java.lang.Integer.valueOf(...)` (and fully
qualified array types) so a user declaration named `Integer` cannot capture the
generated code. Taclet replacements should do the same or use `#typeof(...)`.

### Constant narrowing

JLS assignment contexts allow a constant `int` expression in byte/short/char range
to narrow before boxing (`Byte b = 1`, `Character c = 65`, `Byte b = (short) 1`).
The eager rewriter uses `ConstantExpressionEvaluator`. Taclet replacements that need
this must either constrain matching to appropriate constant expressions/expression
schema sorts or use a variable condition/metaconstruct that checks the range.

## 5. Proposed lazy taclet shape (starting point)

Example for the simple unboxing assignment `#v = #se` where `#v` is an integral
primitive variable and `#se` is `java.lang.Integer`:

```
\schemaVariables {
    \modalOperator {diamond, box, diamond_transaction, box_transaction} #allmodal;
    \program SimpleExpression #se;
    \program Variable #v;
    \formula post;
}

\rules(programRules:Java) {
    autoboxing_unbox_assignment_int {
        \find(\modality{#allmodal}{.. #v = #se; ...}\endmodality (post))
        \varcond(
            \not \isReference(\typeof(#v)),
            \same(\typeof(#se), java.lang.Integer))
        \replacewith(\modality{#allmodal}{..
            #v = (#typeof(#v)) #se.value;
            ...}\endmodality (post))
        \heuristics(simplify_prog)
    };
}
```

Notes on this sketch:

- The exact primitive-width check on `#v` (int versus long/byte/short/char) needs
  either a new variable condition or separate rules using expression/variable Java
  types. The cast `(#typeof(#v))` preserves the target Java type for widening.
- The boxing direction is symmetric: match a wrapper-typed target and primitive RHS
  and replace with `java.lang.X.valueOf(...)`, possibly with a primitive cast for
  constant narrowing.
- Field reads/writes and operator operands need their own rules that rewrite the
  nested expression before generic rules convert it.
- Rules should live in a new key file (for example `autoboxing.key`) included from
  `standardRules.key` next to `javaRules`, or in a dedicated section of
  `javaRules.key`.

## 6. Removal checklist for the eager pipeline step (completed)

Removed from the pipeline:

- [x] `p.add(new AutoboxingTransformer())` removed from `KeYJavaPipeline`.
- [x] `AutoboxingTransformer.java`, `AutoboxingRewriter.java`, and `WrapperType.java`
  deleted; the rules-facing type mapping lives in `AutoboxingTypeUtils`.
- [x] Pipeline goldens: `expected/07_AutoboxingTransformer` deleted and
  `08_JMLTransformer`..`20_ConstantStringExpressionEvaluator` renumbered down by one
  for `simple`, `records`, and `innerclass`. (For records, the old 07/08 differ
  because JML adds nullable annotations, so the old 08 content became the new 07
  content.)
- [x] `AutoboxingTransformerTest` deleted; lazy conversion behavior is covered by
  `AutoboxingTacletTest`, `AutoboxingProofTest`, `AutoboxingSemanticsTest`,
  `AutoboxingEnhancedForTest`, and `AutoboxingTypeUtilsTest`.
- [x] Coverage README text updated to describe lazy taclet-based support.

The wrapper models (`JavaRedux`) and the general fixes in `TypeConverter`,
`JP2KeYConverter`, `Conditional`, and `FloatLiteral` were retained because they
are independent of the eager rewrite. Existing end-to-end corpus tests are active
and pass with the new taclets.

## 7. Test/verification commands

- Compile: `./gradlew testClasses`
- Format: `./gradlew spotlessApply` / `./gradlew spotlessCheck`
- Pipeline goldens: `./gradlew :key.core:test --tests "KeyJavaPipelineTest"`
- Autoboxing and taclet tests:
  - `./gradlew :key.core:test --tests "de.uka.ilkd.key.java.Autoboxing*"`
  - `./gradlew :key.core:test --tests "de.uka.ilkd.key.rule.*"`
  - `./gradlew :key.core:test --tests "de.uka.ilkd.key.java.transformations.KeyConstantExpressionEvaluatorTest"`

## 8. Resolved design questions

All four questions were resolved by the implementation:

1. The eager transformer was removed completely while the lazy taclets cover all
   conversion contexts.
2. Exact Java-type checks are reusable taclet variable conditions (boxing,
   unboxing, promotion, and primitive type categories).
3. Method/constructor overload resolution is boxing-aware in
   `MethodReference`/`KeYProgModelInfo`, while argument conversion stays lazy.
4. The taclets live in dedicated `autoboxing.key` and `autoboxing_enhanced_for.key`
   files bound to the `autoboxing` heuristic, which outranks generic program rules.
