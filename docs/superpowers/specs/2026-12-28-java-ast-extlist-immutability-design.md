# Remove ExtList and enforce Java AST immutability

## Intent

Remove the heterogeneous `ExtList` plumbing from the hand-written KeY Java AST and replace it with typed constructors and copy constructors. Make the AST nodes genuinely immutable so transforms must create new nodes instead of mutating or rebuilding through untyped child bags.

## Goals

- Delete `org.key_project.util.ExtList` and every use of it.
- Remove every `ExtList` constructor from the Java AST and from `KeYJavaASTFactory`.
- Give AST nodes typed canonical constructors and copy constructors that preserve metadata (position, comments, attached JML, flags/kinds/dimensions) while replacing changed fields.
- Replace `ExtList` in AST visitors with a typed child-result frame stack that reads results by explicit child position/type, not by scanning heterogeneous objects.
- Replace `ExtList` parameters in term translation (`LDT.translateTerm`, `ProgramInLogic.convertToProgram`) and loader helpers with typed lists/expressions.
- Enforce AST immutability: all AST state fields final, no mutation methods on syntax nodes, no leaked mutable arrays, and a reflection-based regression test covering the AST syntax node classes.

## Non-goals

- Migrating to the generated AST on `origin/weigl/javaastgen` (PR #3809).
- Adopting Lombok in this pass. `@Value` makes classes final and clashes with the AST's abstract hierarchy, custom `equals`/`hashCode`/visitor code, and the EISOP/NullAway annotation-processor build. The explicit-constructor design gives the same guarantees without that risk; a builder/Lombok layer can be evaluated later.
- Making `KeYJavaType` immutable. It is a loader-time mutable type explicitly documented as non-immutable and used cyclically during type loading; changing it needs a separate loader redesign.
- Making `SourceData` immutable. It is a mutable matching cursor, not an AST node.
- Making rule metaconstruct transformation state immutable. Classes such as `MethodCall`, `ReplaceWhileLoop`, and `WhileInvariantTransformation` extend/implement AST types but hold per-run working state; they are transformer objects, not AST value nodes.
- Changing AST equality/hash-code semantics beyond removing incidental mutable state.

## Constraints

- KeY uses Java 21 and Gradle; PR gates include tests, `spotlessCheck`, and the Checker Framework nullness build.
- `java-project` code is null-marked/JSpecify; any new constructors need sound nullness annotations.
- Existing public AST constructors used outside the AST package must be preserved or all in-repo callers migrated.
- Transformations can replace one child with several children (for example a schema variable replacing a list of statements), so the visitor frame must support flattened multi-results in list containers.
- Tests assume single-threaded prover (`key.prover.parallel=false`).

## Approaches considered

1. **Hand-written explicit/copy constructors (chosen).** Remove `ExtList` constructors; normalize canonical constructors; add copy constructors on nodes rebuilt by transforms; replace the visitor change-list with typed frames. Pros: keeps existing AST behavior/equals/visitor code, no new dependency, type safety enforced by compiler. Cons: touches ~150 files and must update all AST-building visitors manually.
2. **Lombok `@Value` + `@SuperBuilder` across the AST.** Pros: less boilerplate for getters/builders/equals. Cons: incompatible with abstract roots/custom constructors unless heavily customized; generated builders still need node-specific reconstruction logic in visitors; annotation processor conflicts with Checker Framework/NullAway and Java 21 build; large migration risk.
3. **Switch to generated AST from PR #3809 now.** Pros: already immutable with builders/copy visitors. Cons: not wired into prover, different module/package, far larger migration than this request; explicitly starts from main per request.

## Design

### AST constructors

- Delete `key.util/src/main/java/org/key_project/util/ExtList.java`.
- For each AST class, keep/add a canonical constructor taking explicit typed fields, `PositionInfo`, comments (`List<Comment>`/`Comment[]` as existing) and attached JML where applicable. Remove all `ExtList` constructors and base-class `ExtList` constructors (`JavaSourceElement`, `JavaProgramElement`, `JavaNonTerminalProgramElement`, `JavaStatement`, etc.).
- Add copy constructors of the form `X(X source, <replacement child/field values>)`. They copy metadata/auxiliary state not supplied as parameters (`PositionInfo`, comments, attached JML, flags, kinds, dimensions, resolved method where applicable), so transforms cannot accidentally drop them. Where a transform must reset position, an overload taking the new `PositionInfo` is added (or the canonical constructor is used).
- Preserve nested-node invariants when copying, e.g. `StatementBlock` recomputes prefix length/inner-most method frame for the new body, and `MethodBodyStatement` keeps its resolved-method cache only when name and body source still match.

### Visitors

- Replace `CreatingASTVisitor`'s `Deque<ExtList>` change-list with a shared `ChangeFrame` type in `de.uka.ilkd.key.java.visitor` holding the original node, original position, an ordered `List<ProgramElement>` of child results, and a changed flag. Child results are appended in traversal order; `addChildren` appends several results for list containers. `CreatingASTVisitor` exposes it as a protected nested type/accessors so in-repo subclasses outside the package (e.g. in `rule.metaconstruct`) can use it without exposing `ExtList`-style type scanning.
- Each node action reads its child results explicitly by position/type (using small helpers that check type and count) and constructs the replacement with the canonical/copy constructor. No type-based scanning (`get(Class)`, `removeFirstOccurrence`) and no `Object` storage.
- Update all subclasses and duplicated visitor loops: `CreatingASTVisitor`, `FieldReplaceVisitor`, `ProgramReplaceVisitor`, `ProgVarReplaceVisitor`, `ProgramElementReplacer`, `InnerBreakAndContinueReplacer`, `OuterBreakContinueAndReturnReplacer`, `ForToWhileTransformation`, `ReplaceWhileLoop`, `WhileInvariantTransformation`, `WhileLoopTransformation`, and the anonymous visitors in `JavaTools`. `WhileLoopTransformation` (which does not extend `CreatingASTVisitor`) uses the same ordered `List<ProgramElement>` frame approach locally. Source compatibility for the old protected `Deque<ExtList> stack` is not required; all in-repo subclasses are migrated.
- Position preservation (`preservesPositionInfo`) and metadata preservation are handled explicitly through the copy constructors/metadata getters rather than smuggled through the child list.

### Factory and term translation

- Remove `ExtList` overloads from `KeYJavaASTFactory`; migrate internal calls and callers to typed constructors/factories.
- Change `AbstractLDT.translateTerm(JTerm, ExtList, Services)` and `ProgramInLogic.convertToProgram(JTerm, ExtList)` to accept an ordered immutable typed expression list (`ImmutableList<Expression>`); update all LDT and `ProgramMethod`/`ProgramVariable` implementations and `TypeConverter` to build that list explicitly.
- Replace `ExtList` member/statement accumulators in `JP2KeYTypeConverter`, `LoopContractImpl`, and metaconstructs with typed `ImmutableList`/`List` collections.

### Immutability enforcement

- Make all AST syntax node fields `final` (and private where practical); make `SuperArrayDeclaration.length`, `PositionInfo.parentClassURI` immutable. Remove dead `JavaSourceElement.setParentClass`/`PositionInfo.setParentClassURI` mutation or replace it with a non-mutating constructor/with-copy API.
- Remove or replace mutable lazy caches on AST nodes:
  - `JavaProgramElement.hashCode` cache removed or moved to a non-observable immutable mechanism; do not mutate nodes.
  - `PrimitiveType.arrayElementName` and `ArrayDeclaration.altNameRepresentation` caches removed (computed on demand).
  - `MethodBodyStatement.method`: preserve copy semantics via a final field set at construction/from source; resolution returns the method without mutating the node.
- Defensive-copy mutable arrays returned from AST getters (notably comments) and never expose internal mutable arrays, including `ProgramElementName` in `de.uka.ilkd.key.logic` (an AST terminal child).
- Add a JUnit test that reflects over AST syntax classes in `de.uka.ilkd.key.java.ast` plus `ProgramElementName` and `ProgramTransformer` (the AST base, whose fields are already final), excluding documented loader/matching types (`KeYJavaType`, `SourceData`), `PositionInfo` if made immutable separately, and rule metaconstruct transformer objects that carry per-run state. The test asserts every AST state field is final and public mutators are absent. Add focused copy-constructor tests proving changed children take effect while metadata/aux fields are preserved.

## Validation

- `./gradlew testClasses` compiles all modules.
- Targeted `:key.core:test` suites for Java AST, visitors, LDT term translation, and loop transformations; then broader `:key.core:test`.
- `./gradlew spotlessCheck` and `./gradlew -DENABLE_NULLNESS=true compileTestJava`.
- Grep check that no `ExtList` reference remains outside deleted file/history.

## Left to the builder

- Exact overload set of copy constructors per class (which replacement fields each transform needs).
- Internal helper shape for typed frame access and clear error messages on malformed child-result counts.
- Whether preserving comments/attached JML on transformed nodes exposes any expected-output test differences; fix without reverting immutability.
- How to handle the `MethodBodyStatement` resolved-method cache while keeping the field final.
