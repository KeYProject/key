/*
 * This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2,
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later
 */
/// # Java AST Package
///
/// Java AST used by KeY's loader, transformations, and proof rules. Nodes are strictly immutable
/// syntax values due to sharing of data struture:
/// transformations create replacement nodes instead of mutating existing ones.
///
/// ## Layout
///
/// - Root interfaces/classes (`ProgramElement`, `JavaProgramElement`,
/// `JavaNonTerminalProgramElement`, `Statement`, `Expression`) define matching, positions,
/// comments, traversal, and equality.
/// - `declaration/`, `expression/` (with `literal/`, `operator/`), `reference/`, `statement/`,
/// `annotation/`, `ccatch/` contain concrete Java syntax nodes.
/// - `abstraction/` contains type-model values and `KeYJavaType` (a mutable loader-time type and
/// an intentional immutability exception, like `SourceData`).
/// - `PositionInfo` and `Position` carry source locations, including the parent class URI used by
/// loop-invariant lookup. Preserve them unless a transformation explicitly requires an undefined
/// position.
/// - Visitors and transformations live in `de.uka.ilkd.key.java.visitor` and
/// `de.uka.ilkd.key.rule.metaconstruct`; factories live in
/// `de.uka.ilkd.key.java.KeYJavaASTFactory`.
///
/// ## Immutability Contract
///
/// - All AST node state fields must be `final`; public void setters and mutation methods are
/// forbidden.
/// - Do not use array-typed fields (for example `Comment[]`); store AST state in `ImmutableList`
/// and defensively copy mutable inputs and outputs.
/// - Do not add lazy-mutation caches to nodes (for example, cached hashes or resolved methods).
/// Compute derived values on demand instead.
/// Exception is hashCode.
/// - `AstImmutabilityTest` reflects over this package, `ProgramElementName`, and
/// `ProgramTransformer`. Keep it passing when adding or changing node classes.
///
/// ## Constructors and Metadata
///
/// - Provide a typed canonical constructor taking explicit children and typed metadata
/// (`PositionInfo`, `List<Comment>`, attached JML, flags, kinds, dimensions) instead
/// of an untyped argument list.
/// - Provide copy constructors of the form `X(X source, <replacement fields>)` for nodes rebuilt
/// by visitors. They must carry over metadata and auxiliary state not replaced by arguments:
/// position, comments, attached JML, flags, dimensions, resolved methods, and derived invariants
/// such as `StatementBlock` prefix length / inner-most method frame.
/// - Add a position-taking overload when a transformation must reset `PositionInfo`; otherwise use
/// `CreatingASTVisitor.positionOf`.
/// - When rebuilding a `VariableSpecification`, derive its `KeYJavaType` from the (possibly
/// replaced) `IProgramVariable`, not from the original node. Otherwise structural equality with
/// loop specs breaks and loop invariants are lost during loop transformations.
/// - Keep nested-node invariants consistent with newly supplied children rather than copying stale
/// derived state.
///
/// ## Visitors and Transformations
///
/// - Extend `CreatingASTVisitor` (or the appropriate `JavaASTVisitor`) and implement the matching
/// `visit` dispatch on new nodes.
/// - `CreatingASTVisitor` uses `ChangeFrame`, an ordered list of typed child results plus a
/// changed flag. Read results by explicit index and expected type (`child`, `optionalChild`,
/// `elements`, `statements`, `expressions`); a frame may hold zero, one, or several results per
/// original child because list containers can expand or collapse children. Never scan by runtime
/// class or use `Object` bags.
/// - If the frame did not change, delegate to `doDefaultAction(x)` so unchanged nodes are reused.
/// If it changed, build a replacement with the copy/canonical constructor and mark the frame
/// changed.
/// - Use `positionOf(x)`, `commentsOf(x)`, and `attachedJmlOf(x)` so `preservesPositionInfo` is
/// honored. Preserve metadata explicitly; it is not carried implicitly through child results.
/// - Hook transformations that depend on other AST structures through the visitor's override
/// points (for example `performActionOnLoopInvariant`, `performActionOnLoopContract`, and
/// block-contract hooks), not by mutating source nodes or registering side effects inside AST
/// constructors.
/// - Loop specifications are keyed by structural loop equality including source position/line.
/// Rebuilding a loop with a lost, reset, or mismatched position or child representation can
/// silently prevent `loopScopeInvDia` from finding its invariant. Verify actual proof behavior
/// for loop transformations, not only unit-level structure.
///
/// ## Equality and Matching
///
/// - `JavaProgramElement` equality compares node class; non-terminal nodes compare child count and
/// children recursively. `computeHashCode()` must remain consistent with `equals` and use all
/// children, while keeping the class in the hash.
/// - `match` methods implement pattern matching against `SourceData`
/// - Source positions are metadata
package de.uka.ilkd.key.java.ast;
