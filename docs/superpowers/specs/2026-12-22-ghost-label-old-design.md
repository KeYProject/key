# Ghost Labels and `\old(label, expr)` Design

## Goal

Replace the need for using a heap term with `\at(expr, heap)` when referring to an earlier program
state: JML method bodies may contain ghost label statements, and JML expressions may use
`\old(label_name, expr)` to evaluate `expr` using the heap and local variables from the point of
that label.

## Syntax

- A method-level JML comment containing `label_name:` is a ghost label statement. It is a no-op
  in the Java program and marks the program point immediately before the following statement.
- `\old(label_name, expr)` is a labeled old expression. Unlabeled `\old(expr)` is unchanged.
- The existing two-argument `\at(expr, heap)` is left unchanged for compatibility.

## Semantics and implementation

- A method may not contain two ghost labels with the same name.
- For each ghost label, create fresh ghost snapshot variables for all heaps and all parameters and
  local variables visible at the label. Store the mapping `original variable -> snapshot variable`
  in the specification repository, keyed both by the label statement and by method + label name.
- Add a built-in `GhostLabelRule` that removes the active `GhostLabelStatement` and applies a
  parallel update snapshotting all current values into the snapshot variables.
- When translating `\old(label, expr)`, translate `expr` in the normal context and replace every
  occurrence of a mapped program variable/heap term with its snapshot term, analogous to
  `\old(expr)` for method-entry remembrance variables.

## Integration points

- JML grammar/lexer and `TextualTranslator` produce a `TextualJMLLabelStatement`.
- `JMLTransformer` turns it into a javaparser marker statement; `JP2KeYConverter` creates a
  `GhostLabelStatement` Java AST node.
- AST visitors, program-variable collection/renaming, pretty printing, and the Java profile /
  symbolic-execution macro know about `GhostLabelStatement` and `GhostLabelRule`.
- JML translation context carries the method's ghost-label snapshot maps so assertions, contracts,
  loop specs, and set statements all support `\old(label, expr)`.
