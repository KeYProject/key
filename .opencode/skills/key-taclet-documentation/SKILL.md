---
name: Key Taclet Documentation
description: Use when adding, reviewing, or checking documentation for KeY taclets in `.key` rule files, especially Java-semantics rules in `javaRules.key` or `java5.key`, or when a taclet needs a `DOC_COMMENT` with JLS references and match/replace examples.
---

# Key Taclet Documentation

## Overview

KeY taclets can carry human-readable documentation in a `DOC_COMMENT`, which the
lexer defines as `/*! ... */`. The parser attaches a `DOC_COMMENT` to the taclet
whose name follows it, stores it in the `MetaSpace`, and the GUI shows it in the
Info view. This skill fixes the house style for Java-semantics taclets: a short
statement of the modelled Java behavior, an authoritative JLS link, and a
concrete match/replace example.

## Scope

Document a taclet when its application models observable Java language behavior:

- statements: blocks, labels, declarations, `if`, `switch`, `break`, `continue`,
  `return`, `throw`, `try`/`catch`/`finally`, `synchronized`, enhanced `for`;
- expressions: assignment, field/array access and update, casts, `instanceof`,
  comparisons, method calls, increment/decrement, compound assignment;
- supporting runtime semantics: evaluation order, array-store checks, class
  initialization predicates, and the runtime-exception variants of the above.

Do **not** document pure JavaDL bookkeeping here. Examples of rules to skip:
modality distribution (`box_*`, `diamond_*`, `same_boxes_*`, `same_diamonds_*`,
`boxToDiamond`, `diamondToBox`, `emptyModality*`), `deleteMergePoint`,
`condition*`, `insert_constant_value`, `delete_unnecessary_cast`,
`remove_parentheses_*`, `elim_double_block*`, and JavaCard-only rules such as
`*JavaCardTransaction*` or `getJavaCardTransient`. If a rule has no honest JLS
anchor, skip it rather than inventing one.

Rules that are commented out cannot carry a `DOC_COMMENT`. Document them with an
ordinary block comment above the commented-out code, using the same prose, JLS
link and fenced examples, and state why the rule is currently commented out (for
example, a referenced issue or an active replacement). Do not describe them as
disabled unless an actual taclet option or rule setting disables them.

## Required shape

Place the `DOC_COMMENT` immediately above the taclet name, at the same
indentation. Existing section banners and ordinary comments may stay above it.
The grammar accepts `doc = DOC_COMMENT?` directly before the name, including the
optional option list:

````key
    /*!
    <One to three sentences describing the Java behavior and its side
    conditions, including the relevant exception behavior.>

    [JLS §<section> (<section title>)](https://docs.oracle.com/javase/specs/jls/se25/html/jls-<chapter>.html#jls-<section>)

    Matches:

    ```java
    <short source-level program pattern>
    ```

    Replaces:

    ```java
    <short source-level result>
    ```
    */
    tacletName {
        \find(...)
        \replacewith(...)
    };
````

The prose paragraph is **one to three sentences**. The JLS line and the two
example blocks are not prose sentences. Use a Markdown JLS SE 25 link of the form
`[JLS §<section> (<section title>)](https://docs.oracle.com/javase/specs/jls/se25/html/jls-<chapter>.html#jls-<section>)`.
Typical section anchors for KeY rules are collected in
[`references/jls-map.md`](references/jls-map.md). For rules that model a
`java.lang` library method rather than a language construct, link the Java SE 25
Javadoc (`https://docs.oracle.com/en/java/javase/25/docs/api/...`) instead of
inventing a JLS section.

The documentation is Markdown. Put each fragment in its own fenced code block
tagged `java`; a bare label or an inline fragment after `Matches:` is not
enough. `Matches:` shows the source-level program fragment the rule consumes;
`Replaces:` shows what the fragment becomes. Use Java syntax unless the
replacement is a JavaDL update or modality, in which case show the
update/modality explicitly. Use `...` for surrounding statements. Prefer
source-level names such as `x = e;` over internal schema variables such as
`#loc = #se;` unless the schema variable itself is the point.

## Worked examples

Simple assignment:

````key
    /*!
    Symbolically executes a simple assignment by storing the value of the
    right-hand side in the left-hand variable and recording that effect as an
    update in front of the postcondition (JLS §15.26.1).

    [JLS §15.26.1 (Simple Assignment Operator)](https://docs.oracle.com/javase/specs/jls/se25/html/jls-15.html#jls-15.26.1)

    Matches:

    ```java
    x = e;
    ```

    Replaces:

    ```java
    {x := e} ... (postcondition)
    ```
    */
    assignment {
        \find(\modality{#allmodal}{.. #loc = #se; ...}\endmodality (post))
        \replacewith({#loc := #se}\modality{#allmodal}{.. ...}\endmodality (post))
        \heuristics(simplify_prog, simplify_prog_subset)
    };
````

A branching rule with exception behavior:

````key
    /*!
    Reduces a throw statement inside a try block to the matching catch clause,
    or rethrows it when no clause matches; throwing null raises a
    NullPointerException (JLS §14.18, §11.1.1).

    [JLS §14.18 (The throw Statement)](https://docs.oracle.com/javase/specs/jls/se25/html/jls-14.html#jls-14.18)

    Matches:

    ```java
    try { throw e; } catch (T x) { body }
    ```

    Replaces:

    ```java
    if (e instanceof T) { T x = (T) e; body } else { throw e; }
    ```
    */
    tryCatchThrow {
        ...
    };
````

## Variants and duplicate names

`javaRules.key` defines many rules repeatedly under different `\rules(...)`
option sets (for example `runtimeExceptions:allow`, `:ban`, `:ignore`, or
`finalFields:onHeap` / `:immutable`). Document every active definition. Make each
doc self-contained and mention the variant only when it changes behavior.

The `MetaSpace` key for a taclet is just its name, so the last definition in file
order supplies the documentation shown in the Info view. Keep variants
consistent, and make sure the final definition's documentation is complete and
does not describe behavior that only an earlier variant has.

For families of near-identical rules, such as `compound_assignment_op_*`,
`eval_order_*`, and the comparison variants, keep the shape but name the actual
operator and show the real operand order. Do not paste one paragraph unchanged
across an entire family.

## Workflow

1. Inventory the rule file:

   ```sh
   python3 .opencode/skills/key-taclet-documentation/scripts/taclet_docs.py list \
     key.core/src/main/resources/de/uka/ilkd/key/proof/rules/javaRules.key \
     key.core/src/main/resources/de/uka/ilkd/key/proof/rules/java5.key
   ```

2. Work in batches by language construct. For each selected rule, read the
   actual `\find` and `\replacewith`, find the JLS section that specifies the
   behavior, then write the doc using the template above.

3. Insert the doc directly above the rule name. Do not move or delete the
   existing section banners.

4. Check the batch. Put the taclet names in a file, one per line, then run:

   ```sh
   python3 .opencode/skills/key-taclet-documentation/scripts/taclet_docs.py check \
     --names /tmp/batch.txt \
     key.core/src/main/resources/de/uka/ilkd/key/proof/rules/javaRules.key
   ```

   The checker verifies the doc is attached, the JLS SE 25 URL is present, both
   `Matches:` and `Replaces:` exist, and the prose has one to three sentences.

5. Confirm the rule base still parses (this test loads the default profile,
   including `javaRules.key`):

   ```sh
   ./gradlew :key.core:test --tests "de.uka.ilkd.key.nparser.TestTacletEquality"
   ```

## Common mistakes

| Mistake | Fix |
| --- | --- |
| `/** ... */` or `// ...` above the rule | Only `/*! ... */` becomes a `DOC_COMMENT`. |
| Doc placed after `tacletName {` or inside the body | Place it before the name; the grammar binds only a preceding `DOC_COMMENT`. |
| Paragraph longer than three sentences | Move detail into the example or remove it; keep the prose to the modelled behavior. |
| Example is inline after `Matches: x = e;` | Put the fragment in a fenced `java` block on the following lines. |
| Example copies the whole `\find`/`\replacewith` | Show a short source-level fragment with `...` for context. |
| Example uses only `#schema` names | Show the Java-level match and replacement; use `#` names only when necessary. |
| Link points at the wrong JLS section | Read the rule body first, then follow the section that specifies that construct or failure mode. |
| Same doc repeated for allow/ban/ignore without checking | Read each variant; state the exception behavior that actually differs. |
