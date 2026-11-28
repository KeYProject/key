# JLS SE 25 anchors for KeY Java taclets

Use these sections as the starting point. Always read the rule body first; a
rule may implement only one step of the section (for example an evaluation-order
decomposition rather than the whole assignment).

Base URL: `https://docs.oracle.com/javase/specs/jls/se25/html/`

| KeY construct / rule prefix | JLS section | Full anchor |
| --- | --- | --- |
| simple assignment, `assignment`, `assignment_array2` | 15.26.1 Simple Assignment Operator | `jls-15.html#jls-15.26.1` |
| compound assignment, `compound_assignment_*`, `*_op_*` | 15.26.2 Compound Assignment Operators | `jls-15.html#jls-15.26.2` |
| postfix increment / decrement | 15.14.2 Postfix Increment Operator `++`, 15.14.3 Postfix Decrement Operator `--` | `jls-15.html#jls-15.14.2`, `jls-15.html#jls-15.14.3` |
| prefix increment / decrement | 15.15.1 Prefix Increment Operator `++`, 15.15.2 Prefix Decrement Operator `--` | `jls-15.html#jls-15.15.1`, `jls-15.html#jls-15.15.2` |
| array creation and access | 15.10.1-15.10.4, 10.5 | `jls-15.html#jls-15.10.3`, `jls-10.html#jls-10.5` |
| class instance creation, `instanceCreation*` | 15.9 Class Instance Creation Expressions, 15.9.4, 12.5 | `jls-15.html#jls-15.9`, `jls-15.html#jls-15.9.4`, `jls-12.html#jls-12.5` |
| array creation with initializers | 10.6 Array Initializers, 15.10.1-15.10.2 | `jls-10.html#jls-10.6`, `jls-15.html#jls-15.10.1` |
| field access | 15.11 Field Access Expressions | `jls-15.html#jls-15.11` |
| method invocation, `methodCall*`, `staticMethodCall*`, `passiveMethodCall*`, `methodBodyExpand` | 15.12 Method Invocation Expressions | `jls-15.html#jls-15.12` |
| casts, `reference_type_cast`, `compound_*_cast_expression` | 15.16 Cast Expressions | `jls-15.html#jls-15.16` |
| `instanceof`, `instanceof_eval`, `dynamic_type_for_null` | 15.20.2 The instanceof Operator | `jls-15.html#jls-15.20.2` |
| equality and inequality, `*equality*`, `*inequality*` | 15.21 Equality Operators | `jls-15.html#jls-15.21` |
| numerical comparison, `*_than_comparison_*` | 15.20.1 Numerical Comparison Operators | `jls-15.html#jls-15.20.1` |
| arithmetic, `compound_multiplication_*`, `compound_division_*`, `compound_modulo_*`, `compound_addition_*`, `compound_subtraction_*` | 15.17, 15.18 | `jls-15.html#jls-15.17`, `jls-15.html#jls-15.18` |
| shifts, `compound_shift*`, `compound_unsigned_shift*` | 15.19 Shift Operators | `jls-15.html#jls-15.19` |
| Java integer overflow, `expand_*Jint`, `translateJava*Int/Long` | 4.2.2 Integer Operations, 15.17-15.19 | `jls-4.html#jls-4.2.2`, `jls-15.html#jls-15.17` |
| numeric promotion | 5.6 Numeric Promotions | `jls-5.html#jls-5.6` |
| widening / narrowing conversion | 5.1.2, 5.1.3 | `jls-5.html#jls-5.1.2`, `jls-5.html#jls-5.1.3` |
| Java floating-point arithmetic, `*Float`, `*Double` | 4.2.3, 15.4, 15.17-15.18 | `jls-4.html#jls-4.2.3`, `jls-15.html#jls-15.4` |
| String concatenation / String library operations | 15.18.1 for concatenation; use the Java SE 25 `java.lang.String` API for methods | `jls-15.html#jls-15.18.1`, `https://docs.oracle.com/en/java/javase/25/docs/api/java.base/java/lang/String.html` |
| bitwise/logical operators, `compound_binary_*`, `compound_invert_bits` | 15.22 Bitwise and Logical Operators | `jls-15.html#jls-15.22` |
| evaluation order, `eval_order_*`, `iterated_assignments_*` | 15.7 Evaluation Order | `jls-15.html#jls-15.7` |
| `if` statement | 14.9 The if Statement | `jls-14.html#jls-14.9` |
| `assert` statement | 14.10 The assert Statement | `jls-14.html#jls-14.10` |
| `switch` statement | 14.11 The switch Statement | `jls-14.html#jls-14.11` |
| `while` statement | 14.12 The while Statement | `jls-14.html#jls-14.12` |
| `do` statement | 14.13 The do Statement | `jls-14.html#jls-14.13` |
| basic `for` statement | 14.14.1 The basic for Statement | `jls-14.html#jls-14.14.1` |
| enhanced `for` statement | 14.14.2 The enhanced for statement | `jls-14.html#jls-14.14.2` |
| `break` statement | 14.15 The break Statement | `jls-14.html#jls-14.15` |
| `continue` statement | 14.16 The continue Statement | `jls-14.html#jls-14.16` |
| `return` statement | 14.17 The return Statement | `jls-14.html#jls-14.17` |
| `throw` statement | 14.18 The throw Statement | `jls-14.html#jls-14.18` |
| `try`, `catch`, `finally` | 14.20 The try Statement | `jls-14.html#jls-14.20` |
| `synchronized` statement | 14.19 The synchronized Statement | `jls-14.html#jls-14.19` |
| labeled statements and blocks | 14.7 Labeled Statements, 14.2 Blocks | `jls-14.html#jls-14.7` |
| local variable declarations | 14.4 Local Variable Declaration Statements, 4.12 | `jls-14.html#jls-14.4` |
| empty statement | 14.6 The Empty Statement | `jls-14.html#jls-14.6` |
| class initialization predicates, `class_*`, `initialized_*`, `superclasses_*`, `erroneous_*` | 12.4 Initialization of Classes and Interfaces | `jls-12.html#jls-12.4` |
| active use / static initialization, `activeUse*` | 12.4.1 When Initialization Occurs | `jls-12.html#jls-12.4.1` |
| runtime exceptions and abrupt completion | 11.1.1, 11.3 | `jls-11.html#jls-11.1.1`, `jls-11.html#jls-11.3` |
| array store checks, `array_self_reference*`, `array_store_*`, `null_can_always_be_stored_*` | 10.5 Array Store Exception, 15.26.1 | `jls-10.html#jls-10.5` |
