// noException: true
// verbose: true

// Positive control for the `\bsum` quantifier: JMLtk parses the ensures clause and the direct
// AST translation must accept `\bsum` verbatim. `\bsum` uses the bounded range form
// `(\bsum <type> <var>; from; to; summand)`; it is a KeY extension that is accepted (and
// flagged deprecated with a warning) by the JML term translation.
//
// NB: `\bsum` must NOT use the `\sum`-style single-expression form
// `(\bsum int i; 0 <= i && i < a.length; a[i])` — that does not match KeY's `bsumterm`
// form and fails loudly, which is the correct (guarded) behavior.

class BsumClause {

    /*@ public normal_behavior
      @   ensures \result == (\bsum int i; 0; a.length; a[i]);
      @*/
    int bsumAll(int[] a) {
        int s = 0;
        for (int i = 0; i < a.length; i++) {
            s += a[i];
        }
        return s;
    }
}
