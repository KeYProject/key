/**
 * Constructors with a variable arity parameter. The trailing arguments of a call are collected
 * in an array (JLS 15.12.4.2). The normal form of a constructor of an inner class receives the
 * enclosing instance as its first parameter, so the variable arity parameter stays the last one.
 */
public class VariableArity {

    /**
     * An inner class with a variable arity constructor.
     */
    public class Inner {
        int n;

        public Inner(int... xs) {
            n = xs.length;
        }
    }

    /*@ public normal_behavior
      @ ensures \result == 2;
      @*/
    public static int topLevel() {
        VariableArityTop p = new VariableArityTop(1, 2);
        return p.n;
    }

    /*@ public normal_behavior
      @ ensures \result == 0;
      @*/
    public static int topLevelWrong() {
        VariableArityTop p = new VariableArityTop(1, 2);
        return p.n;
    }

    /*@ public normal_behavior
      @ ensures \result == 302;
      @*/
    public static int inner() {
        VariableArity o = new VariableArity();
        Inner a = o.new Inner(1, 2, 3);
        Inner b = o.new Inner();
        Inner c = o.new Inner(new int[] { 1, 2 });
        return a.n * 100 + b.n * 10 + c.n;
    }

    /*@ public normal_behavior
      @ ensures \result == 0;
      @*/
    public static int innerWrong() {
        VariableArity o = new VariableArity();
        Inner a = o.new Inner(1, 2, 3);
        Inner b = o.new Inner();
        Inner c = o.new Inner(new int[] { 1, 2 });
        return a.n * 100 + b.n * 10 + c.n;
    }
}

/** A top-level class with a variable arity constructor. */
class VariableArityTop {
    int n;

    VariableArityTop(int... xs) {
        n = xs.length;
    }
}
