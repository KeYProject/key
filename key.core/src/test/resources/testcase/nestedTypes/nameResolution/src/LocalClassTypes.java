/** A renamed local class must keep every use of its name, not only its allocations. */
public class LocalClassTypes {
    /** Declares the first C, so that the C of the other methods is renamed when hoisted. */
    public static int first() {
        class C {
        }
        C c = new C();
        return 1;
    }

    /** C is used as declared type, in a cast, in instanceof and in its own body. */
    /*@ public normal_behavior
      @ ensures \result == 2;
      @ also
      @ public normal_behavior
      @ ensures \result == 1;
      @*/
    public static int types() {
        class C {
            int v = 2;
            int value() { return C.this.v; }
        }
        C c = new C();
        Object o = c;
        if (o instanceof C) {
            return ((C) o).value();
        }
        return 0;
    }

    /** A local class named like a top-level class must not shadow it in other methods. */
    public static int declaresTopLevelName() {
        class LocalClassShadowed {
            int value() { return 1; }
        }
        return new LocalClassShadowed().value();
    }

    /*@ public normal_behavior
      @ ensures \result == 2;
      @ also
      @ public normal_behavior
      @ ensures \result == 1;
      @*/
    public static int usesTopLevelName() {
        return new LocalClassShadowed().value();
    }
}
