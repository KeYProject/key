/**
 * Constructors of inner classes that use the enclosing instance. With the setting
 * finalFields:immutable KeY accepts a constructor only if it passes the object under construction
 * to no other code, reads none of its final fields and calls no method on it that can be
 * overridden. The enclosing instance is another object (JLS 15.8.4), so the constructors below
 * are accepted.
 */
public class ConstructionFinal {
    final int c;

    public ConstructionFinal(int c) {
        this.c = c;
    }

    /*@ public normal_behavior
      @ ensures \result == c + 1;
      @ assignable \strictly_nothing;
      @*/
    public /*@ helper @*/ int next() {
        return c + 1;
    }

    /*@ public normal_behavior
      @ ensures \result == o.c;
      @ assignable \strictly_nothing;
      @*/
    public static int valueOf(ConstructionFinal o) {
        return o.c;
    }

    public class Slot {
        /*@ public normal_behavior
          @ ensures true;
          @ assignable \nothing;
          @*/
        public Slot() {
        }

        /*@ public normal_behavior
          @ ensures \result == ConstructionFinal.this.c;
          @ assignable \strictly_nothing;
          @*/
        public final int outerValue() {
            return c;
        }
    }

    /**
     * The receiver of next() is the enclosing instance, because only the enclosing class has
     * the method as a member (JLS 15.12.1). The method can be overridden.
     */
    public class Call {
        final int f;

        /*@ public normal_behavior
          @ ensures f == ConstructionFinal.this.c + 1;
          @*/
        public Call() {
            f = next();
        }

        /*@ public normal_behavior
          @ ensures f == ConstructionFinal.this.c;
          @*/
        public Call(boolean wrong) {
            f = next();
        }
    }

    /**
     * The receiver of next() is written as a qualified this.
     */
    public class CallOnQualifiedThis {
        final int f;

        /*@ public normal_behavior
          @ ensures f == ConstructionFinal.this.c + 1;
          @*/
        public CallOnQualifiedThis() {
            f = ConstructionFinal.this.next();
        }

        /*@ public normal_behavior
          @ ensures f == ConstructionFinal.this.c;
          @*/
        public CallOnQualifiedThis(boolean wrong) {
            f = ConstructionFinal.this.next();
        }
    }

    /**
     * The simple name c is a final field of the enclosing instance.
     */
    public class FinalField {
        final int f;

        /*@ public normal_behavior
          @ ensures f == ConstructionFinal.this.c;
          @*/
        public FinalField() {
            f = c;
        }

        /*@ public normal_behavior
          @ ensures f == ConstructionFinal.this.c + 1;
          @*/
        public FinalField(boolean wrong) {
            f = c;
        }
    }

    /**
     * The final field of the enclosing instance is read through a qualified this.
     */
    public class FinalFieldOfQualifiedThis {
        final int f;

        /*@ public normal_behavior
          @ ensures f == ConstructionFinal.this.c;
          @*/
        public FinalFieldOfQualifiedThis() {
            f = ConstructionFinal.this.c;
        }

        /*@ public normal_behavior
          @ ensures f == ConstructionFinal.this.c + 1;
          @*/
        public FinalFieldOfQualifiedThis(boolean wrong) {
            f = ConstructionFinal.this.c;
        }
    }

    /**
     * The enclosing instance is an argument of a method call.
     */
    public class Argument {
        final int f;

        /*@ public normal_behavior
          @ ensures f == ConstructionFinal.this.c;
          @*/
        public Argument() {
            f = valueOf(ConstructionFinal.this);
        }

        /*@ public normal_behavior
          @ ensures f == ConstructionFinal.this.c + 1;
          @*/
        public Argument(boolean wrong) {
            f = valueOf(ConstructionFinal.this);
        }
    }

    /**
     * The enclosing instance of the new Slot is the enclosing instance of the object under
     * construction, because the enclosing class has Slot as a member (JLS 15.9.2).
     */
    public class CreationOfSibling {
        final int f;

        /*@ public normal_behavior
          @ ensures f == ConstructionFinal.this.c;
          @*/
        public CreationOfSibling() {
            Slot s = new Slot();
            f = s.outerValue();
        }

        /*@ public normal_behavior
          @ ensures f == ConstructionFinal.this.c + 1;
          @*/
        public CreationOfSibling(boolean wrong) {
            Slot s = new Slot();
            f = s.outerValue();
        }
    }
}
