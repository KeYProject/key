/**
 * Name resolution in nested classes. A simple name denotes the member of the innermost class
 * that declares or inherits it (JLS 6.4.1). The same holds for names in JML.
 */
public class Scopes {
    int x;
    int y;
    int count;
    static int shared;

    /*@ public normal_behavior
      @ ensures \result == shared;
      @ assignable \strictly_nothing;
      @*/
    public static int shared() {
        return shared;
    }

    /**
     * An inner class with a superclass. The field x inherited from ScopesBase and the field y
     * declared here hide the fields of the enclosing class.
     */
    public final class Inner extends ScopesBase {
        int y;

        /*@ public normal_behavior
          @ ensures \result == ((ScopesBase) this).x;
          @*/
        public int inheritedField() {
            return x;
        }

        /*@ public normal_behavior
          @ ensures \result == Scopes.this.x;
          @*/
        public int inheritedFieldWrong() {
            return x;
        }

        /*@ public normal_behavior
          @ ensures \result == this.y;
          @*/
        public int ownField() {
            return y;
        }

        /*@ public normal_behavior
          @ ensures \result == Scopes.this.y;
          @*/
        public int ownFieldWrong() {
            return y;
        }

        /*@ public normal_behavior
          @ ensures \result == y;
          @*/
        public int parameter(int y) {
            return y;
        }

        /*@ public normal_behavior
          @ ensures \result == Scopes.this.y;
          @*/
        public int qualifiedOuterField() {
            return Scopes.this.y;
        }

        /*@ public normal_behavior
          @ ensures \result == Scopes.shared;
          @*/
        public int outerStaticField() {
            return shared;
        }

        /*@ public normal_behavior
          @ ensures \result == x;
          @*/
        public int inheritedFieldInSpec() {
            return ((ScopesBase) this).x;
        }

        /*@ public normal_behavior
          @ ensures \result == x;
          @*/
        public int inheritedFieldInSpecWrong() {
            return Scopes.this.x;
        }

        /*@ public normal_behavior
          @ ensures \result == count;
          @*/
        public int outerFieldInSpec() {
            return Scopes.this.count;
        }

        /*@ public normal_behavior
          @ ensures \result == count + 1;
          @*/
        public int outerFieldInSpecWrong() {
            return Scopes.this.count;
        }

        /*@ public normal_behavior
          @ ensures \result == shared + shared();
          @*/
        public int outerStaticsInSpec() {
            return shared + shared();
        }
    }

    /**
     * An inner class that extends its enclosing class. The inherited field count hides the
     * field of the enclosing instance.
     */
    public final class Derived extends Scopes {
        /*@ public normal_behavior
          @ ensures \result == this.count;
          @*/
        public int inheritedFromOuterClass() {
            return count;
        }

        /*@ public normal_behavior
          @ ensures \result == Scopes.this.count;
          @*/
        public int inheritedFromOuterClassWrong() {
            return count;
        }
    }

    /**
     * A static nested class. It calls a static method of the enclosing class in Java and in
     * JML without a qualifier.
     */
    public static final class Nested {
        /*@ public normal_behavior
          @ ensures \result == shared();
          @*/
        public int outerStaticMethodInSpec() {
            return shared();
        }

        /*@ public normal_behavior
          @ ensures \result == shared() + 1;
          @*/
        public int outerStaticMethodInSpecWrong() {
            return shared();
        }
    }

    /**
     * An interface with a constant. Its member class uses the constant without a qualifier.
     */
    public interface Rates {
        int BASE = 40;

        final class Table {
            /*@ public normal_behavior
              @ ensures \result == 42;
              @*/
            public int basePlusTwo() {
                return BASE + 2;
            }

            /*@ public normal_behavior
              @ ensures \result == 41;
              @*/
            public int basePlusTwoWrong() {
                return BASE + 2;
            }
        }
    }
}

class ScopesBase {
    int x;
}
