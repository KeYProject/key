/**
 * Names without qualifier in specifications of nested classes. A name denotes a member of the
 * innermost class that has a member of this name (JLS 6.4.1). The candidates are the class of the
 * specification and the classes that lexically enclose it. A private member is not inherited, so
 * it is no member of a subclass (JLS 8.2).
 */
public class SpecificationNames {
    private int secret;
    int level;
    static int shared;

    /*@ public normal_behavior
      @ ensures \result == secret;
      @ assignable \strictly_nothing;
      @*/
    private /*@ helper @*/ int getSecret() {
        return secret;
    }

    /*@ public normal_behavior
      @ ensures \result == secret;
      @ assignable \strictly_nothing;
      @*/
    public final /*@ helper @*/ int stored() {
        return secret;
    }

    /*@ public normal_behavior
      @ ensures \result == secret + 100;
      @ assignable \strictly_nothing;
      @*/
    public /*@ helper @*/ int shifted() {
        return secret + 100;
    }

    /**
     * A subclass of the enclosing class. It does not inherit secret and getSecret(), so the
     * names denote the members of the enclosing instance. It inherits stored(), which reads the
     * field of the object itself.
     */
    public final class Sub extends SpecificationNames {
        /*@ public normal_behavior
          @ ensures \result == secret;
          @*/
        public int privateField() {
            return secret;
        }

        /*@ public normal_behavior
          @ ensures \result == secret;
          @*/
        public int privateFieldWrong() {
            return stored();
        }

        /*@ public normal_behavior
          @ ensures \result == getSecret();
          @*/
        public int privateMethod() {
            return getSecret();
        }

        /*@ public normal_behavior
          @ ensures \result == getSecret();
          @*/
        public int privateMethodWrong() {
            return stored();
        }
    }

    /**
     * A class two levels inside. The class Mid between does not inherit secret and getSecret(),
     * so the names denote the members of the outermost instance. Mid inherits stored().
     */
    public class Mid extends SpecificationNames {
        public final class In {
            /*@ public normal_behavior
              @ ensures \result == secret;
              @*/
            public int privateFieldTwoLevels() {
                return secret;
            }

            /*@ public normal_behavior
              @ ensures \result == secret;
              @*/
            public int privateFieldTwoLevelsWrong() {
                return stored();
            }

            /*@ public normal_behavior
              @ ensures \result == getSecret();
              @*/
            public int privateMethodTwoLevels() {
                return secret;
            }

            /*@ public normal_behavior
              @ ensures \result == getSecret();
              @*/
            public int privateMethodTwoLevelsWrong() {
                return stored();
            }
        }
    }

    /**
     * An inner class without superclass. The method shifted() is a member of the enclosing
     * class only.
     */
    public final class Plain {
        /*@ public normal_behavior
          @ ensures \result == shifted();
          @*/
        public int outerMethod() {
            return shifted();
        }

        /*@ public normal_behavior
          @ ensures \result == shifted() + 1;
          @*/
        public int outerMethodWrong() {
            return shifted();
        }
    }

    /**
     * A static nested class. The static field of the enclosing class is in scope.
     */
    public static class StaticNested {
        /*@ public normal_behavior
          @ ensures \result == shared;
          @*/
        public int staticField() {
            return shared;
        }

        /*@ public normal_behavior
          @ ensures \result == shared + 1;
          @*/
        public int staticFieldWrong() {
            return shared;
        }
    }

    /**
     * An inner class whose superclass declares a private field level. This field hides the
     * public field level of the class above (JLS 8.3) and is not inherited (JLS 8.2), so the
     * inner class has no member with this name. The name denotes the field of the enclosing
     * class.
     */
    public final class Hiding extends SpecificationNamesHiding {
        /*@ public normal_behavior
          @ ensures \result == level;
          @*/
        public int hiddenField() {
            return SpecificationNames.this.level;
        }

        /*@ public normal_behavior
          @ ensures \result == level;
          @*/
        public int hiddenFieldWrong() {
            return ((SpecificationNamesTop) this).level;
        }
    }

    /**
     * A nested class with a private field. A private member is accessible in the whole
     * top-level class that contains its declaration (JLS 6.6.1).
     */
    public static final class Box {
        private int content;
    }

    /*@ public normal_behavior
      @ ensures \result == b.content;
      @*/
    public int privateOfNested(Box b) {
        return b.content;
    }

    /*@ public normal_behavior
      @ ensures \result == b.content + 1;
      @*/
    public int privateOfNestedWrong(Box b) {
        return b.content;
    }
}

class SpecificationNamesTop {
    public int level;
}

class SpecificationNamesHiding extends SpecificationNamesTop {
    private int level;
}
