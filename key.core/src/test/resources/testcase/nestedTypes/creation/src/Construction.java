/**
 * Construction of inner class instances. The enclosing instance is stored before the
 * superclass constructor runs. The field initializers and instance initializers run after it.
 */
public final class Construction {
    int x;
    int[] data;
    Construction next;

    /**
     * The superclass constructor calls hook() before the initializers of Hooked run.
     */
    public final class Hooked extends ConstructionHook {
        int fromInitializer = x + 1;
        int fromBlock;
        int fromHook;

        {
            fromBlock = x + 2;
        }

        public void hook() {
            fromHook = x + 3;
        }

        /*@ public normal_behavior
          @ ensures fromInitializer == Construction.this.x + 1;
          @ ensures fromBlock == Construction.this.x + 2;
          @ ensures fromHook == Construction.this.x + 3;
          @*/
        public Hooked() {
        }

        /*@ public normal_behavior
          @ ensures fromHook == 0;
          @*/
        public Hooked(boolean hookSeesNoEnclosingInstance) {
        }
    }

    /**
     * The argument of super(...) reads a field of the enclosing instance.
     */
    public final class Argument extends ConstructionValue {
        /*@ public normal_behavior
          @ ensures value == Construction.this.x;
          @*/
        public Argument() {
            super(x);
        }

        /*@ public normal_behavior
          @ ensures value == Construction.this.x + 1;
          @*/
        public Argument(boolean wrong) {
            super(x);
        }
    }

    /**
     * A constructor parameter with the name enclosingThis.
     */
    public final class Named {
        int sum;

        /*@ public normal_behavior
          @ ensures sum == enclosingThis + Construction.this.x;
          @*/
        public Named(int enclosingThis) {
            sum = enclosingThis + x;
        }

        /*@ public normal_behavior
          @ ensures sum == enclosingThis;
          @*/
        public Named(int enclosingThis, boolean wrong) {
            sum = enclosingThis + x + 1;
        }
    }

    /**
     * Accesses through fields of the enclosing instance.
     */
    public final class Access {
        /*@ public normal_behavior
          @ requires Construction.this.data != null && Construction.this.data.length > 0;
          @ ensures Construction.this.data[0] == 7;
          @*/
        public void writeArrayElement() {
            data[0] = 7;
        }

        /*@ public normal_behavior
          @ requires Construction.this.next != null;
          @ ensures \result == Construction.this.next.x;
          @*/
        public int readThroughField() {
            return next.x;
        }
    }
}

class ConstructionHook {
    public ConstructionHook() {
        hook();
    }

    public void hook() {
    }
}

class ConstructionValue {
    int value;

    /*@ public normal_behavior
      @ ensures value == v;
      @*/
    public ConstructionValue(int v) {
        value = v;
    }
}
