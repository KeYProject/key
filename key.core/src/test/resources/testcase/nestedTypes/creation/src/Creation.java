/**
 * Instance creation of inner classes. The enclosing instance of an unqualified creation is the
 * innermost enclosing instance whose class declares or inherits the created class
 * (JLS 15.9.2). A qualified creation o.new C() evaluates o first and throws a
 * NullPointerException if o is null (JLS 15.9.4). The arguments are evaluated after this check.
 */
public class Creation {
    int v;
    int count;
    /*@ nullable @*/ Creation next;
    /*@ nullable @*/ Creation[] all;

    /**
     * An inner class. Its constructor reads a field of the enclosing instance.
     */
    public final class Box {
        int seen;

        public Box() {
            seen = v;
        }

        /**
         * An inner class of an inner class.
         */
        public final class Slot {
            int n;

            public Slot() {
                n = seen;
            }

            /*@ public normal_behavior
              @ ensures \result == Box.this.seen;
              @*/
            public int slotFromSlot() {
                Slot s = new Slot();
                return s.n;
            }

            /*@ public normal_behavior
              @ ensures \result == Box.this.seen + 1;
              @*/
            public int slotFromSlotWrong() {
                Slot s = new Slot();
                return s.n;
            }
        }

        /*@ public normal_behavior
          @ ensures \result == this.seen;
          @*/
        public int slotFromBox() {
            Slot s = new Slot();
            return s.n;
        }

        /*@ public normal_behavior
          @ ensures \result == Creation.this.v;
          @*/
        public int boxFromBox() {
            Box b = new Box();
            return b.seen;
        }

        /*@ public normal_behavior
          @ ensures \result == this.seen + 1;
          @*/
        public int boxFromBoxWrong() {
            Box b = new Box();
            return b.seen;
        }
    }

    /*@ public normal_behavior
      @ ensures \result == this.v;
      @*/
    public int onThis() {
        Box b = this.new Box();
        return b.seen;
    }

    /*@ public normal_behavior
      @ requires o != null && o.next != null;
      @ ensures \result == o.next.v;
      @*/
    public static int onField(Creation o) {
        Box b = o.next.new Box();
        return b.seen;
    }

    /*@ public normal_behavior
      @ requires o != null && o.all != null && o.all.length > 0 && o.all[0] != null;
      @ ensures \result == o.all[0].v;
      @*/
    public static int onArrayElement(Creation o) {
        Box b = o.all[0].new Box();
        return b.seen;
    }

    /*@ public exceptional_behavior
      @ requires o != null && o.all != null && o.all.length > 0 && o.all[0] == null;
      @ signals_only NullPointerException;
      @*/
    public static int onNullArrayElement(Creation o) {
        Box b = o.all[0].new Box();
        return b.seen;
    }

    /*@ public normal_behavior
      @ requires o instanceof Creation;
      @ ensures \result == ((Creation) o).v;
      @*/
    public static int onCast(Object o) {
        Box b = ((Creation) o).new Box();
        return b.seen;
    }

    /*@ public exceptional_behavior
      @ requires o != null && !(o instanceof Creation);
      @ signals_only ClassCastException;
      @*/
    public static int onFailingCast(Object o) {
        Box b = ((Creation) o).new Box();
        return b.seen;
    }

    /*@ public normal_behavior
      @ requires o != null;
      @ ensures true;
      @*/
    public static void discard(/*@ nullable @*/ Creation o) {
        o.new Box();
    }

    /*@ public exceptional_behavior
      @ requires o == null;
      @ signals_only NullPointerException;
      @*/
    public static void discardOnNull(/*@ nullable @*/ Creation o) {
        o.new Box();
    }

    /*@ public normal_behavior
      @ ensures true;
      @*/
    public static void discardUnknown(/*@ nullable @*/ Creation o) {
        o.new Box();
    }

    /*@ public normal_behavior
      @ ensures true;
      @*/
    public static void keepUnknown(/*@ nullable @*/ Creation o) {
        Box b = o.new Box();
    }

    /**
     * An inner class whose constructor takes an argument.
     */
    public final class Counted {
        int number;

        /*@ public normal_behavior
          @ ensures this.number == number;
          @ assignable \nothing;
          @*/
        public Counted(int number) {
            this.number = number;
        }
    }

    /*@ public normal_behavior
      @ ensures \result == 1 && count == \old(count) + 1;
      @ assignable count;
      @*/
    public int increment() {
        count++;
        return 1;
    }

    /*@ public exceptional_behavior
      @ signals_only IllegalArgumentException;
      @ assignable \nothing;
      @*/
    public static int fail() {
        throw new IllegalArgumentException();
    }

    /*@ public exceptional_behavior
      @ requires o == null;
      @ signals_only NullPointerException;
      @ signals (NullPointerException) count == \old(count);
      @*/
    public void argumentAfterNullCheck(/*@ nullable @*/ Creation o) {
        Counted c = o.new Counted(increment());
    }

    /*@ public exceptional_behavior
      @ requires o == null;
      @ signals_only NullPointerException;
      @ signals (NullPointerException) count == \old(count) + 1;
      @*/
    public void argumentAfterNullCheckWrong(/*@ nullable @*/ Creation o) {
        Counted c = o.new Counted(increment());
    }

    /*@ public exceptional_behavior
      @ requires o == null;
      @ signals_only NullPointerException;
      @ signals (NullPointerException) count == \old(count);
      @*/
    public void argumentAfterNullCheckStatement(/*@ nullable @*/ Creation o) {
        o.new Counted(increment());
    }

    /*@ public normal_behavior
      @ requires o != null;
      @ ensures \result == 1 && count == \old(count) + 1;
      @*/
    public int argumentOnNonNull(Creation o) {
        Counted c = o.new Counted(increment());
        return c.number;
    }

    /*@ public exceptional_behavior
      @ signals_only IllegalArgumentException;
      @*/
    public static void failingArgument(/*@ nullable @*/ Creation o) {
        Counted c = o.new Counted(fail());
    }
}

/**
 * A subclass of the outer class. It inherits the inner class Box, so this is an enclosing
 * instance for Box.
 */
final class CreationSub extends Creation {
    /*@ public normal_behavior
      @ ensures \result == this.v;
      @*/
    public int boxInSubclass() {
        Box b = new Box();
        return b.seen;
    }

    /*@ public normal_behavior
      @ ensures \result == this.v + 1;
      @*/
    public int boxInSubclassWrong() {
        Box b = new Box();
        return b.seen;
    }

    /*@ public normal_behavior
      @ requires o != null;
      @ ensures \result == o.v;
      @*/
    public int boxOnOther(CreationSub o) {
        Box b = o.new Box();
        return b.seen;
    }

    /**
     * An inner class of the subclass.
     */
    public final class User {
        /*@ public normal_behavior
          @ ensures \result == CreationSub.this.v;
          @*/
        public int boxFromInnerOfSubclass() {
            Box b = new Box();
            return b.seen;
        }

        /*@ public normal_behavior
          @ ensures \result == CreationSub.this.v + 1;
          @*/
        public int boxFromInnerOfSubclassWrong() {
            Box b = new Box();
            return b.seen;
        }
    }
}
