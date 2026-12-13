/**
 * Calls of the form T.super.m(). If T is a class, the method of the superclass of T is executed
 * on T.this. If T is an interface, the method of T is executed on this.
 */
public class QualifiedSuper extends QualifiedSuperBase implements QualifiedSuperDefault {

    public int inlined() { return 9; }
    public int standard() { return 9; }

    /*@ public normal_behavior
      @ ensures \result == base;
      @*/
    public final int own() { return QualifiedSuper.super.inlined(); }

    /*@ public normal_behavior
      @ ensures \result == 3;
      @*/
    public final int ofInterface() { return QualifiedSuperDefault.super.standard(); }

    // Wrong: Java returns 3.
    /*@ public normal_behavior
      @ ensures \result == 9;
      @*/
    public final int ofInterfaceWrong() { return QualifiedSuperDefault.super.standard(); }

    /** The superclass of In has methods with the same signatures. */
    public final class In extends QualifiedSuperOther {

        /*@ public normal_behavior
          @ ensures \result == QualifiedSuper.this.base;
          @*/
        public int contract() { return QualifiedSuper.super.specified(); }

        // Wrong: Java returns QualifiedSuper.this.base.
        /*@ public normal_behavior
          @ ensures \result == 7;
          @*/
        public int contractWrong() { return QualifiedSuper.super.specified(); }

        /*@ public normal_behavior
          @ ensures \result == QualifiedSuper.this.base;
          @*/
        public int inline() { return QualifiedSuper.super.inlined(); }

        // Wrong: Java returns QualifiedSuper.this.base.
        /*@ public normal_behavior
          @ ensures \result == 7;
          @*/
        public int inlineWrong() { return QualifiedSuper.super.inlined(); }

        /*@ public normal_behavior
          @ ensures QualifiedSuper.this.base == 5;
          @ assignable \everything;
          @*/
        public void statement() { QualifiedSuper.super.set(5); }
    }
}

class QualifiedSuperBase {
    int base;

    /*@ public normal_behavior
      @ ensures \result == base;
      @ assignable \strictly_nothing;
      @*/
    public /*@ helper @*/ int specified() { return base; }

    public int inlined() { return base; }
    public void set(int value) { base = value; }
}

class QualifiedSuperOther {
    /*@ public normal_behavior
      @ ensures \result == 7;
      @ assignable \strictly_nothing;
      @*/
    public /*@ helper @*/ int specified() { return 7; }

    public int inlined() { return 7; }
    public void set(int value) { }
}

interface QualifiedSuperDefault {
    default int standard() { return 3; }
}
