/**
 * Side-effectful lambda expressions (Csiky's thesis, Sec. 6.4): the frame is stated as the
 * model fields {@code footprint}/{@code accessibleFields} of the functional interface, so the
 * conversion (Def. 7, Table 6.1) produces {@code model} fields with {@code represents}
 * clauses instead of {@code frameCondition}/{@code accessibleMethod} methods. The invariant
 * clause of a side-effectful lambda is converted into {@code invariantMethod} taking the
 * result of the functional method.
 */
class LambdaSideEffect {

    interface Counter {

        //@ model \locset footprint;
        //@ model \locset accessibleFields;
        //@ model boolean preCondition(int i);
        //@ model two_state boolean postCondition(int i, int __result);
        //@ model two_state boolean invariantMethod(int i, int __result);

        /*@ model */ static \locset footprint;

        /*@ model */ static \locset accessibleFields;

        int apply(int i);

        @javax.annotation.processing.Generated()
        static private boolean $classInitializationInProgress;

        @javax.annotation.processing.Generated()
        static private boolean $classErroneous;

        @javax.annotation.processing.Generated()
        static private boolean $classInitialized;

        @javax.annotation.processing.Generated()
        static private boolean $classPrepared;

        @javax.annotation.processing.Generated()
        static public /*@ model */ boolean $staticInv;

        @javax.annotation.processing.Generated()
        static public /*@ model */ boolean $staticInv_free;

        public static Counter $allocate();

        //@ model booleanpreCondition(inti);
        /*@ model */ boolean preCondition(int i);

        //@ model two_state booleanpostCondition(inti,int__result);
        /*@ model */ /*@ two_state */ boolean postCondition(int i, int __result);

        //@ model two_state booleaninvariantMethod(inti,int__result);
        /*@ model */ /*@ two_state */ boolean invariantMethod(int i, int __result);
    }

    Counter makeCounter() {
        final int[] values = new int[1];
        return new Counter__1(values);
    }

    private static final class Counter__1 implements LambdaSideEffect.Counter {
        //@ represents footprint=_outer_final_values[0];
        //@ represents accessibleFields=_outer_final_values[0];

        public int apply(int i) {
            this._outer_final_values[0] = this._outer_final_values[0] + i;
            return java.lang.Integer.valueOf(this._outer_final_values[0]);
        }

        private final int[] _outer_final_values;

        public Counter__1(int[] values) {
            this._outer_final_values = values;
        }

        model boolean preCondition(int i) { return _outer_final_values[0] + i >= 0; }

        model two_state boolean postCondition(int i, int __result) { return __result == _outer_final_values[0]; }

        model two_state boolean invariantMethod(int i, int __result) { return __result >= 0; }

        model \locset footprint;

        /*@ model */ \locset footprint;

        represents footprint <- _outer_final_values[0];

        model \locset accessibleFields;

        /*@ model */ \locset accessibleFields;

        represents accessibleFields <- _outer_final_values[0];

        @javax.annotation.processing.Generated()
        static private boolean $classInitializationInProgress;

        @javax.annotation.processing.Generated()
        static private boolean $classErroneous;

        @javax.annotation.processing.Generated()
        static private boolean $classInitialized;

        @javax.annotation.processing.Generated()
        static private boolean $classPrepared;

        @javax.annotation.processing.Generated()
        static public /*@ model */ boolean $staticInv;

        @javax.annotation.processing.Generated()
        static public /*@ model */ boolean $staticInv_free;

        public static Counter__1 $allocate();

        public void $init(int[] values) {
            super.$init();
            this._outer_final_values = values;
        }

        //@ model booleanpreCondition(inti){return_outer_final_values[0] + i >= 0;}
        /*@ model */ boolean preCondition(int i);

        //@ model two_state booleanpostCondition(inti,int__result){return__result == _outer_final_values[0];}
        /*@ model */ /*@ two_state */ boolean postCondition(int i, int __result);

        //@ model two_state booleaninvariantMethod(inti,int__result){return__result >= 0;}
        /*@ model */ /*@ two_state */ boolean invariantMethod(int i, int __result);
    }

    @javax.annotation.processing.Generated()
    static private boolean $classInitializationInProgress;

    @javax.annotation.processing.Generated()
    static private boolean $classErroneous;

    @javax.annotation.processing.Generated()
    static private boolean $classInitialized;

    @javax.annotation.processing.Generated()
    static private boolean $classPrepared;

    @javax.annotation.processing.Generated()
    static public /*@ model */ boolean $staticInv;

    @javax.annotation.processing.Generated()
    static public /*@ model */ boolean $staticInv_free;

    public static LambdaSideEffect $allocate();

    LambdaSideEffect() {
    }

    void $init() {
        super.$init();
    }
}
