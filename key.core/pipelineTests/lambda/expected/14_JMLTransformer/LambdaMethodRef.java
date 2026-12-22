import java.util.Objects;
import java.util.function.Function;
import java.util.function.Predicate;

class LambdaMethodRef {

    static class Box {

        int size;

        //@ requires size >= 0;
        //@ ensures this.size == size;

        /*@  
          @ requires size >= 0;
          @ ensures this.size == size;

          @*/
        Box(int size) {
            this.size = size;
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

        public static Box $allocate();

        void $init(int size) {
            super.$init();
            this.size = size;
        }
    }

    static class Owner {

        int size;

        Owner(int size) {
            this.size = size;
        }

        //@ ensures \result == this.size;

        /*@  
          @ ensures \result == this.size;

          @*/
        int sizeOf() {
            return size;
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

        public static Owner $allocate();

        void $init(int size) {
            super.$init();
            this.size = size;
        }
    }

    /**
     * Functional interface with model methods; the target type of the constructor
     * reference {@code Box::new} below (Csiky 6.2.4 "Application: Method References").
     */
    interface BoxFactory {

        //@ model boolean preCondition(Integer size);
        //@ model two_state boolean postCondition(Integer size, Box __result);

        Box make(Integer size);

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

        public static BoxFactory $allocate();

        //@ model booleanpreCondition(Integersize);
        /*@ model */ boolean preCondition(Integer size);

        //@ model two_state booleanpostCondition(Integersize,Box__result);
        /*@ model */ /*@ two_state */ boolean postCondition(Integer size, Box __result);
    }

    /**
     * Target type of the unbound instance method reference {@code Owner::sizeOf}.
     */
    interface IntGetter {

        //@ model boolean preCondition(Owner owner);
        //@ model two_state boolean postCondition(Owner owner, Integer __result);

        Integer get(Owner owner);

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

        public static IntGetter $allocate();

        //@ model booleanpreCondition(Ownerowner);
        /*@ model */ boolean preCondition(Owner owner);

        //@ model two_state booleanpostCondition(Ownerowner,Integer__result);
        /*@ model */ /*@ two_state */ boolean postCondition(Owner owner, Integer __result);
    }

    Predicate<Object> nullTest() {
        Predicate<Object> p = new Predicate__1();
        return p;
    }

    Function<String, Integer> length() {
        Function<String, Integer> f = new Function__1();
        return f;
    }

    Predicate<String> bounded() {
        String s = "abc";
        Predicate<String> p = new Predicate__2(s);
        return p;
    }

    BoxFactory factory() {
        BoxFactory f = new BoxFactory__1();
        return f;
    }

    IntGetter unbound() {
        IntGetter g = new IntGetter__1();
        return g;
    }

    private static final class Predicate__1 implements java.util.function.Predicate<java.lang.Object> {

        public boolean test(java.lang.Object p0) {
            return Objects.isNull(p0);
        }

        public Predicate__1() {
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

        public static Predicate__1 $allocate();

        public void $init() {
            super.$init();
        }
    }

    private static final class Function__1 implements java.util.function.Function<java.lang.String, java.lang.Integer> {

        public java.lang.Integer apply(java.lang.String p0) {
            return java.lang.Integer.valueOf(p0.length());
        }

        public Function__1() {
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

        public static Function__1 $allocate();

        public void $init() {
            super.$init();
        }
    }

    private static final class Predicate__2 implements java.util.function.Predicate<java.lang.String> {

        public boolean test(java.lang.String arg0) {
            return bound_receiver.isEmpty();
        }

        private final java.lang.String bound_receiver;

        public Predicate__2(java.lang.String bound_receiver) {
            if (bound_receiver == null)
                throw new NullPointerException();
            this.bound_receiver = bound_receiver;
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

        public static Predicate__2 $allocate();

        public void $init(java.lang.String bound_receiver) {
            super.$init();
            if (bound_receiver == null)
                throw new NullPointerException();
            this.bound_receiver = bound_receiver;
        }
    }

    private static final class BoxFactory__1 implements LambdaMethodRef.BoxFactory {

        public LambdaMethodRef.Box make(java.lang.Integer p0) {
            return new Box(p0.value);
        }

        public BoxFactory__1() {
        }

        model boolean preCondition(java.lang.Integer p0) { return p0 >= 0; }

        model two_state boolean postCondition(java.lang.Integer p0, LambdaMethodRef.Box __result) { return __result.size == p0; }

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

        public static BoxFactory__1 $allocate();

        public void $init() {
            super.$init();
        }

        //@ model booleanpreCondition(java.lang.Integerp0){returnp0 >= 0;}
        /*@ model */ boolean preCondition(java.lang.Integer p0);

        //@ model two_state booleanpostCondition(java.lang.Integerp0,LambdaMethodRef.Box__result){return__result.size == p0;}
        /*@ model */ /*@ two_state */ boolean postCondition(java.lang.Integer p0, LambdaMethodRef.Box __result);
    }

    private static final class IntGetter__1 implements LambdaMethodRef.IntGetter {

        public java.lang.Integer get(LambdaMethodRef.Owner p0) {
            return java.lang.Integer.valueOf(p0.sizeOf());
        }

        public IntGetter__1() {
        }

        model two_state boolean postCondition(LambdaMethodRef.Owner p0, java.lang.Integer __result) { return __result == p0.size; }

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

        public static IntGetter__1 $allocate();

        public void $init() {
            super.$init();
        }

        //@ model two_state booleanpostCondition(LambdaMethodRef.Ownerp0,java.lang.Integer__result){return__result == p0.size;}
        /*@ model */ /*@ two_state */ boolean postCondition(LambdaMethodRef.Owner p0, java.lang.Integer __result);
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

    public static LambdaMethodRef $allocate();

    LambdaMethodRef() {
    }

    void $init() {
        super.$init();
    }
}
