import java.util.Objects;

class LambdaPredicate {

    private final int test;

    public LambdaPredicate() {
        this.test = 1;
    }

    void m(int i) {
        int outer = 10;
        Predicate<Integer> tester = new Predicate__1();
        tester.test(outer);
    }

    @FunctionalInterface
    public interface Predicate<T> {

        boolean test(T var1);

        default Predicate<T> and(Predicate<? super T> var1) {
            Objects.requireNonNull(var1);
            return new Predicate__2(var1, this);
        }

        default Predicate<T> negate() {
            return new Predicate__3(this);
        }

        default Predicate<T> or(Predicate<? super T> var1) {
            Objects.requireNonNull(var1);
            return new Predicate__4(var1, this);
        }

        static <T> Predicate<T> isEqual(Object var0) {
            if (var0 == null) {
                return new Predicate__5();
            }
            return new Predicate__6(var0);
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

        public static Predicate $allocate();

        static private void $clprepare() {
        }

        static public void $clinit() {
            if (!@($classInitialized)) {
                if (!@($classInitializationInProgress)) {
                    if (!@($classPrepared)) {
                        //Created by ClassInitializeMethodBuilder.java:203
                        @($clprepare());
                    }
                    if (@($classErroneous)) {
                        throw new java.lang.NoClassDefFoundError();
                    }
                    //Created by ClassInitializeMethodBuilder.java:227
                    @($classInitializationInProgress) = true;
                    try {
                    }//Created by ClassInitializeMethodBuilder.java:178
                     catch (java.lang.Error err) {
                        //Created by ClassInitializeMethodBuilder.java:138
                        @($classInitializationInProgress) = false;
                        //Created by ClassInitializeMethodBuilder.java:139
                        @($classErroneous) = true;
                        throw err;
                    } catch (java.lang.Throwable twa) {
                        //Created by ClassInitializeMethodBuilder.java:138
                        @($classInitializationInProgress) = false;
                        //Created by ClassInitializeMethodBuilder.java:139
                        @($classErroneous) = true;
                        throw new java.lang.ExceptionInInitializerError(twa);
                    }
                    //Created by ClassInitializeMethodBuilder.java:233
                    @($classInitializationInProgress) = false;
                    //Created by ClassInitializeMethodBuilder.java:235
                    @($classErroneous) = false;
                    //Created by ClassInitializeMethodBuilder.java:237
                    @($classInitialized) = true;
                }
            }
        }
    }

    private static final class Predicate__1 implements LambdaPredicate.Predicate<java.lang.Integer> {

        public boolean test(java.lang.Integer a) {
            return a.value > 10;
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

        static private void $clprepare() {
        }

        static public void $clinit() {
            if (!@($classInitialized)) {
                if (!@($classInitializationInProgress)) {
                    if (!@($classPrepared)) {
                        //Created by ClassInitializeMethodBuilder.java:203
                        @($clprepare());
                    }
                    if (@($classErroneous)) {
                        throw new java.lang.NoClassDefFoundError();
                    }
                    //Created by ClassInitializeMethodBuilder.java:227
                    @($classInitializationInProgress) = true;
                    try {
                        @(java.lang.Object.$clinit());
                    }//Created by ClassInitializeMethodBuilder.java:178
                     catch (java.lang.Error err) {
                        //Created by ClassInitializeMethodBuilder.java:138
                        @($classInitializationInProgress) = false;
                        //Created by ClassInitializeMethodBuilder.java:139
                        @($classErroneous) = true;
                        throw err;
                    } catch (java.lang.Throwable twa) {
                        //Created by ClassInitializeMethodBuilder.java:138
                        @($classInitializationInProgress) = false;
                        //Created by ClassInitializeMethodBuilder.java:139
                        @($classErroneous) = true;
                        throw new java.lang.ExceptionInInitializerError(twa);
                    }
                    //Created by ClassInitializeMethodBuilder.java:233
                    @($classInitializationInProgress) = false;
                    //Created by ClassInitializeMethodBuilder.java:235
                    @($classErroneous) = false;
                    //Created by ClassInitializeMethodBuilder.java:237
                    @($classInitialized) = true;
                }
            }
        }

        protected void $prepare() {
            super.$prepare();
        }

        private void $prepareEnter() {
            super.$prepare();
        }

        public Predicate__1 $create() {
            //Created by CreateBuilder.java:58
            this.$initialized = false;
            $prepareEnter();
            return this;
        }

        public static Predicate__1 $createObject() {
            Predicate__1 __NEW__;
            //Created by CreateObjectBuilder.java:71
            __NEW__ = Predicate__1.$allocate();
            __NEW__.$create()@Predicate__1
            return __NEW__;
        }
    }

    private static final class Predicate__2 implements LambdaPredicate.Predicate {

        public boolean test(java.lang.Object var2) {
            return java.lang.Boolean.valueOf(outer_this_2.test(var2) && this._outer_final_var1.test(var2));
        }

        private final Predicate _outer_final_var1;

        private final Predicate outer_this_2;

        public Predicate__2(Predicate var1, Predicate outer_this_2) {
            this._outer_final_var1 = var1;
            this.outer_this_2 = outer_this_2;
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

        public void $init(Predicate var1, Predicate outer_this_2) {
            super.$init();
            this._outer_final_var1 = var1;
            this.outer_this_2 = outer_this_2;
        }

        static private void $clprepare() {
        }

        static public void $clinit() {
            if (!@($classInitialized)) {
                if (!@($classInitializationInProgress)) {
                    if (!@($classPrepared)) {
                        //Created by ClassInitializeMethodBuilder.java:203
                        @($clprepare());
                    }
                    if (@($classErroneous)) {
                        throw new java.lang.NoClassDefFoundError();
                    }
                    //Created by ClassInitializeMethodBuilder.java:227
                    @($classInitializationInProgress) = true;
                    try {
                        @(java.lang.Object.$clinit());
                    }//Created by ClassInitializeMethodBuilder.java:178
                     catch (java.lang.Error err) {
                        //Created by ClassInitializeMethodBuilder.java:138
                        @($classInitializationInProgress) = false;
                        //Created by ClassInitializeMethodBuilder.java:139
                        @($classErroneous) = true;
                        throw err;
                    } catch (java.lang.Throwable twa) {
                        //Created by ClassInitializeMethodBuilder.java:138
                        @($classInitializationInProgress) = false;
                        //Created by ClassInitializeMethodBuilder.java:139
                        @($classErroneous) = true;
                        throw new java.lang.ExceptionInInitializerError(twa);
                    }
                    //Created by ClassInitializeMethodBuilder.java:233
                    @($classInitializationInProgress) = false;
                    //Created by ClassInitializeMethodBuilder.java:235
                    @($classErroneous) = false;
                    //Created by ClassInitializeMethodBuilder.java:237
                    @($classInitialized) = true;
                }
            }
        }

        protected void $prepare() {
            super.$prepare();
            //Created by PrepareObjectBuilder.java:95
            this._outer_final_var1 = null;
            //Created by PrepareObjectBuilder.java:95
            this.outer_this_2 = null;
        }

        private void $prepareEnter() {
            super.$prepare();
            //Created by PrepareObjectBuilder.java:95
            this._outer_final_var1 = null;
            //Created by PrepareObjectBuilder.java:95
            this.outer_this_2 = null;
        }

        public Predicate__2 $create() {
            //Created by CreateBuilder.java:58
            this.$initialized = false;
            $prepareEnter();
            return this;
        }

        public static Predicate__2 $createObject() {
            Predicate__2 __NEW__;
            //Created by CreateObjectBuilder.java:71
            __NEW__ = Predicate__2.$allocate();
            __NEW__.$create()@Predicate__2
            return __NEW__;
        }
    }

    private static final class Predicate__3 implements LambdaPredicate.Predicate {

        public boolean test(java.lang.Object var1) {
            return java.lang.Boolean.valueOf(!outer_this_3.test(var1));
        }

        private final Predicate outer_this_3;

        public Predicate__3(Predicate outer_this_3) {
            this.outer_this_3 = outer_this_3;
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

        public static Predicate__3 $allocate();

        public void $init(Predicate outer_this_3) {
            super.$init();
            this.outer_this_3 = outer_this_3;
        }

        static private void $clprepare() {
        }

        static public void $clinit() {
            if (!@($classInitialized)) {
                if (!@($classInitializationInProgress)) {
                    if (!@($classPrepared)) {
                        //Created by ClassInitializeMethodBuilder.java:203
                        @($clprepare());
                    }
                    if (@($classErroneous)) {
                        throw new java.lang.NoClassDefFoundError();
                    }
                    //Created by ClassInitializeMethodBuilder.java:227
                    @($classInitializationInProgress) = true;
                    try {
                        @(java.lang.Object.$clinit());
                    }//Created by ClassInitializeMethodBuilder.java:178
                     catch (java.lang.Error err) {
                        //Created by ClassInitializeMethodBuilder.java:138
                        @($classInitializationInProgress) = false;
                        //Created by ClassInitializeMethodBuilder.java:139
                        @($classErroneous) = true;
                        throw err;
                    } catch (java.lang.Throwable twa) {
                        //Created by ClassInitializeMethodBuilder.java:138
                        @($classInitializationInProgress) = false;
                        //Created by ClassInitializeMethodBuilder.java:139
                        @($classErroneous) = true;
                        throw new java.lang.ExceptionInInitializerError(twa);
                    }
                    //Created by ClassInitializeMethodBuilder.java:233
                    @($classInitializationInProgress) = false;
                    //Created by ClassInitializeMethodBuilder.java:235
                    @($classErroneous) = false;
                    //Created by ClassInitializeMethodBuilder.java:237
                    @($classInitialized) = true;
                }
            }
        }

        protected void $prepare() {
            super.$prepare();
            //Created by PrepareObjectBuilder.java:95
            this.outer_this_3 = null;
        }

        private void $prepareEnter() {
            super.$prepare();
            //Created by PrepareObjectBuilder.java:95
            this.outer_this_3 = null;
        }

        public Predicate__3 $create() {
            //Created by CreateBuilder.java:58
            this.$initialized = false;
            $prepareEnter();
            return this;
        }

        public static Predicate__3 $createObject() {
            Predicate__3 __NEW__;
            //Created by CreateObjectBuilder.java:71
            __NEW__ = Predicate__3.$allocate();
            __NEW__.$create()@Predicate__3
            return __NEW__;
        }
    }

    private static final class Predicate__4 implements LambdaPredicate.Predicate {

        public boolean test(java.lang.Object var2) {
            return java.lang.Boolean.valueOf(outer_this_4.test(var2) || this._outer_final_var1.test(var2));
        }

        private final Predicate _outer_final_var1;

        private final Predicate outer_this_4;

        public Predicate__4(Predicate var1, Predicate outer_this_4) {
            this._outer_final_var1 = var1;
            this.outer_this_4 = outer_this_4;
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

        public static Predicate__4 $allocate();

        public void $init(Predicate var1, Predicate outer_this_4) {
            super.$init();
            this._outer_final_var1 = var1;
            this.outer_this_4 = outer_this_4;
        }

        static private void $clprepare() {
        }

        static public void $clinit() {
            if (!@($classInitialized)) {
                if (!@($classInitializationInProgress)) {
                    if (!@($classPrepared)) {
                        //Created by ClassInitializeMethodBuilder.java:203
                        @($clprepare());
                    }
                    if (@($classErroneous)) {
                        throw new java.lang.NoClassDefFoundError();
                    }
                    //Created by ClassInitializeMethodBuilder.java:227
                    @($classInitializationInProgress) = true;
                    try {
                        @(java.lang.Object.$clinit());
                    }//Created by ClassInitializeMethodBuilder.java:178
                     catch (java.lang.Error err) {
                        //Created by ClassInitializeMethodBuilder.java:138
                        @($classInitializationInProgress) = false;
                        //Created by ClassInitializeMethodBuilder.java:139
                        @($classErroneous) = true;
                        throw err;
                    } catch (java.lang.Throwable twa) {
                        //Created by ClassInitializeMethodBuilder.java:138
                        @($classInitializationInProgress) = false;
                        //Created by ClassInitializeMethodBuilder.java:139
                        @($classErroneous) = true;
                        throw new java.lang.ExceptionInInitializerError(twa);
                    }
                    //Created by ClassInitializeMethodBuilder.java:233
                    @($classInitializationInProgress) = false;
                    //Created by ClassInitializeMethodBuilder.java:235
                    @($classErroneous) = false;
                    //Created by ClassInitializeMethodBuilder.java:237
                    @($classInitialized) = true;
                }
            }
        }

        protected void $prepare() {
            super.$prepare();
            //Created by PrepareObjectBuilder.java:95
            this._outer_final_var1 = null;
            //Created by PrepareObjectBuilder.java:95
            this.outer_this_4 = null;
        }

        private void $prepareEnter() {
            super.$prepare();
            //Created by PrepareObjectBuilder.java:95
            this._outer_final_var1 = null;
            //Created by PrepareObjectBuilder.java:95
            this.outer_this_4 = null;
        }

        public Predicate__4 $create() {
            //Created by CreateBuilder.java:58
            this.$initialized = false;
            $prepareEnter();
            return this;
        }

        public static Predicate__4 $createObject() {
            Predicate__4 __NEW__;
            //Created by CreateObjectBuilder.java:71
            __NEW__ = Predicate__4.$allocate();
            __NEW__.$create()@Predicate__4
            return __NEW__;
        }
    }

    private static final class Predicate__5 implements LambdaPredicate.Predicate {

        public boolean test(java.lang.Object var1) {
            return java.lang.Boolean.valueOf(var1 == null);
        }

        public Predicate__5() {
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

        public static Predicate__5 $allocate();

        public void $init() {
            super.$init();
        }

        static private void $clprepare() {
        }

        static public void $clinit() {
            if (!@($classInitialized)) {
                if (!@($classInitializationInProgress)) {
                    if (!@($classPrepared)) {
                        //Created by ClassInitializeMethodBuilder.java:203
                        @($clprepare());
                    }
                    if (@($classErroneous)) {
                        throw new java.lang.NoClassDefFoundError();
                    }
                    //Created by ClassInitializeMethodBuilder.java:227
                    @($classInitializationInProgress) = true;
                    try {
                        @(java.lang.Object.$clinit());
                    }//Created by ClassInitializeMethodBuilder.java:178
                     catch (java.lang.Error err) {
                        //Created by ClassInitializeMethodBuilder.java:138
                        @($classInitializationInProgress) = false;
                        //Created by ClassInitializeMethodBuilder.java:139
                        @($classErroneous) = true;
                        throw err;
                    } catch (java.lang.Throwable twa) {
                        //Created by ClassInitializeMethodBuilder.java:138
                        @($classInitializationInProgress) = false;
                        //Created by ClassInitializeMethodBuilder.java:139
                        @($classErroneous) = true;
                        throw new java.lang.ExceptionInInitializerError(twa);
                    }
                    //Created by ClassInitializeMethodBuilder.java:233
                    @($classInitializationInProgress) = false;
                    //Created by ClassInitializeMethodBuilder.java:235
                    @($classErroneous) = false;
                    //Created by ClassInitializeMethodBuilder.java:237
                    @($classInitialized) = true;
                }
            }
        }

        protected void $prepare() {
            super.$prepare();
        }

        private void $prepareEnter() {
            super.$prepare();
        }

        public Predicate__5 $create() {
            //Created by CreateBuilder.java:58
            this.$initialized = false;
            $prepareEnter();
            return this;
        }

        public static Predicate__5 $createObject() {
            Predicate__5 __NEW__;
            //Created by CreateObjectBuilder.java:71
            __NEW__ = Predicate__5.$allocate();
            __NEW__.$create()@Predicate__5
            return __NEW__;
        }
    }

    private static final class Predicate__6 implements LambdaPredicate.Predicate {

        public boolean test(java.lang.Object var1) {
            return java.lang.Boolean.valueOf(this._outer_final_var0.equals(var1));
        }

        private final Object _outer_final_var0;

        public Predicate__6(Object var0) {
            this._outer_final_var0 = var0;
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

        public static Predicate__6 $allocate();

        public void $init(Object var0) {
            super.$init();
            this._outer_final_var0 = var0;
        }

        static private void $clprepare() {
        }

        static public void $clinit() {
            if (!@($classInitialized)) {
                if (!@($classInitializationInProgress)) {
                    if (!@($classPrepared)) {
                        //Created by ClassInitializeMethodBuilder.java:203
                        @($clprepare());
                    }
                    if (@($classErroneous)) {
                        throw new java.lang.NoClassDefFoundError();
                    }
                    //Created by ClassInitializeMethodBuilder.java:227
                    @($classInitializationInProgress) = true;
                    try {
                        @(java.lang.Object.$clinit());
                    }//Created by ClassInitializeMethodBuilder.java:178
                     catch (java.lang.Error err) {
                        //Created by ClassInitializeMethodBuilder.java:138
                        @($classInitializationInProgress) = false;
                        //Created by ClassInitializeMethodBuilder.java:139
                        @($classErroneous) = true;
                        throw err;
                    } catch (java.lang.Throwable twa) {
                        //Created by ClassInitializeMethodBuilder.java:138
                        @($classInitializationInProgress) = false;
                        //Created by ClassInitializeMethodBuilder.java:139
                        @($classErroneous) = true;
                        throw new java.lang.ExceptionInInitializerError(twa);
                    }
                    //Created by ClassInitializeMethodBuilder.java:233
                    @($classInitializationInProgress) = false;
                    //Created by ClassInitializeMethodBuilder.java:235
                    @($classErroneous) = false;
                    //Created by ClassInitializeMethodBuilder.java:237
                    @($classInitialized) = true;
                }
            }
        }

        protected void $prepare() {
            super.$prepare();
            //Created by PrepareObjectBuilder.java:95
            this._outer_final_var0 = null;
        }

        private void $prepareEnter() {
            super.$prepare();
            //Created by PrepareObjectBuilder.java:95
            this._outer_final_var0 = null;
        }

        public Predicate__6 $create() {
            //Created by CreateBuilder.java:58
            this.$initialized = false;
            $prepareEnter();
            return this;
        }

        public static Predicate__6 $createObject() {
            Predicate__6 __NEW__;
            //Created by CreateObjectBuilder.java:71
            __NEW__ = Predicate__6.$allocate();
            __NEW__.$create()@Predicate__6
            return __NEW__;
        }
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

    public static LambdaPredicate $allocate();

    public void $init() {
        super.$init();
        this.test = 1;
    }

    static private void $clprepare() {
    }

    static public void $clinit() {
        if (!@($classInitialized)) {
            if (!@($classInitializationInProgress)) {
                if (!@($classPrepared)) {
                    //Created by ClassInitializeMethodBuilder.java:203
                    @($clprepare());
                }
                if (@($classErroneous)) {
                    throw new java.lang.NoClassDefFoundError();
                }
                //Created by ClassInitializeMethodBuilder.java:227
                @($classInitializationInProgress) = true;
                try {
                    @(java.lang.Object.$clinit());
                }//Created by ClassInitializeMethodBuilder.java:178
                 catch (java.lang.Error err) {
                    //Created by ClassInitializeMethodBuilder.java:138
                    @($classInitializationInProgress) = false;
                    //Created by ClassInitializeMethodBuilder.java:139
                    @($classErroneous) = true;
                    throw err;
                } catch (java.lang.Throwable twa) {
                    //Created by ClassInitializeMethodBuilder.java:138
                    @($classInitializationInProgress) = false;
                    //Created by ClassInitializeMethodBuilder.java:139
                    @($classErroneous) = true;
                    throw new java.lang.ExceptionInInitializerError(twa);
                }
                //Created by ClassInitializeMethodBuilder.java:233
                @($classInitializationInProgress) = false;
                //Created by ClassInitializeMethodBuilder.java:235
                @($classErroneous) = false;
                //Created by ClassInitializeMethodBuilder.java:237
                @($classInitialized) = true;
            }
        }
    }

    protected void $prepare() {
        super.$prepare();
        //Created by PrepareObjectBuilder.java:95
        this.test = 0;
    }

    private void $prepareEnter() {
        super.$prepare();
        //Created by PrepareObjectBuilder.java:95
        this.test = 0;
    }

    public LambdaPredicate $create() {
        //Created by CreateBuilder.java:58
        this.$initialized = false;
        $prepareEnter();
        return this;
    }

    public static LambdaPredicate $createObject() {
        LambdaPredicate __NEW__;
        //Created by CreateObjectBuilder.java:71
        __NEW__ = LambdaPredicate.$allocate();
        __NEW__.$create()@LambdaPredicate
        return __NEW__;
    }
}
