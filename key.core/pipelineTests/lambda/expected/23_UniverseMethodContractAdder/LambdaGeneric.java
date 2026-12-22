class LambdaGeneric {

    private final int test;

    public LambdaGeneric() {
        this.test = 1;
    }

    void m(int i) {
        int outer = 10;
        make(new MyFunctionalInterface__2(this));
    }

    void make(MyFunctionalInterface<Integer> f) {
        f.apply(10);
    }

    @java.lang.FunctionalInterface
    interface MyFunctionalInterface<T> {

        public boolean apply(T i);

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

        public static MyFunctionalInterface $allocate();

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

    private static final class MyFunctionalInterface__2 implements LambdaGeneric.MyFunctionalInterface<java.lang.Integer> {

        public boolean apply(java.lang.Integer a) {
            MyFunctionalInterface<Integer> g = new MyFunctionalInterface__1(outer_this_2);
            return g.apply(a) && a.value > 2;
        }

        private static final class MyFunctionalInterface__1 implements LambdaGeneric.MyFunctionalInterface<java.lang.Integer> {

            public boolean apply(java.lang.Integer x) {
                return (outer_this.test * 2 + x.value) > 0;
            }

            private final LambdaGeneric outer_this;

            public MyFunctionalInterface__1(LambdaGeneric outer_this) {
                this.outer_this = outer_this;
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

            public static MyFunctionalInterface__1 $allocate();

            public void $init(LambdaGeneric outer_this) {
                super.$init();
                this.outer_this = outer_this;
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
                this.outer_this = null;
            }

            private void $prepareEnter() {
                super.$prepare();
                //Created by PrepareObjectBuilder.java:95
                this.outer_this = null;
            }

            public MyFunctionalInterface__1 $create() {
                //Created by CreateBuilder.java:58
                this.$initialized = false;
                $prepareEnter();
                return this;
            }

            public static MyFunctionalInterface__1 $createObject() {
                MyFunctionalInterface__1 __NEW__;
                //Created by CreateObjectBuilder.java:71
                __NEW__ = MyFunctionalInterface__1.$allocate();
                __NEW__.$create()@MyFunctionalInterface__1
                return __NEW__;
            }
        }

        private final LambdaGeneric outer_this_2;

        public MyFunctionalInterface__2(LambdaGeneric outer_this_2) {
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

        public static MyFunctionalInterface__2 $allocate();

        public void $init(LambdaGeneric outer_this_2) {
            super.$init();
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
            this.outer_this_2 = null;
        }

        private void $prepareEnter() {
            super.$prepare();
            //Created by PrepareObjectBuilder.java:95
            this.outer_this_2 = null;
        }

        public MyFunctionalInterface__2 $create() {
            //Created by CreateBuilder.java:58
            this.$initialized = false;
            $prepareEnter();
            return this;
        }

        public static MyFunctionalInterface__2 $createObject() {
            MyFunctionalInterface__2 __NEW__;
            //Created by CreateObjectBuilder.java:71
            __NEW__ = MyFunctionalInterface__2.$allocate();
            __NEW__.$create()@MyFunctionalInterface__2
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

    public static LambdaGeneric $allocate();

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

    public LambdaGeneric $create() {
        //Created by CreateBuilder.java:58
        this.$initialized = false;
        $prepareEnter();
        return this;
    }

    public static LambdaGeneric $createObject() {
        LambdaGeneric __NEW__;
        //Created by CreateObjectBuilder.java:71
        __NEW__ = LambdaGeneric.$allocate();
        __NEW__.$create()@LambdaGeneric
        return __NEW__;
    }
}
