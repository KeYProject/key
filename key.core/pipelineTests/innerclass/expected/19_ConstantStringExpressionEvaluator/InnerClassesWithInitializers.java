public class InnerClassesWithInitializers {

    public class Nested {

        int a = 1;

        public Nested() {
            a = 2;
        }

        public Nested(int i) {
            super();
            a = i;
        }

        @javax.annotation.processing.Generated()
        static private boolean $classInitializationInProgress;

        @javax.annotation.processing.Generated()
        static private boolean $classErroneous;

        @javax.annotation.processing.Generated()
        static private boolean $classInitialized;

        @javax.annotation.processing.Generated()
        static private boolean $classPrepared;

        private InnerClassesWithInitializers $enclosingThis;

        @javax.annotation.processing.Generated()
        static public /*@ model */ boolean $staticInv;

        @javax.annotation.processing.Generated()
        static public /*@ model */ boolean $staticInv_free;

        public static Nested $allocate();

        public void $init(InnerClassesWithInitializers $ENCLOSING_THIS) {
            this.$enclosingThis = $ENCLOSING_THIS;
            super.$init();
            this.a = 1;
            a = 2;
        }

        public void $init(InnerClassesWithInitializers $ENCLOSING_THIS, int i) {
            this.$enclosingThis = $ENCLOSING_THIS;
            super.$init();
            this.a = 1;
            a = i;
        }

        static private void $clprepare() {
        }

        static public void $clinit() {
            if (!@($classInitialized)) {
                if (!@($classInitializationInProgress)) {
                    if (!@($classPrepared)) {
                        //Created by ClassInitializeMethodBuilder.java:196
                        @($clprepare());
                    }
                    if (@($classErroneous)) {
                        throw new java.lang.NoClassDefFoundError();
                    }
                    //Created by ClassInitializeMethodBuilder.java:220
                    @($classInitializationInProgress) = true;
                    try {
                        @(java.lang.Object.$clinit());
                    }//Created by ClassInitializeMethodBuilder.java:171
                     catch (java.lang.Error err) {
                        //Created by ClassInitializeMethodBuilder.java:131
                        @($classInitializationInProgress) = false;
                        //Created by ClassInitializeMethodBuilder.java:132
                        @($classErroneous) = true;
                        throw err;
                    } catch (java.lang.Throwable twa) {
                        //Created by ClassInitializeMethodBuilder.java:131
                        @($classInitializationInProgress) = false;
                        //Created by ClassInitializeMethodBuilder.java:132
                        @($classErroneous) = true;
                        throw new java.lang.ExceptionInInitializerError(twa);
                    }
                    //Created by ClassInitializeMethodBuilder.java:226
                    @($classInitializationInProgress) = false;
                    //Created by ClassInitializeMethodBuilder.java:228
                    @($classErroneous) = false;
                    //Created by ClassInitializeMethodBuilder.java:230
                    @($classInitialized) = true;
                }
            }
        }

        protected void $prepare() {
            super.$prepare();
            //Created by PrepareObjectBuilder.java:95
            this.a = 0;
            //Created by PrepareObjectBuilder.java:95
            this.$enclosingThis = null;
        }

        private void $prepareEnter() {
            super.$prepare();
            //Created by PrepareObjectBuilder.java:95
            this.a = 0;
            //Created by PrepareObjectBuilder.java:95
            this.$enclosingThis = null;
        }

        public Nested $create() {
            //Created by CreateBuilder.java:58
            this.$initialized = false;
            $prepareEnter();
            return this;
        }

        public static Nested $createObject() {
            Nested __NEW__;
            //Created by CreateObjectBuilder.java:71
            __NEW__ = Nested.$allocate();
            __NEW__.$create()@Nested
            return __NEW__;
        }
    }

    public static class StaticNested {

        int a = 1;

        public StaticNested() {
            a = 2;
        }

        public StaticNested(int i) {
            super();
            a = i;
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

        public static StaticNested $allocate();

        public void $init() {
            super.$init();
            this.a = 1;
            a = 2;
        }

        public void $init(int i) {
            super.$init();
            this.a = 1;
            a = i;
        }

        static private void $clprepare() {
        }

        static public void $clinit() {
            if (!@($classInitialized)) {
                if (!@($classInitializationInProgress)) {
                    if (!@($classPrepared)) {
                        //Created by ClassInitializeMethodBuilder.java:196
                        @($clprepare());
                    }
                    if (@($classErroneous)) {
                        throw new java.lang.NoClassDefFoundError();
                    }
                    //Created by ClassInitializeMethodBuilder.java:220
                    @($classInitializationInProgress) = true;
                    try {
                        @(java.lang.Object.$clinit());
                    }//Created by ClassInitializeMethodBuilder.java:171
                     catch (java.lang.Error err) {
                        //Created by ClassInitializeMethodBuilder.java:131
                        @($classInitializationInProgress) = false;
                        //Created by ClassInitializeMethodBuilder.java:132
                        @($classErroneous) = true;
                        throw err;
                    } catch (java.lang.Throwable twa) {
                        //Created by ClassInitializeMethodBuilder.java:131
                        @($classInitializationInProgress) = false;
                        //Created by ClassInitializeMethodBuilder.java:132
                        @($classErroneous) = true;
                        throw new java.lang.ExceptionInInitializerError(twa);
                    }
                    //Created by ClassInitializeMethodBuilder.java:226
                    @($classInitializationInProgress) = false;
                    //Created by ClassInitializeMethodBuilder.java:228
                    @($classErroneous) = false;
                    //Created by ClassInitializeMethodBuilder.java:230
                    @($classInitialized) = true;
                }
            }
        }

        protected void $prepare() {
            super.$prepare();
            //Created by PrepareObjectBuilder.java:95
            this.a = 0;
        }

        private void $prepareEnter() {
            super.$prepare();
            //Created by PrepareObjectBuilder.java:95
            this.a = 0;
        }

        public StaticNested $create() {
            //Created by CreateBuilder.java:58
            this.$initialized = false;
            $prepareEnter();
            return this;
        }

        public static StaticNested $createObject() {
            StaticNested __NEW__;
            //Created by CreateObjectBuilder.java:71
            __NEW__ = StaticNested.$allocate();
            __NEW__.$create()@StaticNested
            return __NEW__;
        }
    }

    public class InnerWithThisConstructorInvocation {

        int a = 1;

        public InnerWithThisConstructorInvocation(int i) {
            a = i;
        }

        public InnerWithThisConstructorInvocation() {
            this(5);
        }

        @javax.annotation.processing.Generated()
        static private boolean $classInitializationInProgress;

        @javax.annotation.processing.Generated()
        static private boolean $classErroneous;

        @javax.annotation.processing.Generated()
        static private boolean $classInitialized;

        @javax.annotation.processing.Generated()
        static private boolean $classPrepared;

        private InnerClassesWithInitializers $enclosingThis;

        @javax.annotation.processing.Generated()
        static public /*@ model */ boolean $staticInv;

        @javax.annotation.processing.Generated()
        static public /*@ model */ boolean $staticInv_free;

        public static InnerWithThisConstructorInvocation $allocate();

        public void $init(InnerClassesWithInitializers $ENCLOSING_THIS, int i) {
            this.$enclosingThis = $ENCLOSING_THIS;
            super.$init();
            this.a = 1;
            a = i;
        }

        public void $init(InnerClassesWithInitializers $ENCLOSING_THIS) {
            this.$enclosingThis = $ENCLOSING_THIS;
            this.$init($ENCLOSING_THIS, 5);
        }

        static private void $clprepare() {
        }

        static public void $clinit() {
            if (!@($classInitialized)) {
                if (!@($classInitializationInProgress)) {
                    if (!@($classPrepared)) {
                        //Created by ClassInitializeMethodBuilder.java:196
                        @($clprepare());
                    }
                    if (@($classErroneous)) {
                        throw new java.lang.NoClassDefFoundError();
                    }
                    //Created by ClassInitializeMethodBuilder.java:220
                    @($classInitializationInProgress) = true;
                    try {
                        @(java.lang.Object.$clinit());
                    }//Created by ClassInitializeMethodBuilder.java:171
                     catch (java.lang.Error err) {
                        //Created by ClassInitializeMethodBuilder.java:131
                        @($classInitializationInProgress) = false;
                        //Created by ClassInitializeMethodBuilder.java:132
                        @($classErroneous) = true;
                        throw err;
                    } catch (java.lang.Throwable twa) {
                        //Created by ClassInitializeMethodBuilder.java:131
                        @($classInitializationInProgress) = false;
                        //Created by ClassInitializeMethodBuilder.java:132
                        @($classErroneous) = true;
                        throw new java.lang.ExceptionInInitializerError(twa);
                    }
                    //Created by ClassInitializeMethodBuilder.java:226
                    @($classInitializationInProgress) = false;
                    //Created by ClassInitializeMethodBuilder.java:228
                    @($classErroneous) = false;
                    //Created by ClassInitializeMethodBuilder.java:230
                    @($classInitialized) = true;
                }
            }
        }

        protected void $prepare() {
            super.$prepare();
            //Created by PrepareObjectBuilder.java:95
            this.a = 0;
            //Created by PrepareObjectBuilder.java:95
            this.$enclosingThis = null;
        }

        private void $prepareEnter() {
            super.$prepare();
            //Created by PrepareObjectBuilder.java:95
            this.a = 0;
            //Created by PrepareObjectBuilder.java:95
            this.$enclosingThis = null;
        }

        public InnerWithThisConstructorInvocation $create() {
            //Created by CreateBuilder.java:58
            this.$initialized = false;
            $prepareEnter();
            return this;
        }

        public static InnerWithThisConstructorInvocation $createObject() {
            InnerWithThisConstructorInvocation __NEW__;
            //Created by CreateObjectBuilder.java:71
            __NEW__ = InnerWithThisConstructorInvocation.$allocate();
            __NEW__.$create()@InnerWithThisConstructorInvocation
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

    public static InnerClassesWithInitializers $allocate();

    public InnerClassesWithInitializers() {
    }

    public void $init() {
        super.$init();
    }

    static private void $clprepare() {
    }

    static public void $clinit() {
        if (!@($classInitialized)) {
            if (!@($classInitializationInProgress)) {
                if (!@($classPrepared)) {
                    //Created by ClassInitializeMethodBuilder.java:196
                    @($clprepare());
                }
                if (@($classErroneous)) {
                    throw new java.lang.NoClassDefFoundError();
                }
                //Created by ClassInitializeMethodBuilder.java:220
                @($classInitializationInProgress) = true;
                try {
                    @(java.lang.Object.$clinit());
                }//Created by ClassInitializeMethodBuilder.java:171
                 catch (java.lang.Error err) {
                    //Created by ClassInitializeMethodBuilder.java:131
                    @($classInitializationInProgress) = false;
                    //Created by ClassInitializeMethodBuilder.java:132
                    @($classErroneous) = true;
                    throw err;
                } catch (java.lang.Throwable twa) {
                    //Created by ClassInitializeMethodBuilder.java:131
                    @($classInitializationInProgress) = false;
                    //Created by ClassInitializeMethodBuilder.java:132
                    @($classErroneous) = true;
                    throw new java.lang.ExceptionInInitializerError(twa);
                }
                //Created by ClassInitializeMethodBuilder.java:226
                @($classInitializationInProgress) = false;
                //Created by ClassInitializeMethodBuilder.java:228
                @($classErroneous) = false;
                //Created by ClassInitializeMethodBuilder.java:230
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

    public InnerClassesWithInitializers $create() {
        //Created by CreateBuilder.java:58
        this.$initialized = false;
        $prepareEnter();
        return this;
    }

    public static InnerClassesWithInitializers $createObject() {
        InnerClassesWithInitializers __NEW__;
        //Created by CreateObjectBuilder.java:71
        __NEW__ = InnerClassesWithInitializers.$allocate();
        __NEW__.$create()@InnerClassesWithInitializers
        return __NEW__;
    }
}
