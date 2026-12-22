public class DeeplyNested {

    public class Middle {

        public class Inner {

            int a = 1;

            public Inner() {
                a = 2;
            }

            @javax.annotation.processing.Generated()
            static private boolean $classInitializationInProgress;

            @javax.annotation.processing.Generated()
            static private boolean $classErroneous;

            @javax.annotation.processing.Generated()
            static private boolean $classInitialized;

            @javax.annotation.processing.Generated()
            static private boolean $classPrepared;

            private Middle $enclosingThis;

            @javax.annotation.processing.Generated()
            static public /*@ model */ boolean $staticInv;

            @javax.annotation.processing.Generated()
            static public /*@ model */ boolean $staticInv_free;

            public static Inner $allocate();

            public void $init(Middle $ENCLOSING_THIS) {
                this.$enclosingThis = $ENCLOSING_THIS;
                super.$init();
                this.a = 1;
                a = 2;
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

            public Inner $create() {
                //Created by CreateBuilder.java:58
                this.$initialized = false;
                $prepareEnter();
                return this;
            }

            public static Inner $createObject() {
                Inner __NEW__;
                //Created by CreateObjectBuilder.java:71
                __NEW__ = Inner.$allocate();
                __NEW__.$create()@Inner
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

        private DeeplyNested $enclosingThis;

        @javax.annotation.processing.Generated()
        static public /*@ model */ boolean $staticInv;

        @javax.annotation.processing.Generated()
        static public /*@ model */ boolean $staticInv_free;

        public static Middle $allocate();

        public Middle() {
        }

        public void $init(DeeplyNested $ENCLOSING_THIS) {
            this.$enclosingThis = $ENCLOSING_THIS;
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
            //Created by PrepareObjectBuilder.java:95
            this.$enclosingThis = null;
        }

        private void $prepareEnter() {
            super.$prepare();
            //Created by PrepareObjectBuilder.java:95
            this.$enclosingThis = null;
        }

        public Middle $create() {
            //Created by CreateBuilder.java:58
            this.$initialized = false;
            $prepareEnter();
            return this;
        }

        public static Middle $createObject() {
            Middle __NEW__;
            //Created by CreateObjectBuilder.java:71
            __NEW__ = Middle.$allocate();
            __NEW__.$create()@Middle
            return __NEW__;
        }
    }

    interface Holder {

        public static class Member {

            int a = 1;

            public Member() {
                a = 2;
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

            public static Member $allocate();

            public void $init() {
                super.$init();
                this.a = 1;
                a = 2;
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
                this.a = 0;
            }

            private void $prepareEnter() {
                super.$prepare();
                //Created by PrepareObjectBuilder.java:95
                this.a = 0;
            }

            public Member $create() {
                //Created by CreateBuilder.java:58
                this.$initialized = false;
                $prepareEnter();
                return this;
            }

            public static Member $createObject() {
                Member __NEW__;
                //Created by CreateObjectBuilder.java:71
                __NEW__ = Member.$allocate();
                __NEW__.$create()@Member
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

        public static Holder $allocate();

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

    public static DeeplyNested $allocate();

    public DeeplyNested() {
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

    public DeeplyNested $create() {
        //Created by CreateBuilder.java:58
        this.$initialized = false;
        $prepareEnter();
        return this;
    }

    public static DeeplyNested $createObject() {
        DeeplyNested __NEW__;
        //Created by CreateObjectBuilder.java:71
        __NEW__ = DeeplyNested.$allocate();
        __NEW__.$create()@DeeplyNested
        return __NEW__;
    }
}
