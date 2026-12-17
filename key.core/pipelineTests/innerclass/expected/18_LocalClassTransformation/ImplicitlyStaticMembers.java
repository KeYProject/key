public class ImplicitlyStaticMembers {

    static final class Kind extends Enum {
        //@ static invariant A != null;
        //@ static invariant (\forall Kind x; A == x);

        public static final Kind A = new Kind();

        int a = 1;

        private static String[] $enumConstantNames = { "A" };

        public static Kind[] values() {
            return new Kind[] { A };
        }

        public static Kind valueOf(String name) {
            if ("A".equals(name))
                return A;
            throw new IllegalArgumentException();
        }

        public String name() {
            return $enumConstantNames[ordinal()];
        }

        public int ordinal() {
            if (this == A)
                return 0;
            return 0;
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

        public static Kind $allocate();

        public Kind() {
        }

        public void $init() {
            super.$init();
            this.a = 1;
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
                        @(java.lang.Enum.$clinit());
                        {
                            Kind $initialValue = new Kind();
                            @(A) = $initialValue;
                        }
                        {
                            String[] $initialValue = { "A" };
                            @($enumConstantNames) = $initialValue;
                        }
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

        public Kind $create() {
            //Created by CreateBuilder.java:58
            this.$initialized = false;
            $prepareEnter();
            return this;
        }

        public static Kind $createObject() {
            Kind __NEW__;
            //Created by CreateObjectBuilder.java:71
            __NEW__ = Kind.$allocate();
            __NEW__.$create()@Kind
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

    public static ImplicitlyStaticMembers $allocate();

    public ImplicitlyStaticMembers() {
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

    public ImplicitlyStaticMembers $create() {
        //Created by CreateBuilder.java:58
        this.$initialized = false;
        $prepareEnter();
        return this;
    }

    public static ImplicitlyStaticMembers $createObject() {
        ImplicitlyStaticMembers __NEW__;
        //Created by CreateObjectBuilder.java:71
        __NEW__ = ImplicitlyStaticMembers.$allocate();
        __NEW__.$create()@ImplicitlyStaticMembers
        return __NEW__;
    }
}

interface Holder {

    static class Member {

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
                    //Created by ClassInitializeMethodBuilder.java:196
                    @($clprepare());
                }
                if (@($classErroneous)) {
                    throw new java.lang.NoClassDefFoundError();
                }
                //Created by ClassInitializeMethodBuilder.java:220
                @($classInitializationInProgress) = true;
                try {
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
}
