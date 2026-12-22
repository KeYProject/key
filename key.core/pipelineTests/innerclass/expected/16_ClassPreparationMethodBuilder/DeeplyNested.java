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
}
