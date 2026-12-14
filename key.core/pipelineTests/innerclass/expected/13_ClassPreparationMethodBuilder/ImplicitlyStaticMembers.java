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
