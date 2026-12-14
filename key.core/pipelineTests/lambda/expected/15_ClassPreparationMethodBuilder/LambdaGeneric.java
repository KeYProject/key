class LambdaGeneric {

    private final int test;

    public LambdaGeneric() {
        this.test = 1;
    }

    void m(int i) {
        int outer = 10;
        make(new MyFunctionalInterface__2(this));
    }

<<<<<<<< HEAD:key.core/pipelineTests/innerclass/expected/13_ClassPreparationMethodBuilder/ImplicitlyStaticMembers.java
        private Kind() {
        }

        private static String[] $enumConstantNames = { "A" };
========
    void make(MyFunctionalInterface<Integer> f) {
        f.apply(10);
    }
>>>>>>>> 45fe6da35e (Run lambda desugaring before JML processing; regenerate snapshots):key.core/pipelineTests/lambda/expected/13_ClassPreparationMethodBuilder/LambdaGeneric.java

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
    }

    private static final class MyFunctionalInterface__2 implements LambdaGeneric.MyFunctionalInterface<java.lang.Integer> {

        public boolean apply(java.lang.Integer a) {
            MyFunctionalInterface<Integer> g = new MyFunctionalInterface__1(outer_this_2);
            return g.apply(a) && a > 2;
        }

        private static final class MyFunctionalInterface__1 implements LambdaGeneric.MyFunctionalInterface<java.lang.Integer> {

            public boolean apply(java.lang.Integer x) {
                return (outer_this.test * 2 + x) > 0;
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

<<<<<<<< HEAD:key.core/pipelineTests/innerclass/expected/13_ClassPreparationMethodBuilder/ImplicitlyStaticMembers.java
        private void $init() {
========
        public void $init(LambdaGeneric outer_this_2) {
>>>>>>>> 45fe6da35e (Run lambda desugaring before JML processing; regenerate snapshots):key.core/pipelineTests/lambda/expected/13_ClassPreparationMethodBuilder/LambdaGeneric.java
            super.$init();
            this.outer_this_2 = outer_this_2;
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

    public static LambdaGeneric $allocate();

    public void $init() {
        super.$init();
        this.test = 1;
    }

    static private void $clprepare() {
    }
}
<<<<<<<< HEAD:key.core/pipelineTests/innerclass/expected/13_ClassPreparationMethodBuilder/ImplicitlyStaticMembers.java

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
========
>>>>>>>> 45fe6da35e (Run lambda desugaring before JML processing; regenerate snapshots):key.core/pipelineTests/lambda/expected/13_ClassPreparationMethodBuilder/LambdaGeneric.java
