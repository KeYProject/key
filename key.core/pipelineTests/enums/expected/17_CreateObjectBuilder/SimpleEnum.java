public final class SimpleEnum extends Enum {
    //@ static invariant A != null && B != null && C != null;
    //@ static invariant A != B;
    //@ static invariant A != C;
    //@ static invariant B != C;
    //@ static invariant (\forall SimpleEnum x; A == x || B == x || C == x);

    public static final SimpleEnum A = new SimpleEnum();

    public static final SimpleEnum B = new SimpleEnum();

    public static final SimpleEnum C = new SimpleEnum();

    private static String[] $enumConstantNames = { "A", "B", "C" };

    public static SimpleEnum[] values() {
        return new SimpleEnum[] { A, B, C };
    }

    public static SimpleEnum valueOf(String name) {
        if ("A".equals(name))
            return A;
        if ("B".equals(name))
            return B;
        if ("C".equals(name))
            return C;
        throw new IllegalArgumentException();
    }

    public String name() {
        return $enumConstantNames[ordinal()];
    }

    public int ordinal() {
        if (this == A)
            return 0;
        if (this == B)
            return 1;
        if (this == C)
            return 2;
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

    public static SimpleEnum $allocate();

    public SimpleEnum() {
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
                    @(java.lang.Enum.$clinit());
                    {
                        SimpleEnum $initialValue = new SimpleEnum();
                        @(A) = $initialValue;
                    }
                    {
                        SimpleEnum $initialValue = new SimpleEnum();
                        @(B) = $initialValue;
                    }
                    {
                        SimpleEnum $initialValue = new SimpleEnum();
                        @(C) = $initialValue;
                    }
                    {
                        String[] $initialValue = { "A", "B", "C" };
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
    }

    private void $prepareEnter() {
        super.$prepare();
    }

    public SimpleEnum $create() {
        //Created by CreateBuilder.java:58
        this.$initialized = false;
        $prepareEnter();
        return this;
    }

    public static SimpleEnum $createObject() {
        SimpleEnum __NEW__;
        //Created by CreateObjectBuilder.java:71
        __NEW__ = SimpleEnum.$allocate();
        __NEW__.$create()@SimpleEnum
        return __NEW__;
    }
}
