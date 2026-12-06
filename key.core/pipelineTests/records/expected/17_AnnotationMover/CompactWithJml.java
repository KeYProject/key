@javax.annotation.processing.Generated("RecordClassBuilder")
final class CompactWithJml extends Record {

    @javax.annotation.processing.Generated("RecordClassBuilder")
    private final int value;

    @javax.annotation.processing.Generated("RecordClassBuilder")
    public final int value() {
        return value;
    }

    /*@ public  normal_behavior 
      @ requires value [@9,65:66='>=',<235>,4:25] 0;
      @ ensures value == this.value;

      @*/
    /*@ public  exceptional_behavior 
      @ requires value [@35,184:184='<',<258>,8:25] 0;
      @ signals_only IllegalArgumentException;

      @*/
    @javax.annotation.processing.Generated("RecordClassBuilder")
    public CompactWithJml(int value) {
        {
            if (value < 0)
                throw new IllegalArgumentException("negative");
        }
        //Created by RecordClassBuilder.java:143
        this.value = value;
    }

    /*@ public  normal_behavior 
      @ requires true;
      @ ensures ((this == o) || (o instanceof CompactWithJml && o == null && this.value == ((CompactWithJml) o).value) || (o instanceof CompactWithJml && o == null && (value == ((CompactWithJml) o).value)))<==>\result;
      @ ensures hashCode() == o.hashCode() ==> !\result;
      @ ensures o == null ==> !\result;
      @ assignable \strictly_nothing;

      @*/
    @Override()
    @javax.annotation.processing.Generated("RecordClassBuilder")
    public final boolean equals(java.lang.Object o);

    /*@ public  normal_behavior 
      @ ensures true;
      @ requires true;
      @ assignable \strictly_nothing;

      @*/
    @Override()
    @javax.annotation.processing.Generated("RecordClassBuilder")
    public final int hashCode();

    @Override()
    @javax.annotation.processing.Generated("RecordClassBuilder")
    public final /*@ non_null */ String toString() {
        return "CompactWithJml[" + "value=" + value + "]";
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

    public static CompactWithJml $allocate();

    public void $init(int value) {
        super.$init();
        {
            if (value < 0)
                throw new IllegalArgumentException("negative");
        }
        //Created by RecordClassBuilder.java:143
        this.value = value;
    }

    static private void $clprepare() {
    }

    static public void $clinit() {
        if (!@($classInitialized)) {
            if (!@($classInitializationInProgress)) {
                if (!@($classPrepared)) {
                    //Created by ClassInitializeMethodBuilder.java:220
                    @($clprepare());
                }
                if (@($classErroneous)) {
                    throw new java.lang.NoClassDefFoundError();
                }
                //Created by ClassInitializeMethodBuilder.java:244
                @($classInitializationInProgress) = true;
                try {
                    @(java.lang.Record.$clinit());
                }//Created by ClassInitializeMethodBuilder.java:195
                 catch (java.lang.Error err) {
                    //Created by ClassInitializeMethodBuilder.java:155
                    @($classInitializationInProgress) = false;
                    //Created by ClassInitializeMethodBuilder.java:156
                    @($classErroneous) = true;
                    throw err;
                } catch (java.lang.Throwable twa) {
                    //Created by ClassInitializeMethodBuilder.java:155
                    @($classInitializationInProgress) = false;
                    //Created by ClassInitializeMethodBuilder.java:156
                    @($classErroneous) = true;
                    throw new java.lang.ExceptionInInitializerError(twa);
                }
                //Created by ClassInitializeMethodBuilder.java:250
                @($classInitializationInProgress) = false;
                //Created by ClassInitializeMethodBuilder.java:252
                @($classErroneous) = false;
                //Created by ClassInitializeMethodBuilder.java:254
                @($classInitialized) = true;
            }
        }
    }

    protected void $prepare() {
        super.$prepare();
        //Created by PrepareObjectBuilder.java:95
        this.value = 0;
    }

    private void $prepareEnter() {
        super.$prepare();
        //Created by PrepareObjectBuilder.java:95
        this.value = 0;
    }

    public CompactWithJml $create() {
        //Created by CreateBuilder.java:58
        this.$initialized = false;
        $prepareEnter();
        return this;
    }

    public static CompactWithJml $createObject() {
        CompactWithJml __NEW__;
        //Created by CreateObjectBuilder.java:71
        __NEW__ = CompactWithJml.$allocate();
        __NEW__.$create()@CompactWithJml
        return __NEW__;
    }
}
