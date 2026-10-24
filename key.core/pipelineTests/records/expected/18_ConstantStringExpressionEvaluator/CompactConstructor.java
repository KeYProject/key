@javax.annotation.processing.Generated("RecordClassBuilder")
final class Mapping extends Record {

    @javax.annotation.processing.Generated("RecordClassBuilder")
    private final String from;

    @javax.annotation.processing.Generated("RecordClassBuilder")
    public final String from() {
        return from;
    }

    @javax.annotation.processing.Generated("RecordClassBuilder")
    private final String to;

    @javax.annotation.processing.Generated("RecordClassBuilder")
    public final String to() {
        return to;
    }

    Mapping(String from, String to) {
        {
            // compact constructor!
            from = "abc";
            to = "def";
        }
<<<<<<<< HEAD:key.core/pipelineTests/records/expected/17_CreateObjectBuilder/CompactConstructor.java
        //Created by RecordClassBuilder.java:242
        this.from = from;
        //Created by RecordClassBuilder.java:242
========
        //Created by RecordClassBuilder.java:132
        this.from = from;
        //Created by RecordClassBuilder.java:132
>>>>>>>> 45fe6da35e (Run lambda desugaring before JML processing; regenerate snapshots):key.core/pipelineTests/records/expected/18_ConstantStringExpressionEvaluator/CompactConstructor.java
        this.to = to;
    }

    /*@ public  normal_behavior 
      @ requires true;
      @ ensures ((this == o) || (o instanceof Mapping && o == null && this.from == ((Mapping) o).from && this.to == ((Mapping) o).to) || (o instanceof Mapping && o == null && (this.from == null? (this.from.equals(((Mapping) o).from)) : (((Mapping) o).from == null)) && (this.to == null? (this.to.equals(((Mapping) o).to)) : (((Mapping) o).to == null))))<==>\result;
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
        return "Mapping[" + "from=" + from + "," + "to=" + to + "]";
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

    public static Mapping $allocate();

    void $init(String from, String to) {
        super.$init();
        {
            // compact constructor!
            from = "abc";
            to = "def";
        }
<<<<<<<< HEAD:key.core/pipelineTests/records/expected/17_CreateObjectBuilder/CompactConstructor.java
        //Created by RecordClassBuilder.java:242
        this.from = from;
        //Created by RecordClassBuilder.java:242
========
        //Created by RecordClassBuilder.java:132
        this.from = from;
        //Created by RecordClassBuilder.java:132
>>>>>>>> 45fe6da35e (Run lambda desugaring before JML processing; regenerate snapshots):key.core/pipelineTests/records/expected/18_ConstantStringExpressionEvaluator/CompactConstructor.java
        this.to = to;
    }

    static private void $clprepare() {
    }

    static public void $clinit() {
        if (!@($classInitialized)) {
            if (!@($classInitializationInProgress)) {
                if (!@($classPrepared)) {
<<<<<<<< HEAD:key.core/pipelineTests/records/expected/17_CreateObjectBuilder/CompactConstructor.java
                    //Created by ClassInitializeMethodBuilder.java:203
========
                    //Created by ClassInitializeMethodBuilder.java:220
>>>>>>>> 45fe6da35e (Run lambda desugaring before JML processing; regenerate snapshots):key.core/pipelineTests/records/expected/18_ConstantStringExpressionEvaluator/CompactConstructor.java
                    @($clprepare());
                }
                if (@($classErroneous)) {
                    throw new java.lang.NoClassDefFoundError();
                }
<<<<<<<< HEAD:key.core/pipelineTests/records/expected/17_CreateObjectBuilder/CompactConstructor.java
                //Created by ClassInitializeMethodBuilder.java:227
                @($classInitializationInProgress) = true;
                try {
                    @(java.lang.Record.$clinit());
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
========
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
>>>>>>>> 45fe6da35e (Run lambda desugaring before JML processing; regenerate snapshots):key.core/pipelineTests/records/expected/18_ConstantStringExpressionEvaluator/CompactConstructor.java
                @($classInitialized) = true;
            }
        }
    }

    protected void $prepare() {
        super.$prepare();
        //Created by PrepareObjectBuilder.java:95
        this.from = null;
        //Created by PrepareObjectBuilder.java:95
        this.to = null;
    }

    private void $prepareEnter() {
        super.$prepare();
        //Created by PrepareObjectBuilder.java:95
        this.from = null;
        //Created by PrepareObjectBuilder.java:95
        this.to = null;
    }

    public Mapping $create() {
        //Created by CreateBuilder.java:58
        this.$initialized = false;
        $prepareEnter();
        return this;
    }

    public static Mapping $createObject() {
        Mapping __NEW__;
        //Created by CreateObjectBuilder.java:71
        __NEW__ = Mapping.$allocate();
        __NEW__.$create()@Mapping
        return __NEW__;
    }
}
