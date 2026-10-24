@javax.annotation.processing.Generated("RecordClassBuilder")
final class Point3d extends Record {

    @javax.annotation.processing.Generated("RecordClassBuilder")
    private final int x;

    @javax.annotation.processing.Generated("RecordClassBuilder")
    public final int x() {
        return x;
    }

    @javax.annotation.processing.Generated("RecordClassBuilder")
    private final int y;

    @javax.annotation.processing.Generated("RecordClassBuilder")
    public final int y() {
        return y;
    }

    @javax.annotation.processing.Generated("RecordClassBuilder")
    private final int z;

    @javax.annotation.processing.Generated("RecordClassBuilder")
    public final int z() {
        return z;
    }

    /*@ public  normal_behavior 
      @ requires true;
      @ ensures x == this.x && y == this.y && z == this.z;
      @ assignable this.*;

      @*/
    @javax.annotation.processing.Generated("RecordClassBuilder")
<<<<<<<< HEAD:key.core/pipelineTests/records/expected/19_AnnotationMover/Point3d.java
    Point3d(int x, int y, int z) {
        //Created by RecordClassBuilder.java:242
        this.x = x;
        //Created by RecordClassBuilder.java:242
        this.y = y;
        //Created by RecordClassBuilder.java:242
========
    public Point3d(int x, int y, int z) {
        //Created by RecordClassBuilder.java:132
        this.x = x;
        //Created by RecordClassBuilder.java:132
        this.y = y;
        //Created by RecordClassBuilder.java:132
>>>>>>>> 45fe6da35e (Run lambda desugaring before JML processing; regenerate snapshots):key.core/pipelineTests/records/expected/18_ConstantStringExpressionEvaluator/Point3d.java
        this.z = z;
    }

    /*@ public  normal_behavior 
      @ requires true;
      @ ensures ((this == o) || (o instanceof Point3d && o == null && this.x == ((Point3d) o).x && this.y == ((Point3d) o).y && this.z == ((Point3d) o).z) || (o instanceof Point3d && o == null && (x == ((Point3d) o).x) && (y == ((Point3d) o).y) && (z == ((Point3d) o).z)))<==>\result;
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
        return "Point3d[" + "x=" + x + "," + "y=" + y + "," + "z=" + z + "]";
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

    public static Point3d $allocate();

    void $init(int x, int y, int z) {
        super.$init();
<<<<<<<< HEAD:key.core/pipelineTests/records/expected/19_AnnotationMover/Point3d.java
        //Created by RecordClassBuilder.java:242
        this.x = x;
        //Created by RecordClassBuilder.java:242
        this.y = y;
        //Created by RecordClassBuilder.java:242
========
        //Created by RecordClassBuilder.java:132
        this.x = x;
        //Created by RecordClassBuilder.java:132
        this.y = y;
        //Created by RecordClassBuilder.java:132
>>>>>>>> 45fe6da35e (Run lambda desugaring before JML processing; regenerate snapshots):key.core/pipelineTests/records/expected/18_ConstantStringExpressionEvaluator/Point3d.java
        this.z = z;
    }

    static private void $clprepare() {
    }

    static public void $clinit() {
        if (!@($classInitialized)) {
            if (!@($classInitializationInProgress)) {
                if (!@($classPrepared)) {
<<<<<<<< HEAD:key.core/pipelineTests/records/expected/19_AnnotationMover/Point3d.java
                    //Created by ClassInitializeMethodBuilder.java:203
========
                    //Created by ClassInitializeMethodBuilder.java:220
>>>>>>>> 45fe6da35e (Run lambda desugaring before JML processing; regenerate snapshots):key.core/pipelineTests/records/expected/18_ConstantStringExpressionEvaluator/Point3d.java
                    @($clprepare());
                }
                if (@($classErroneous)) {
                    throw new java.lang.NoClassDefFoundError();
                }
<<<<<<<< HEAD:key.core/pipelineTests/records/expected/19_AnnotationMover/Point3d.java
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
>>>>>>>> 45fe6da35e (Run lambda desugaring before JML processing; regenerate snapshots):key.core/pipelineTests/records/expected/18_ConstantStringExpressionEvaluator/Point3d.java
                @($classInitialized) = true;
            }
        }
    }

    protected void $prepare() {
        super.$prepare();
        //Created by PrepareObjectBuilder.java:95
        this.x = 0;
        //Created by PrepareObjectBuilder.java:95
        this.y = 0;
        //Created by PrepareObjectBuilder.java:95
        this.z = 0;
    }

    private void $prepareEnter() {
        super.$prepare();
        //Created by PrepareObjectBuilder.java:95
        this.x = 0;
        //Created by PrepareObjectBuilder.java:95
        this.y = 0;
        //Created by PrepareObjectBuilder.java:95
        this.z = 0;
    }

    public Point3d $create() {
        //Created by CreateBuilder.java:58
        this.$initialized = false;
        $prepareEnter();
        return this;
    }

    public static Point3d $createObject() {
        Point3d __NEW__;
        //Created by CreateObjectBuilder.java:71
        __NEW__ = Point3d.$allocate();
        __NEW__.$create()@Point3d
        return __NEW__;
    }
}
