import java.lang.Object;

public class OuterClass {

    @javax.annotation.processing.Generated("RecordClassBuilder")
    final static class MyRecord extends Record {

        @javax.annotation.processing.Generated("RecordClassBuilder")
        private final String test;

        @javax.annotation.processing.Generated("RecordClassBuilder")
        public final /*@ pure */ String test() {
            return test;
        }

        /*@ public  normal_behavior 
          @ requires true;
          @ ensures test == this.test;
          @ assignable this.*;

          @*/
        @javax.annotation.processing.Generated("RecordClassBuilder")
        public MyRecord(String test) {
            //Created by RecordClassBuilder.java:132
            this.test = test;
        }

        /*@ public  normal_behavior 
          @ requires true;
          @ ensures ((this == o) || (o instanceof MyRecord && o == null && this.test == ((MyRecord) o).test) || (o instanceof MyRecord && o == null && (this.test == null? (this.test.equals(((MyRecord) o).test)) : (((MyRecord) o).test == null))))<==>\result;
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
            return "MyRecord[" + "test=" + test + "]";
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

        public static MyRecord $allocate();

        public void $init(String test) {
            super.$init();
            //Created by RecordClassBuilder.java:132
            this.test = test;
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
                        @(java.lang.Record.$clinit());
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
            this.test = null;
        }

        private void $prepareEnter() {
            super.$prepare();
            //Created by PrepareObjectBuilder.java:95
            this.test = null;
        }

        public MyRecord $create() {
            //Created by CreateBuilder.java:58
            this.$initialized = false;
            $prepareEnter();
            return this;
        }

        public static MyRecord $createObject() {
            MyRecord __NEW__;
            //Created by CreateObjectBuilder.java:71
            __NEW__ = MyRecord.$allocate();
            __NEW__.$create()@MyRecord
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

    public static OuterClass $allocate();

    public OuterClass() {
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

    public OuterClass $create() {
        //Created by CreateBuilder.java:58
        this.$initialized = false;
        $prepareEnter();
        return this;
    }

    public static OuterClass $createObject() {
        OuterClass __NEW__;
        //Created by CreateObjectBuilder.java:71
        __NEW__ = OuterClass.$allocate();
        __NEW__.$create()@OuterClass
        return __NEW__;
    }
}
