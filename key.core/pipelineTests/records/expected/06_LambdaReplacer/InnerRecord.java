import java.lang.Object;

public class OuterClass {

    @javax.annotation.processing.Generated("RecordClassBuilder")
    final class MyRecord extends Record {

        @javax.annotation.processing.Generated("RecordClassBuilder")
        private final String test;

        @javax.annotation.processing.Generated("RecordClassBuilder")
        public final String test() {
            return test;
        }

        /*@ public  normal_behavior 
          @ requires true;
          @ ensures test == this.test;
          @ assignable this.*;

          @*/
        @javax.annotation.processing.Generated("RecordClassBuilder")
<<<<<<<< HEAD:key.core/pipelineTests/records/expected/07_AutoboxingTransformer/InnerRecord.java
        MyRecord(String test) {
            //Created by RecordClassBuilder.java:242
========
        public MyRecord(String test) {
            //Created by RecordClassBuilder.java:132
>>>>>>>> 45fe6da35e (Run lambda desugaring before JML processing; regenerate snapshots):key.core/pipelineTests/records/expected/06_LambdaReplacer/InnerRecord.java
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
    }
}
