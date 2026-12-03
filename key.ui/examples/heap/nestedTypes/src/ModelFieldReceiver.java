/**
 * Reads of model fields in ghost code. The receiver of R.this.mf is the enclosing instance, also if
 * the inner class is a subclass of the enclosing class or hides the model field.
 */
public class ModelFieldReceiver extends ModelFieldReceiverBase {

    public final class In extends ModelFieldReceiver {

        /*@ public normal_behavior
          @ requires ModelFieldReceiver.this != null && \invariant_for(ModelFieldReceiver.this);
          @ ensures true;
          @*/
        public void onOuter() {
            //@ ghost int x = ModelFieldReceiver.this.mf;
            //@ assert x == ModelFieldReceiver.this.tag;
            ;
        }

        // Wrong: x is the value of ModelFieldReceiver.this.tag.
        /*@ public normal_behavior
          @ requires ModelFieldReceiver.this != null && \invariant_for(ModelFieldReceiver.this);
          @ ensures true;
          @*/
        public void onOuterWrong() {
            //@ ghost int x = ModelFieldReceiver.this.mf;
            //@ assert x == this.tag;
            ;
        }
    }

    public final class Hiding extends ModelFieldReceiver {
        //@ public model int mf;
        //@ public represents mf = 9;

        /*@ public normal_behavior
          @ requires ModelFieldReceiver.this != null && \invariant_for(ModelFieldReceiver.this);
          @ ensures true;
          @*/
        public void onOuter() {
            //@ ghost int x = ModelFieldReceiver.this.mf;
            //@ assert x == ModelFieldReceiver.this.tag;
            ;
        }

        /*@ public normal_behavior
          @ ensures true;
          @*/
        public void onSuper() {
            //@ ghost int x = super.mf;
            //@ assert x == this.tag;
            ;
        }

        // Wrong: super.mf is the hidden model field.
        /*@ public normal_behavior
          @ ensures true;
          @*/
        public void onSuperWrong() {
            //@ ghost int x = super.mf;
            //@ assert x == 9;
            ;
        }
    }
}

class ModelFieldReceiverBase {
    public int tag;
    //@ public model int mf;
    //@ public represents mf = tag;
}
