/**
 * Contracts of methods called on a qualified this. The receiver of QualifiedReceiver.this.get() is
 * the enclosing instance (JLS 15.8.4), also if the inner class is a subclass of the enclosing class.
 */
public class QualifiedReceiver {
    int tag;

    /*@ public normal_behavior
      @ ensures \result == tag;
      @ assignable \strictly_nothing;
      @*/
    public /*@ helper @*/ int get() {
        return tag;
    }

    public final class In extends QualifiedReceiver {
        /*@ public normal_behavior
          @ ensures \result == QualifiedReceiver.this.tag;
          @*/
        public int onOuter() {
            return QualifiedReceiver.this.get();
        }

        /*@ public normal_behavior
          @ ensures \result == this.tag;
          @*/
        public int onOuterWrong() {
            return QualifiedReceiver.this.get();
        }

        /*@ public normal_behavior
          @ ensures \result == this.tag;
          @*/
        public int onThis() {
            return this.get();
        }
    }
}
