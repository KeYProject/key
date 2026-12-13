/**
 * The name before .this in a specification is a type name (JLS 15.8.4). It denotes the lexically
 * enclosing class with that name. A field or a parameter with the same name does not change
 * that.
 */
public class QualifiedThisName {
    int x;

    public class Mid {
        int x;

        public final class WithField {
            // a field with the name of the enclosing class Mid
            QualifiedThisName Mid;

            /*@ public normal_behavior
              @ ensures \result == Mid.this.x;
              @*/
            public int inner() {
                return x;
            }

            // Wrong: Mid.this is the Mid object. The method returns the field of the outermost
            // object.
            /*@ public normal_behavior
              @ ensures \result == Mid.this.x;
              @*/
            public int outerWrong() {
                return QualifiedThisName.this.x;
            }
        }

        public final class WithParameter {
            /*@ public normal_behavior
              @ ensures \result == Mid.this.x;
              @*/
            public int inner(QualifiedThisName Mid) {
                return x;
            }

            // Wrong: Mid.this is the Mid object. The method returns the field of the outermost
            // object.
            /*@ public normal_behavior
              @ ensures \result == Mid.this.x;
              @*/
            public int outerWrong(QualifiedThisName Mid) {
                return QualifiedThisName.this.x;
            }
        }
    }
}
