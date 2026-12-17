/**
 * The name before .this in a specification denotes the lexically enclosing class with that name,
 * also when a top-level class has the same name (JLS 15.8.4). Here the top-level class is the
 * superclass of the outermost class.
 */
public class QualifiedThisShadow extends Shadow {

    public class Shadow {
        int x;

        public final class In {
            /*@ public normal_behavior
              @ ensures \result == Shadow.this.x;
              @*/
            public int inner() {
                return x;
            }

            // Wrong: Shadow.this is the object of the member class Shadow. The method returns
            // the field that the outermost object inherits from the top-level class Shadow.
            /*@ public normal_behavior
              @ ensures \result == Shadow.this.x;
              @*/
            public int outerWrong() {
                return QualifiedThisShadow.this.x;
            }
        }
    }
}

/** A top-level class with the name of the member class QualifiedThisShadow.Shadow. */
class Shadow {
    int x;
}
