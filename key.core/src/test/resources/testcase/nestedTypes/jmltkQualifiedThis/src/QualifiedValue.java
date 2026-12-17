public class QualifiedValue {
    public class V {
        public class H {
            /*@ public normal_behavior
              @ ensures \result == false;
              @*/
            public boolean same() {
                Object o = V.this;
                return o == this;
            }

            // False: V.this is the enclosing V, not this H.
            /*@ public normal_behavior
              @ ensures \result == true;
              @*/
            public boolean sameWrong() {
                Object o = V.this;
                return o == this;
            }

            /*@ public normal_behavior
              @ ensures \result == true;
              @*/
            public boolean isV() {
                Object o = V.this;
                return o instanceof V;
            }

            // False: V.this is a QualifiedValue.V, not a top-level V.
            /*@ public normal_behavior
              @ ensures \result == true;
              @*/
            public boolean isTopWrong() {
                Object o = V.this;
                return o instanceof TopV;
            }
        }
    }
}
