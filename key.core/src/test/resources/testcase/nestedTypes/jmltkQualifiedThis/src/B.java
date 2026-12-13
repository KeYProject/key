public class B extends S {
    public class S {
        public class H {
            /*@ public normal_behavior
              @ ensures \result == false;
              @*/
            public boolean isB() {
                Object o = S.this;
                return o instanceof B;
            }

            // False: S.this is the enclosing B.S, which is not a B.
            /*@ public normal_behavior
              @ ensures \result == true;
              @*/
            public boolean isBWrong() {
                Object o = S.this;
                return o instanceof B;
            }
        }
    }
}
