public class HiddenField {
    public class G {
        int y;

        public class H {
            int y;

            // The field y of H does not hide the field y of the enclosing instance G.this.
            /*@ public normal_behavior
              @ ensures \result == G.this.y;
              @*/
            public int fieldOfG() {
                return G.this.y;
            }

            /*@ public normal_behavior
              @ ensures \result == H.this.y;
              @*/
            public int fieldOfGWrong() {
                return G.this.y;
            }
        }
    }
}
