public class QualifiedThis {
    int x;

    public class G {
        int y;

        public class H {
            int seen;
            public H() { seen = x; }

            /*@ public normal_behavior
              @ ensures \result == G.this.y;
              @*/
            public int readG() { return G.this.y; }

            /*@ public normal_behavior
              @ ensures \result == G.this.y + 1;
              @*/
            public int readGWrong() { return G.this.y; }
        }

        /*@ public normal_behavior
          @ ensures \result == QualifiedThis.this.x;
          @*/
        public int viaQualifiedThis() { H h = G.this.new H(); return h.seen; }

        /*@ public normal_behavior
          @ ensures \result == QualifiedThis.this.x + 1;
          @*/
        public int viaQualifiedThisWrong() { H h = G.this.new H(); return h.seen; }
    }
}
