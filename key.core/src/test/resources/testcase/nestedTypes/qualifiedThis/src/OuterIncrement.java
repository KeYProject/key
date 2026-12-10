/**
 * Increments and compound assignments on a field of the enclosing instance. The type of the
 * qualified this OuterIncrement.this is the class OuterIncrement (JLS 15.8.4).
 */
public class OuterIncrement {
    int x;

    public final class In {
        void inc() {
            OuterIncrement.this.x++;
            x++;
            x += 10;
            OuterIncrement.this.x += 100;
        }
    }

    /*@ public normal_behavior
      @ ensures \result == 112;
      @*/
    public static int increment() {
        OuterIncrement o = new OuterIncrement();
        In i = o.new In();
        i.inc();
        return o.x;
    }

    /*@ public normal_behavior
      @ ensures \result == 0;
      @*/
    public static int incrementWrong() {
        OuterIncrement o = new OuterIncrement();
        In i = o.new In();
        i.inc();
        return o.x;
    }
}
