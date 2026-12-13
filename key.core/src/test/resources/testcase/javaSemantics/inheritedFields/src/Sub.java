/**
 * Reads and writes fields that are inherited from declarations of several variables.
 */
public class Sub extends Base implements Limits {
    static final int SUM = HIGH + MAX;

    /*@ public normal_behavior
      @ requires first == 5 && second == 6;
      @ ensures \result == 6;
      @*/
    public int read() {
        return second;
    }

    /*@ public normal_behavior
      @ requires first == 5 && second == 6;
      @ ensures \result == 5;
      @*/
    public int readWrong() {
        return second;
    }

    /*@ public normal_behavior
      @ requires second == 6;
      @ ensures first == 6;
      @ assignable first;
      @*/
    public void write() {
        first = second;
    }

    /*@ public normal_behavior
      @ ensures \result == 6;
      @*/
    public static int constants() {
        return SUM;
    }

    class Inner {
        /*@ normal_behavior
          @ requires Sub.this.second == 6;
          @ ensures \result == 6;
          @*/
        int get() {
            return second;
        }
    }
}
