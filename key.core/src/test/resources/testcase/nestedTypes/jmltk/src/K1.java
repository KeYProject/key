public class K1 {
    int tag;

    /*@ public normal_behavior
      @ ensures \result == 10 + tag;
      @ assignable \strictly_nothing;
      @*/
    private /*@ helper @*/ int m(int i) {
        return 10 + tag;
    }

    /*@ public normal_behavior
      @ ensures \result == 20 + tag;
      @ assignable \strictly_nothing;
      @*/
    /*@ helper @*/ int m(long l) {
        return 20 + tag;
    }

    public final class In extends K1 {
        // Java (critique-3/java/j11): m(long) on this. m(int) is private, In does not inherit it.
        /*@ public normal_behavior
          @ ensures \result == 20 + this.tag;
          @*/
        public int call() {
            return m(1);
        }

        // the private m(int) on this
        /*@ public normal_behavior
          @ ensures \result == 10 + this.tag;
          @*/
        public int callPrivateOnThis() {
            return m(1);
        }

        // the private m(int) on the enclosing instance
        /*@ public normal_behavior
          @ ensures \result == 10 + K1.this.tag;
          @*/
        public int callPrivateOnOuter() {
            return m(1);
        }
    }
}
