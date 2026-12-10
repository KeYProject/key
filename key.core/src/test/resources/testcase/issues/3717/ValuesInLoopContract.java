import java.util.Iterator;

public class ValuesInLoopContract {
    static class Ints implements Iterable {
        @Override
        public Iterator iterator() {
            return null;
        }
    }

    /*@ public normal_behavior
      @ requires ints != null;
      @ ensures true;
      @ assignable \nothing;
      @*/
    public static int sum(Ints ints) {
        int result = 0;

        /*@ loop_contract normal_behavior
          @ requires ints != null;
          @ ensures \values.length >= 0;
          @ decreases \values.length;
          @ assignable \nothing;
          @*/
        for (Object x : ints) {
            ++result;
        }

        return result;
    }
}
