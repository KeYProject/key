package inherit.p;

/**
 * Inheritance of package-private members through a class of another package. ChainSub is in package
 * inherit.q and does not inherit open and get(), so its subclass In does not inherit them either (JLS
 * 8.2). In In, both names denote members of the enclosing instance.
 */
public class Chain {
    int open;

    final int get() {
        return open;
    }

    public final class In extends inherit.q.ChainSub {
        int read() {
            return open;
        }

        int call() {
            return get();
        }

        void write() {
            open = 5;
        }
    }

    /*@ public normal_behavior
      @ ensures \result == 3357;
      @*/
    public static int select() {
        Chain o = new Chain();
        o.open = 3;
        In i = o.new In();
        ((Chain) i).open = 7;
        int r = i.read() * 10 + i.call();
        i.write();
        return r * 100 + o.open * 10 + ((Chain) i).open;
    }

    /*@ public normal_behavior
      @ ensures \result == 7735;
      @*/
    public static int selectWrong() {
        Chain o = new Chain();
        o.open = 3;
        In i = o.new In();
        ((Chain) i).open = 7;
        int r = i.read() * 10 + i.call();
        i.write();
        return r * 100 + o.open * 10 + ((Chain) i).open;
    }
}
