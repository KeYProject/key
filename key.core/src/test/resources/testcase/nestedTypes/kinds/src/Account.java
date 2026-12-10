/**
 * An account with nested types of each kind that KeY handles. The constructor contracts depend
 * on the order of field initializers and constructor body, or on the enclosing instance. The
 * contracts whose name ends in "Wrong" or that claim a wrong order are not provable.
 */
public class Account {
    int balance;

    /*@ public normal_behavior
      @ ensures this.balance == initial;
      @*/
    public Account(int initial) {
        balance = initial;
    }

    /**
     * A static nested class. Its field initializer runs before the constructor body.
     */
    public static class Limit {
        int max = 100;

        /*@ public normal_behavior
          @ ensures this.max == 500;
          @*/
        public Limit() {
            max = 500;
        }

        /*@ public normal_behavior
          @ ensures this.max == m;
          @*/
        public Limit(int m) {
            super();
            max = m;
        }

        /*@ public normal_behavior
          @ ensures this.max == 100;
          @*/
        public Limit(boolean initializerLast) {
            max = 500;
        }

        /*@ public normal_behavior
          @ ensures \result == max;
          @ assignable \nothing;
          @*/
        public int currentMax() {
            return max;
        }

        /*@ public normal_behavior
          @ ensures \result == 2;
          @*/
        public int outerFee() {
            return fee();
        }

        /*@ public normal_behavior
          @ ensures \result == 1;
          @*/
        public int outerFeeWrong() {
            return fee();
        }

        /**
         * An inner class of a static nested class. Its enclosing instance is a limit.
         */
        public class Rule {
            /*@ public normal_behavior
              @ requires \invariant_for(Limit.this);
              @ ensures \result == Limit.this.max;
              @*/
            public int ownerMax() {
                return currentMax();
            }

            /*@ public normal_behavior
              @ requires \invariant_for(Limit.this);
              @ ensures \result == 0;
              @*/
            public int ownerMaxWrong() {
                return currentMax();
            }

            /*@ public normal_behavior
              @ ensures \result == 2;
              @*/
            public int outerFee() {
                return fee();
            }

            /*@ public normal_behavior
              @ ensures \result == 1;
              @*/
            public int outerFeeWrong() {
                return fee();
            }
        }
    }

    /**
     * An inner class. Its constructor receives the enclosing account.
     */
    public class Entry {
        int amount = 1;
        int balanceBefore;

        /*@ public normal_behavior
          @ ensures this.amount == a;
          @ ensures this.balanceBefore == Account.this.balance;
          @*/
        public Entry(int a) {
            amount = a;
            balanceBefore = balance;
        }

        /*@ public normal_behavior
          @ ensures this.amount == 10;
          @ ensures this.balanceBefore == Account.this.balance;
          @*/
        public Entry() {
            this(10);
        }

        /*@ public normal_behavior
          @ ensures this.amount == 1;
          @*/
        public Entry(boolean initializerLast) {
            amount = 2;
        }

        /*@ public exceptional_behavior
          @ signals_only IllegalArgumentException;
          @*/
        public Entry(String reason) {
            this(fail(reason));
        }

        // The enclosing instance is fixed when the Entry is created (JLS 8.1.3, 15.9.2). It is
        // the enclosing instance also when the arguments of this(...) throw an exception.
        /*@ public exceptional_behavior
          @ signals_only IllegalArgumentException;
          @ signals (IllegalArgumentException) Account.this != null;
          @*/
        public Entry(String reason, boolean enclosingStored) {
            this(fail(reason));
        }

        // Wrong: the enclosing instance is not null (JLS 15.9.4).
        /*@ public exceptional_behavior
          @ signals_only IllegalArgumentException;
          @ signals (IllegalArgumentException) Account.this == null;
          @*/
        public Entry(String reason, int enclosingMissing) {
            this(fail(reason));
        }

        /*@ public normal_behavior
          @ ensures Account.this.balance == 5;
          @*/
        public void reset() {
            balance = 5;
        }

        /*@ public normal_behavior
          @ ensures Account.this.balance == \old(Account.this.balance);
          @*/
        public void resetWrong() {
            balance = 5;
        }

        /*@ public normal_behavior
          @ requires \invariant_for(Account.this);
          @ ensures \result == Account.this.balance;
          @*/
        public int outerBalance() {
            return current();
        }

        /*@ public normal_behavior
          @ requires \invariant_for(Account.this);
          @ ensures \result == 0;
          @*/
        public int outerBalanceWrong() {
            return current();
        }

        /*@ public normal_behavior
          @ ensures \result == 2;
          @*/
        public int outerFee() {
            return fee();
        }

        /*@ public normal_behavior
          @ ensures \result == 1;
          @*/
        public int outerFeeWrong() {
            return fee();
        }

        /**
         * An inner class of an inner class. Its enclosing instance is an entry.
         */
        public class Note {
            int length = 0;

            /*@ public normal_behavior
              @ ensures this.length == 3;
              @*/
            public Note() {
                length = 3;
            }
        }
    }

    /*@ public normal_behavior
      @ ensures \result == balance;
      @ assignable \nothing;
      @*/
    public int current() {
        return balance;
    }

    /*@ public normal_behavior
      @ ensures \result == 2;
      @*/
    public static int fee() {
        return 2;
    }

    /*@ public exceptional_behavior
      @ signals_only IllegalArgumentException;
      @ assignable \nothing;
      @*/
    static int fail(String reason) {
        throw new IllegalArgumentException(reason);
    }

    /**
     * An inner class without a constructor contract. Callers inline its constructor.
     */
    public class Snapshot {
        int seen;

        public Snapshot() {
            seen = balance;
        }
    }

    /**
     * A nested record. It is implicitly static.
     */
    public record Transfer(int from, int to) {
    }

    /*@ public normal_behavior
      @ ensures \result == 7;
      @*/
    public static int target() {
        Transfer t = new Transfer(3, 7);
        return t.to();
    }

    /*@ public normal_behavior
      @ ensures \result == 3;
      @*/
    public static int targetWrong() {
        Transfer t = new Transfer(3, 7);
        return t.to();
    }

    /*@ public normal_behavior
      @ ensures \result == 3;
      @*/
    public int noteLength() {
        Entry e = new Entry();
        Entry.Note n = e.new Note();
        return n.length;
    }

    /*@ public normal_behavior
      @ ensures \result == other.balance;
      @*/
    public int snapshotOf(Account other) {
        Snapshot s = other.new Snapshot();
        return s.seen;
    }

    /*@ public normal_behavior
      @ ensures \result == balance;
      @*/
    public int snapshotOfWrong(Account other) {
        Snapshot s = other.new Snapshot();
        return s.seen;
    }

    /*@ public exceptional_behavior
      @ requires a == null;
      @ signals_only NullPointerException;
      @*/
    public static void snapshotOfNull(/*@ nullable @*/ Account a) {
        Snapshot s = a.new Snapshot();
    }

    /*@ public normal_behavior
      @ requires a == null;
      @ ensures true;
      @*/
    public static void snapshotOfNullWrong(/*@ nullable @*/ Account a) {
        Snapshot s = a.new Snapshot();
    }

    /*@ public normal_behavior
      @ ensures \result == balance;
      @*/
    public int recordedBalance() {
        Entry e = new Entry();
        return e.balanceBefore;
    }

    /*@ public normal_behavior
      @ ensures \result == balance + 1;
      @*/
    public int recordedBalanceWrong() {
        Entry e = new Entry();
        return e.balanceBefore;
    }

    /*@ public normal_behavior
      @ ensures \result == other.balance;
      @*/
    public int recordedBalanceOf(Account other) {
        Entry e = other.new Entry();
        return e.balanceBefore;
    }

    /*@ public normal_behavior
      @ ensures \result == balance;
      @*/
    public int recordedBalanceOfWrong(Account other) {
        Entry e = other.new Entry();
        return e.balanceBefore;
    }
}
