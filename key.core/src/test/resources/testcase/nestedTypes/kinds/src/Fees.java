/**
 * An interface with a member class. The member class is implicitly static.
 */
public interface Fees {
    class Flat {
        int fee = 1;

        /*@ public normal_behavior
          @ ensures this.fee == f;
          @*/
        public Flat(int f) {
            fee = f;
        }
    }
}

class FeeUse {
    /*@ public normal_behavior
      @ ensures \result == 2;
      @*/
    public static int flatFee() {
        Fees.Flat flat = new Fees.Flat(2);
        return flat.fee;
    }

    /*@ public normal_behavior
      @ ensures \result == 1;
      @*/
    public static int flatFeeWrong() {
        Fees.Flat flat = new Fees.Flat(2);
        return flat.fee;
    }
}
