public class Client {
    /*@ public normal_behavior
      @ ensures \result == -1;
      @*/
    public static int makeNegative() {
        return new Positive(-1).value();
    }

    /*@ public normal_behavior
      @ ensures \result == 7;
      @*/
    public static int makePositive() {
        return new Positive(7).value();
    }
}
