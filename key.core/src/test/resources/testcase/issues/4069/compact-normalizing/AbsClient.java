public class AbsClient {
    /*@ public behavior
      @ ensures \result == -5;
      @*/
    public static int wrong() {
        return new Abs(-5).value();
    }
}
