public class SpecifiedClient {
    /*@ public normal_behavior
      @ ensures \result == 7;
      @*/
    public static int make() {
        return new Specified(7).value();
    }
}
