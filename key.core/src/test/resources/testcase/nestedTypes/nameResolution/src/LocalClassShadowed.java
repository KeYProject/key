public class LocalClassShadowed {
    /*@ public normal_behavior
      @ ensures \result == 2;
      @ assignable \nothing;
      @*/
    public int value() { return 2; }
}
