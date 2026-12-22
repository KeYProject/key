final class EnhancedForLabel {
    /*@ normal_behaviour
      @ ensures true;
      @ assignable \strictly_nothing;
      @*/
    void run(int[] a) {
        for (int v : a) {
            //@ mark:
        }
    }
}
