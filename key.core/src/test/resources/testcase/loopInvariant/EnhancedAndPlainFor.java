class EnhancedAndPlainFor {
    /*@ normal_behavior
      @ requires a != null;
      @ ensures true;
      @*/
    void m(int[] a) {
        /*@ loop_invariant 0 <= \index && \index <= a.length;
          @ decreases a.length - \index;
          @ assignable \strictly_nothing;
          @*/
        for (int v : a) {
        }
        int x = 0;
        for (int i = 0; i < 1; i++) {
            x++;
        }
        //@ assert x == 1;
    }
}
