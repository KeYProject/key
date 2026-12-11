class A {
    /*@ requires true;
      @ ensures true;
      @ assignable \everything;
      @*/
    void m() {
        int i = 5;
        /*@ loop_invariant i >= 0;
          @ decreases i;
          @ accessible \everything;     // typo (should be assignable)
          @*/
        while (i > 0) {
            i--;
        }
    }
}
