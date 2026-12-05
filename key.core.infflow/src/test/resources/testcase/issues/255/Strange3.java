class Strange3 {

    /*@ requires true;
      @ determines \result \by l;
      @*/
    boolean m(boolean h, boolean l) {

        /*@ loop_invariant true;
          @ decreases 0;
          @ determines l \by \itself;
          @*/
        while(l) {
            return h;
        }

        return false;
    }
}
