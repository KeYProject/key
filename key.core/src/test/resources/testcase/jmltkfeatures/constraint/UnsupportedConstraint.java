class UnsupportedConstraint {
    int v;

    /*@ constraint v == \old(v);
      @*/
    /*@ invariant v >= 0;
      @*/
    /*@ normal_behavior
      @ ensures true;
      @*/
    void set(int x) {
        v = x;
    }
}
