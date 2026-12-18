package pk;

record R(int x) {
    /*@ public normal_behavior
      @ requires x >= 0;
      @ ensures this.x == x; @*/
    public R {
    }

    public int one() { return 1; }
}
