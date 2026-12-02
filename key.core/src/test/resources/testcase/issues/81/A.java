class A {
    //@ model int mf;
    //@ accessible mf : f;
    int f;

    /*@ requires f == 3;
      @ ensures mf == \old(mf);
      @*/
    void m() {
        f = 3;
    }
}
