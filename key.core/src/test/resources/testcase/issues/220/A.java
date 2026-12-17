class A {
    /*@ requires a;
      @ ensures true;
      @ {| requires b;
      @    ensures true;
      @ also
      @    requires c;
      @    ensures true;
      @ |}
      @*/
    void m(boolean a, boolean b, boolean c) {}
}
