class A {
    byte b;

    /*@ requires a != null;
      @ ensures true;
      @*/
    void m(A a) {
        //@ assert a.b <= 127;
    }
}
