class A {
    byte b;
    short s;
    char c;
    int i;
    long l;

    /*@ requires a != null;
      @ ensures true;
      @*/
    void mByte(A a) {
        //@ assert a.b <= 127;
    }

    /*@ requires a != null;
      @ ensures true;
      @*/
    void mShort(A a) {
        //@ assert a.s <= 32767;
    }

    /*@ requires a != null;
      @ ensures true;
      @*/
    void mChar(A a) {
        //@ assert a.c <= 65535;
    }

    /*@ requires a != null;
      @ ensures true;
      @*/
    void mInt(A a) {
        //@ assert a.i <= 2147483647;
    }


    /*@ requires a != null;
      @ ensures true;
      @*/
    void mLocal(A a) {
        byte local = a.b;
        //@ assert local <= 127;
    }

    /*@ requires a != null;
      @ ensures true;
      @*/
    void mLong(A a) {
        //@ assert a.l <= 9223372036854775807L;
    }
}
