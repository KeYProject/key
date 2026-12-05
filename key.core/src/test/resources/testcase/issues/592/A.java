class A {
    A a;

    //@ model int strange;
    //@ represents strange = a == null ? 0 : a.strange + 1;

    //@ ensures false;
    void m() {
    }
}
