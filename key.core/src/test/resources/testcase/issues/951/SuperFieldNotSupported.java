class A {
    int field;
}

class SuperFieldNotSupported extends A {
    int field;

    /*@ ensures true; */
    void m() {
        super.field = 20;
        int read = super.field;
    }
}
