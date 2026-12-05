final class A {

    private A[] field;
    private A field2;

    /*@ ensures \typeof(field) == \type(A[]); */
    void m() {  }

    /*@ ensures \typeof(field2) == \type(A); */
    void n() {  }
}
