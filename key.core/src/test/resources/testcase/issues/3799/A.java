public class A {
    public final Object o;

    /*@ ensures true; requires true; */
    public A() {
        o = new Object();
        //@ assert o != null;
    }
}
