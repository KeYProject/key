class Parent {
    int g;
}

public class SuperField extends Parent {
    //@ ensures \result == 4;
    public static int foo() {
        return super.g;
    }
}
