class Base {
    int x;
}

public class Inherited extends Base {
    //@ ensures \result == 4;
    public static int foo() {
        x = 4;
        return x;
    }
}
