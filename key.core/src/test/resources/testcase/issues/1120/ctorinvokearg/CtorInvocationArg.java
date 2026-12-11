public class CtorInvocationArg {

    int x;
    int y;

    //@ ensures y == a;
    public CtorInvocationArg(int a) {
        y = a;
    }

    //@ ensures y == x;
    public CtorInvocationArg() {
        this(x);
    }
}
