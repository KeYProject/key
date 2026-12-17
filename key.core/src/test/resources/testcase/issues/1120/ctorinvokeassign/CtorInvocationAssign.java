public class CtorInvocationAssign {

    int x;

    public CtorInvocationAssign(int a) {
    }

    public CtorInvocationAssign() {
        this(x = 1);
    }
}
