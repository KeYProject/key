public class CtorInvocationMethod {

    int y;

    int get() {
        return 4;
    }

    public CtorInvocationMethod(int a) {
        y = a;
    }

    public CtorInvocationMethod() {
        this(get());
    }
}
