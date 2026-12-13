public class CtorInvocationSuper extends SuperBase {

    public CtorInvocationSuper(int a) {
    }

    public CtorInvocationSuper() {
        this(super.get());
    }
}

class SuperBase {

    int get() {
        return 4;
    }
}
