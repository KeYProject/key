public class CtorInvocationInnerCreation {

    public class Inner {
    }

    public CtorInvocationInnerCreation(Object o) {
    }

    public CtorInvocationInnerCreation() {
        this(new Inner());
    }
}
