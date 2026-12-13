public class CtorInvocationOwnSuper extends OwnSuperBase {

    public CtorInvocationOwnSuper(int a) {
    }

    public CtorInvocationOwnSuper() {
        this(CtorInvocationOwnSuper.super.get());
    }
}

class OwnSuperBase {

    int get() {
        return 4;
    }
}
