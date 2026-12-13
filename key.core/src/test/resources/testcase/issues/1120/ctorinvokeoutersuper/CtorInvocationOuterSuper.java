public class CtorInvocationOuterSuper extends OuterBase {

    public class Inner {

        public Inner(int a) {
        }

        public Inner() {
            this(CtorInvocationOuterSuper.super.get());
        }
    }
}

class OuterBase {

    int get() {
        return 4;
    }
}
