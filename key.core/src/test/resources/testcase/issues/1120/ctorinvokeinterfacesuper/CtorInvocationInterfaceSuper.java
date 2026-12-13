public class CtorInvocationInterfaceSuper {

    public class Inner implements SuperGetter {

        public Inner(int a) {
        }

        public Inner() {
            this(SuperGetter.super.get());
        }
    }
}

interface SuperGetter {

    default int get() {
        return 5;
    }
}
