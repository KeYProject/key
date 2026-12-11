public class CtorInvocationOuter {

    int x;

    int get() {
        return 4;
    }

    public class Sibling {
    }

    public class Inner {

        public Inner(int a) {
        }

        public Inner(Object o) {
        }

        public Inner() {
            this(x);
        }

        public Inner(boolean b) {
            this(CtorInvocationOuter.this.x);
        }

        public Inner(char c) {
            this(get());
        }

        public Inner(long l) {
            this(new Sibling());
        }
    }
}
