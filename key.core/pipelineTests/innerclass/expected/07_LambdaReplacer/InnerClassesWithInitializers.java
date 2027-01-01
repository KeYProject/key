public class InnerClassesWithInitializers {

    public class Nested {

        int a = 1;

        public Nested() {
            a = 2;
        }

        public Nested(int i) {
            super();
            a = i;
        }
    }

    public static class StaticNested {

        int a = 1;

        public StaticNested() {
            a = 2;
        }

        public StaticNested(int i) {
            super();
            a = i;
        }
    }

    public class InnerWithThisConstructorInvocation {

        int a = 1;

        public InnerWithThisConstructorInvocation(int i) {
            a = i;
        }

        public InnerWithThisConstructorInvocation() {
            this(5);
        }
    }
}
