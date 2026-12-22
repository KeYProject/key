public class DeeplyNested {

    public class Middle {

        public class Inner {

            int a = 1;

            public Inner() {
                a = 2;
            }
        }
    }

    interface Holder {

        public static class Member {

            int a = 1;

            public Member() {
                a = 2;
            }
        }
    }
}
