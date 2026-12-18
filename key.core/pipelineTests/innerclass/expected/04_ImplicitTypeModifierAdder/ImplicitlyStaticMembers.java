public class ImplicitlyStaticMembers {

    static enum Kind {

        A;

        int a = 1;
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
