public class ImplicitlyStaticMembers {

    enum Kind {

        A;

        int a = 1;
    }
}

interface Holder {

    class Member {

        int a = 1;

        public Member() {
            a = 2;
        }
    }
}
