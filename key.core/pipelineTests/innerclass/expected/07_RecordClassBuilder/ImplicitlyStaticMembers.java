public class ImplicitlyStaticMembers {

    static final class Kind extends Enum {
        //@ static invariant A != null;
        //@ static invariant (\forall Kind x; A == x);

        public static final Kind A = new Kind();

        int a = 1;

        private static String[] $enumConstantNames = { "A" };

        public static Kind[] values() {
            return new Kind[] { A };
        }

        public static Kind valueOf(String name) {
            if ("A".equals(name))
                return A;
            throw new IllegalArgumentException();
        }

        public String name() {
            return $enumConstantNames[ordinal()];
        }

        public int ordinal() {
            if (this == A)
                return 0;
            return 0;
        }
    }
}

interface Holder {

    static class Member {

        int a = 1;

        public Member() {
            a = 2;
        }
    }
}
