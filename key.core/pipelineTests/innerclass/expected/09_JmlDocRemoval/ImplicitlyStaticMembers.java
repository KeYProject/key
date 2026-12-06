public class ImplicitlyStaticMembers {

    static final class Kind extends java.lang.Enum {

        public static final Kind A = new Kind();

        int a = 1;

        private static String[] $enumConstantNames = new String[] { "A" };

        public static Kind[] values() {
            return new Kind[] { A };
        }

        public static Kind valueOf(String string) {
            for (Kind e : values()) {
                if (e.name().equals(string))
                    return e;
            }
            throw new IllegalArgumentException();
        }

        public String name() {
            return $enumConstantNames[ordinal()];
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
