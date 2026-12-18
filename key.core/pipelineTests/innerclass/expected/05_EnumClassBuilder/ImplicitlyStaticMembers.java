public class ImplicitlyStaticMembers {

    static final class Kind extends java.lang.Enum {

        public static final Kind A = new Kind();

        int a = 1;

        private Kind() {
        }

        private static String[] $enumConstantNames = { "A" };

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

    public static class Member {

        int a = 1;

        public Member() {
            a = 2;
        }
    }
}
