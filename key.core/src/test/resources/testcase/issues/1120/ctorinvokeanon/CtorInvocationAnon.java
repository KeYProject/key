public class CtorInvocationAnon {

    public CtorInvocationAnon(int a) {
    }

    public CtorInvocationAnon() {
        this(new Object() {
            int z = 1;

            int g() {
                return z;
            }

            public int hashCode() {
                return this.z + g();
            }
        }.hashCode());
    }
}
