public class InnerCreation {

    public class Inner {
    }

    public static Object make() {
        return new Inner();
    }
}
