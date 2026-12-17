public class A {
    public static class Pub {}

    protected static class Prot {}

    static class Pack {}

    private static class Priv {}

    private class Inner {}

    void create() {
        new Priv();
        new Inner();
    }
}
