package pk;

public class Outer {
    public static class Base {
    }

    public static class Ex extends Exception {
    }

    public interface Shape {
    }

    public static class Inner extends Base implements Shape {
        public int get(Base b) throws Ex { return 1; }
    }
}
