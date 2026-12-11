public class StaticInit {
    int x;
    static int y;

    static {
        y = x;
    }
}
