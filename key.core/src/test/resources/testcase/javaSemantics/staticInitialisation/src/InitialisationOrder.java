/**
 * The class of a new object is initialized before the arguments of the constructor are
 * evaluated (JLS 12.4.1, 15.9.4). The argument of the creation in create() reads the value
 * that the static initializer of InitialisedFirst has written.
 */
public class InitialisationOrder {
    public static int value;

    public static int read() {
        return value;
    }

    public static int create() {
        InitialisedFirst c = new InitialisedFirst(read());
        return c.seen;
    }
}
