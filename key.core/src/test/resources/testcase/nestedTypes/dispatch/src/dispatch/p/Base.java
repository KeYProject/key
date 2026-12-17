package dispatch.p;

/**
 * Methods overridden, or not overridden, by subclasses in package dispatch.q.
 */
public class Base {
    protected int prot() {
        return 1;
    }

    int pack() {
        return 1;
    }

    public static int callProt(Base b) {
        return b.prot();
    }

    public static int callPack(Base b) {
        return b.pack();
    }
}
