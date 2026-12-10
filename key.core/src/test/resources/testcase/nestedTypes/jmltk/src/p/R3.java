package p;
/** In inherits m(long) through q.R3Sub, but not the package-private m(int). */
public class R3 {
    final int m(int i) { return 1; }
    public final int m(long l) { return 2; }
    public final class In extends q.R3Sub { int c() { return m(1); } }
    public static int run() { return new R3().new In().c(); }
}
