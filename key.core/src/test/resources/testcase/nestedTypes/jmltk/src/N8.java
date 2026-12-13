/** A private method m(int) of the enclosing class and an inherited m(long): In calls this.m(long). */
public class N8 {
    private int m(int i) { return 1; }
    final int m(long l) { return 2; }
    public final class In extends N8 { int c() { return m(1); } }
    public static int run() { N8 o = new N8(); In i = o.new In(); return i.c(); }
}
