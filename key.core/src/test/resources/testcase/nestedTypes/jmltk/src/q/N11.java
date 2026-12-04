package q;
/** In extends p.N11A, whose package-private field f is not inherited in q, so f denotes N11.this.f. */
public class N11 {
    int f = 7;
    public final class In extends p.N11A { int r() { return f; } }
    public static int run() { N11 o = new N11(); In i = o.new In(); return i.r(); }
}
