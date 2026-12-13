/** N9Mid hides N9Top.f with a private field. In inherits neither, so f denotes N9.this.f. */
public class N9 {
    int f = 7;
    public final class In extends N9Mid { int r() { return f; } }
    public static int run() { N9 o = new N9(); In i = o.new In(); return i.r(); }
}
class N9Top { int f = 1; }
class N9Mid extends N9Top { private int f = 2; }
