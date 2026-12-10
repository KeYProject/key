package p1;
public class O {
  public O() {}
  int f;
  public final class C extends p2.B {
    public C() {}
    int simple() { return f; }
    int cast() { return ((A) this).f; }
  }
  /*@ public normal_behavior
    @ ensures \result == 37; @*/
  public static int sel() { O o = new O(); o.f = 3; C c = o.new C(); ((A) c).f = 7; return c.simple()*10 + c.cast(); }
  /*@ public normal_behavior
    @ ensures \result == 77; @*/
  public static int selWrong() { O o = new O(); o.f = 3; C c = o.new C(); ((A) c).f = 7; return c.simple()*10 + c.cast(); }
  public static void main(String[] a) { System.out.println(sel()); }
}
