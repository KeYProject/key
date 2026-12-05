public class MultiDimArray {
    public boolean[][] a;
    public int i;

    public void m() {
        /*@ loop_invariant true;
          @ assignable a[*][*];
          @ decreasing i;
          @*/
        while (i > 0)
            i--;
    }
}
