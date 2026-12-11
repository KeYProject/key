public class MultiDimArray {
    public boolean[][] a;
    public boolean[][][] b;
    public int i;

    public void m() {
        /*@ loop_invariant true;
          @ assignable a[*][*];
          @ decreasing i;
          @*/
        while (i > 0)
            i--;

        /*@ loop_invariant true;
          @ assignable a[*][0];
          @ decreasing i;
          @*/
        while (i > 0)
            i--;

        /*@ loop_invariant true;
          @ assignable b[*][*][*];
          @ decreasing i;
          @*/
        while (i > 0)
            i--;
    }
}
