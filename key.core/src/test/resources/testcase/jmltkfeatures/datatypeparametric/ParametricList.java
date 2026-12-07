class ParametricList {
    /*@ \datatype List<A> {
      @   nil();
      @   cons(A head, List<A> tail);
      @   int plen(List<A> xs) =
      @     \match xs { case nil() => 0; case cons(h, t) => 1 + plen(t); };
      @ };
      @*/

    /*@ normal_behavior
      @ requires (\forall List<Integer> xs; plen(xs) >= 0);
      @ ensures (\forall List<Integer> xs; plen(xs) == plen(xs));
      @*/
    void m() {
    }
}
