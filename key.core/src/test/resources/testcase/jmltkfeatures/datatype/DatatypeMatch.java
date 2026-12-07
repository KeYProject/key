class DatatypeMatch {
    /*@ \datatype Nat {
      @   zero();
      @   succ(Nat pred);
      @ };
      @*/
    /*@ normal_behavior
      @ ensures \match succ(zero()) { case zero() => false; case succ(p) => true; };
      @*/
    void m() {
    }
}
