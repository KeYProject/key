class DatatypeBridge {
    /*@ \datatype Nat {
      @   zero();
      @   succ(Nat pred);
      @   int len(Nat n);
      @   len(zero()) = 0;
      @   len(succ(p)) = 1 + len(p);
      @ };
      @*/

    //@ ghost Nat counter;

    /*@ normal_behavior
      @ ensures counter == zero();
      @ ensures len(counter) == 0;
      @*/
    void reset() {
        //@ set counter = zero();
    }

    /*@ normal_behavior
      @ requires (\forall Nat n; n == zero() || (\exists Nat p; n == succ(p)));
      @ ensures (\forall Nat n; \match n { case zero() => true; case succ(p) => true; });
      @*/
    void quantified() {
    }
}
