public interface Example {

    /*@ public behavior
      @  assignable \strictly_nothing;
      @ model \bigint multiplicity(nullable Object elem);
      @*/

    /*@ public instance invariant (\forall Object o; multiplicity(o) >= 0);
      @ public instance invariant multiplicity(null) >= 0;
      @*/
}
