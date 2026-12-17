// position: 10/26
// verbose: true
// noException: false

// A depends clause is not a clause of a specification case.

class NamedAccessInContract {

    /*@ public normal_behaviour
      @  accessible \inv : \everything;
      @*/
    /*@ pure */int m() { return 0; }
}
