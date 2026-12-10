// exceptionClass: BuildingException
// msgContains: Cannot resolve 'K'

// The class inherits two fields K, one from its superclass and one from its interface. The
// simple name is ambiguous (JLS 8.3).
interface AmbiguousInterface {
    int K = 1;
}

class AmbiguousSuperclass {
    int K;
}

class AmbiguousInheritedField extends AmbiguousSuperclass implements AmbiguousInterface {
    /*@ public normal_behaviour
      @  ensures \result == K;
      @*/
    public int m() { return 0; }
}
