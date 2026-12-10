// exceptionClass: BuildingException
// msgContains: Identifier p not found

// A private field is accessible only in the top-level class that contains its declaration
// (JLS 6.6.1).
class PrivateOwner {
    private int p;
}

class PrivateFieldOfOtherClass {
    /*@ public normal_behaviour
      @  ensures \result == d.p;
      @*/
    public int m(PrivateOwner d) { return 0; }
}
