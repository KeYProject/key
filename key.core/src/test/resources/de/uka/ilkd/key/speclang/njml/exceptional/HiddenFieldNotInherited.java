// exceptionClass: BuildingException
// msgContains: Cannot resolve 'x'

// The private field x of HiddenMiddle hides the public field of HiddenTop (JLS 8.3) and is not
// inherited (JLS 8.2). The class has no member x.
class HiddenTop {
    public int x;
}

class HiddenMiddle extends HiddenTop {
    private int x;
}

class HiddenFieldNotInherited extends HiddenMiddle {
    /*@ public normal_behaviour
      @  ensures \result == x;
      @*/
    public int m() { return 0; }
}
