// exceptionClass: BuildingException
// msgContains: Identifier x not found

// The class of the receiver has no member x: the private field of HiddenMid hides the public
// field of HiddenBase and is not inherited (JLS 8.2, 8.3, 15.11.1).
class HiddenBase {
    public int x;
}

class HiddenMid extends HiddenBase {
    private int x;
}

class HiddenSub extends HiddenMid {
}

class HiddenFieldThroughReceiver {
    /*@ public normal_behaviour
      @  ensures \result == c.x;
      @*/
    public int m(HiddenSub c) { return 0; }
}
