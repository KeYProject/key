// exceptionClass: BuildingException
// msgContains: Identifier v not found

// A name with a receiver denotes a member of the class of the receiver (JLS 15.11.1). The field v
// is a member of the enclosing class only.
class ReceiverNotEnclosing {
    int v;

    class Inner {
        /*@ public normal_behaviour
          @  ensures \result == this.v;
          @*/
        public int m() { return 0; }
    }
}
