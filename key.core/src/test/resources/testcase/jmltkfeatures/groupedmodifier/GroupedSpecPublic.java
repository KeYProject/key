class GroupedSpecPublic {
    //@ public invariant true;

    /*@ spec_public */ private int value;

    int value() {
        return value;
    }
}

class GroupedSpecPublicUser {
    /*@ normal_behavior
      @ requires gsp != null;
      @ ensures gsp.value >= 0;
      @*/
    void m(GroupedSpecPublic gsp) {
    }
}
