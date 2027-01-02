/*
 * Test fixture for GhostLabelTest#oldWithVariableNotVisibleAtGhostLabelIsRejected.
 *
 * The local variable y is declared after the ghost label "mark", so y is not in scope at the
 * label. The reference \old(mark, y) must be rejected while loading the specification.
 */
final class UnmappedLabel {
    /*@ normal_behaviour
      @ ensures true;
      @ assignable \strictly_nothing;
      @*/
    void run() {
        //@ mark:
        int y = 0;
        y = 1;
        //@ assert \old(mark, y) == 0;
    }
}
