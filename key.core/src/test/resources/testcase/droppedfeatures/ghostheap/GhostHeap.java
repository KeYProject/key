final class GhostHeap {
    int x;

    //@ ghost \dl_Heap capturedHeap = \dl_heap();

    /*@ normal_behaviour
      @ ensures true;
      @ assignable \strictly_nothing;
      @*/
    void capture() {
        //@ set capturedHeap = \dl_heap();
        //@ assert capturedHeap == \dl_heap();
        x = 1;
    }
}
