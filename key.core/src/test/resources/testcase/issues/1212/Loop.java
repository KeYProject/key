public class Loop {
    //@ ensures true;
    public void foo() {
        //@ maintaining true;
        for (int i = 0; i < 1; i++) {
        }
        //@ maintaining true;
        for (int i = 0; i < 1; i++) {
        }

        //@ assert true;

        // The outer loop variable is visible in the invariant of the nested loop.
        //@ maintaining i >= 0;
        for (int i = 0; i < 1; i++) {
            //@ maintaining i >= 0 && j >= 0;
            for (int j = 0; j < 1; j++) {
            }
        }
    }
}
