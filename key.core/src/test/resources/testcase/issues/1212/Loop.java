public class Loop {
    //@ ensures true;
    public void foo() {
        //@ maintaining true;
        for (int i = 0; i < 1; i++) {
        }
        //@ maintaining true;
        for (int i = 0; i < 1; i++) {
        }
    }
}
