public class LocalReceiver {

    public int[] a;

    //@ requires p_a != null;
    //@ ensures \result == p_a[0];
    public static int readThroughLocal(int[] p_a) {
        LocalReceiver ra = new LocalReceiver();
        ra.a = p_a;
        return ra.a[0];
    }
}
