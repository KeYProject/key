public class VarargsRef {
    interface Factory {
        Box make(int x);
    }

    interface Fn {
        int apply(int x);
    }

    static class Box {
        int tag;

        /*@ ensures this.tag == xs.length; */
        Box(int... xs) {
            tag = xs.length;
        }
    }

    /*@ ensures \result == xs.length; */
    static int count(int... xs) {
        return xs.length;
    }

    void m() {
        Factory f = Box::new;
        Fn g = VarargsRef::count;
    }
}
