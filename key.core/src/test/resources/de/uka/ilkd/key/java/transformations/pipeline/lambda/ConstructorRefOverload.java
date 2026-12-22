public class ConstructorRefOverload {
    public static class Box {
        public int tag;

        //@ ensures this.tag == 2;
        public Box(long x) {
            tag = 2;
        }

        //@ ensures this.tag == 1;
        public Box(int x) {
            tag = 1;
        }
    }

    public interface Factory {
        Box make(int x);
    }

    public Factory factory() {
        return Box::new;
    }
}
