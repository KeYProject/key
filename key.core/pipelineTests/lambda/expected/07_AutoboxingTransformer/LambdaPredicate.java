import java.util.Objects;

class LambdaPredicate {

    private final int test;

    public LambdaPredicate() {
        this.test = 1;
    }

    void m(int i) {
        int outer = 10;
        Predicate<Integer> tester = (a) -> a.value > 10;
        tester.test(outer);
    }

    @FunctionalInterface
    public interface Predicate<T> {

        boolean test(T var1);

        default Predicate<T> and(Predicate<? super T> var1) {
            Objects.requireNonNull(var1);
            return (var2) -> {
                return java.lang.Boolean.valueOf(this.test(var2) && var1.test(var2));
            };
        }

        default Predicate<T> negate() {
            return (var1) -> {
                return java.lang.Boolean.valueOf(!this.test(var1));
            };
        }

        default Predicate<T> or(Predicate<? super T> var1) {
            Objects.requireNonNull(var1);
            return (var2) -> {
                return java.lang.Boolean.valueOf(this.test(var2) || var1.test(var2));
            };
        }

        static <T> Predicate<T> isEqual(Object var0) {
            if (var0 == null) {
                return (var1) -> {
                    return java.lang.Boolean.valueOf(var1 == null);
                };
            }
            return (var1) -> {
                return java.lang.Boolean.valueOf(var0.equals(var1));
            };
        }
    }
}
