package pk;

public record R(int x) {
    public R {
        if (x < 0) x = -x;
    }
}
