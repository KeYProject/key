package pk;

public record R(@M @F int x, int... ys) {
    public boolean equals(Object o) { return o == this; }
}
