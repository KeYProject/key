package pk;

public record R(/*@ spec_public @*/ int x) {
    public int one() { return 1; }
}
