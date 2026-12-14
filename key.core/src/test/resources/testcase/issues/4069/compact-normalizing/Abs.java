public record Abs(int value) {
    public Abs {
        if (value < 0)
            value = -value;
    }
}
