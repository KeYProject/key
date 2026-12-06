public record Positive(int value) {
    public Positive {
        if (value < 0)
            throw new IllegalArgumentException("negative");
    }
}
