package pk;

public record R(String s) {
    public R {
    }

    public boolean equals(Object o) {
        return o == this;
    }
}
