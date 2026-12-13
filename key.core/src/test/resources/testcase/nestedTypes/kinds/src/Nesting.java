/**
 * Nested types inside records, enums and interfaces, and static nested classes three levels
 * deep. The pipeline transforms every member type.
 */
public final class Nesting {
    public record Point(int x) {
        public record Tag(int id) {
        }

        public static final class Origin {
            int at = 3;

            /*@ public normal_behavior
              @ ensures this.at == 3;
              @ assignable \nothing;
              @*/
            public Origin() {
            }
        }

        public enum Axis {
            HORIZONTAL, VERTICAL
        }

        /**
         * An inner class of a record. Its enclosing instance is the record.
         */
        public final class View {
            /*@ public normal_behavior
              @ ensures \result == Point.this.x;
              @*/
            public int coordinate() {
                return x;
            }

            /*@ public normal_behavior
              @ ensures \result == Point.this.x + 1;
              @*/
            public int coordinateWrong() {
                return x;
            }
        }
    }

    public enum Level {
        LOW, HIGH;

        public static final class Meter {
            int reading = 4;

            /*@ public normal_behavior
              @ ensures this.reading == 4;
              @ assignable \nothing;
              @*/
            public Meter() {
            }
        }

        public record Mark(int value) {
        }

        int weight;

        /**
         * An inner class of an enum. Its enclosing instance is the enum constant.
         */
        public final class Reader {
            /*@ public normal_behavior
              @ ensures \result == Level.this.weight;
              @*/
            public int weight() {
                return weight;
            }

            /*@ public normal_behavior
              @ ensures \result == Level.this.weight + 1;
              @*/
            public int weightWrong() {
                return weight;
            }
        }
    }

    public interface Shape {
        record Size(int width) {
        }

        enum Kind {
            ROUND, SQUARE
        }

        interface Border {
            final class Line {
                int thickness = 5;

                /*@ public normal_behavior
                  @ ensures this.thickness == 5;
                  @ assignable \nothing;
                  @*/
                public Line() {
                }
            }
        }
    }

    /**
     * An inner class with a static nested class.
     */
    public final class Holder {
        public static final class Part {
            int size = 8;

            /*@ public normal_behavior
              @ ensures this.size == 8;
              @ assignable \nothing;
              @*/
            public Part() {
            }
        }
    }

    public static final class First {
        public static final class Second {
            public static final class Third {
                int depth = 6;

                /*@ public normal_behavior
                  @ ensures this.depth == 6;
                  @ assignable \nothing;
                  @*/
                public Third() {
                }
            }
        }
    }

    /*@ public normal_behavior
      @ ensures \result == 1 + 2 + 3 + 4 + 5 + 6 + 7;
      @*/
    public static int sum() {
        Point.Tag tag = new Point.Tag(1);
        Level.Mark mark = new Level.Mark(2);
        Point.Origin origin = new Point.Origin();
        Level.Meter meter = new Level.Meter();
        Shape.Border.Line line = new Shape.Border.Line();
        First.Second.Third third = new First.Second.Third();
        Shape.Size size = new Shape.Size(7);
        return tag.id() + mark.value() + origin.at + meter.reading + line.thickness
                + third.depth + size.width();
    }

    /*@ public normal_behavior
      @ ensures \result == 0;
      @*/
    public static int sumWrong() {
        Point.Tag tag = new Point.Tag(1);
        Level.Mark mark = new Level.Mark(2);
        Point.Origin origin = new Point.Origin();
        Level.Meter meter = new Level.Meter();
        Shape.Border.Line line = new Shape.Border.Line();
        First.Second.Third third = new First.Second.Third();
        Shape.Size size = new Shape.Size(7);
        return tag.id() + mark.value() + origin.at + meter.reading + line.thickness
                + third.depth + size.width();
    }

    /*@ public normal_behavior
      @ ensures \result == (axis == Point.Axis.HORIZONTAL ? 1 : 2);
      @*/
    public static int axisNumber(Point.Axis axis, Shape.Kind kind) {
        return axis == Point.Axis.HORIZONTAL ? 1 : 2;
    }
}
