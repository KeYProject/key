/**
 * The order of the steps of a qualified instance creation when static initialisation is enabled.
 * Each step appends a digit to trace: 1 the qualifier is evaluated, 2 the class of the new object
 * is initialized, 3 the argument is evaluated, 4 the constructor body runs, 9 a
 * NullPointerException is caught. The order follows JLS 15.9.4 and 12.4.1. The qualifier is
 * evaluated and checked for null first. The class is initialized next. The argument is evaluated
 * after that. A null qualifier leaves the class uninitialized. The code that javac generates
 * initializes the class before it evaluates the qualifier.
 */
public class CreationOrder {
    static int trace;

    /**
     * An inner class. Its superclass has a static initializer.
     */
    public class Item extends CreationOrderBase {
        public Item(int a) {
            trace = trace * 10 + 4;
        }
    }

    static CreationOrder qualifier(CreationOrder o) {
        trace = trace * 10 + 1;
        return o;
    }

    static int argument() {
        trace = trace * 10 + 3;
        return 7;
    }

    public static void create(CreationOrder o) {
        try {
            Item i = qualifier(o).new Item(argument());
        } catch (NullPointerException e) {
            trace = trace * 10 + 9;
        }
    }

    public static void createOnVariable(CreationOrder o) {
        try {
            Item i = o.new Item(argument());
        } catch (NullPointerException e) {
            trace = trace * 10 + 9;
        }
    }
}

/**
 * The superclass of CreationOrder.Item. Its static initializer runs when Item is initialized.
 */
class CreationOrderBase {
    static {
        CreationOrder.trace = CreationOrder.trace * 10 + 2;
    }
}
