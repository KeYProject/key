public class Valid {

   private int instanceField;
   private static int staticField;

   static {
      staticField = 42;
   }

   //@ ensures \result == instanceField;
   public int readInstanceField() {
      return instanceField;
   }

   //@ ensures \result == staticField;
   public static int readStaticField() {
      return staticField;
   }

   //@ ensures \result == 42;
   public static int compute() {
      int local = staticField;
      return local;
   }
}
