public class Test2 {


   private int x;

   //@ ensures \result == 4;
   public static int foo() {
     x = 4;
     return x;
   }
}
