public class S {
    static int x = 3;
    //@ static ghost int s = x;
    static int y = (x = 4);
}
