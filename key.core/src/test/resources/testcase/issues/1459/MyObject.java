public class MyObject {

	private static final int ARRAY_SIZE = 10;
	private final MyFieldObject[] values = new MyFieldObject[ARRAY_SIZE];
	private final MyFieldObject value = new MyFieldObject();

	public MyObject() {
		for (int i = 0; i < ARRAY_SIZE; i++) {
			values[i] = new MyFieldObject();
		}
	}

	/*@ private normal_behavior
	  @ requires values != null && values.length == ARRAY_SIZE
	  @     && (\forall int i; 0 <= i && i < ARRAY_SIZE; values[i] != null);
	  @ assignable values[*].x;
	  @*/
	public void assignInFieldInArrayElement() {
		for (int i = 0; i < ARRAY_SIZE; i++) {
			values[i].x = i;
		}
	}

	/*@
	  @ private normal_behavior
	  @ requires value != null && \invariant_for(value);
	  @ 	assignable value.*;
	  @*/
	public void assignInField() {
		value.setX(1337);
		value.setY(3141592);
	}

	/*@
	  @ private normal_behavior
	  @ requires values != null && values.length == ARRAY_SIZE
	  @     && (\forall int i; 0 <= i && i < ARRAY_SIZE; values[i] != null);
	  @ 	assignable values[*].*;
	  @*/
	public void assignToAllFieldsInArrayElements() {
		for (int i = 0; i < ARRAY_SIZE; i++) {
			values[i].x = -i;
			values[ARRAY_SIZE-1-i].y = i;
		}
	}


	private static final class MyFieldObject {

		private int x, y;

		public /*@pure@*/ int getX() {
			return x;
		}

		public /*@pure@*/ int getY() {
			return y;
		}

		/*@ private normal_behavior
		  @ 	assignable this.x;
		  @*/
		public void setX(int x) {
			this.x = x;
		}

		/*@ private normal_behavior
		  @ 	assignable this.y;
		  @*/
		public void setY(int y) {
			this.y = y;
		}
	}

}
