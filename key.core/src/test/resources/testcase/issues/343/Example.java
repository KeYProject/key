
public class Example {

	/*@
	  @ public normal_behavior
	  @ requires i == 0;
	  @ ensures \result == 0;
	  @
	  @ also
	  @
	  @ public normal_behavior
	  @ requires i != 0;
	  @ ensures \result == 42;
	  @*/
	int terminateOnZero(int i)
	{
		if(i == 0)
			return 0;
			
		return terminateOnZero(i);
	}
	
	/*@
	  @ public normal_behavior
	  @ requires i == 0;
	  @ ensures \result == 21;
	  @
	  @ also
	  @
	  @ public normal_behavior
	  @ requires i != 0;
	  @ ensures \result == 42;
	  @*/
	int terminateOnZero2(int i)
	{
		if(i == 0)
			return 0;
			
		return terminateOnZero2(i);
	}
	
	/*@
	  @ public normal_behavior
	  @ requires false;
	  @ ensures true;
	  @
	  @ also
	  @
	  @ public normal_behavior
	  @ ensures true;
	  @*/
	void neverTerminate()
	{
		neverTerminate();
	}
	
	/*@
	  @ public normal_behavior
	  @ requires false;
	  @ ensures true;
	  @
	  @ also
	  @
	  @ public normal_behavior
	  @ ensures \result == 42;
	  @
	  @*/
	int foo(int i)
	{
		return bar(i);
	}
	
	/*@
	  @ public normal_behavior
	  @ ensures \result == 42;
	  @*/
	int bar(int i)
	{
		return foo(i);
	}
	
}
