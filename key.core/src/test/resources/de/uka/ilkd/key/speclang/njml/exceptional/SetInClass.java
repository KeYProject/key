// exceptionClass: ProofInputException
// msgContains: A JML set statement is only allowed on statement level
// position: 15/9
// verbose: true
// broken: false

// JML set statements are only allowed on statement level inside a method body. JMLtk however
// parses this class level comment as a JmlFieldDeclaration with the keyword as a bogus type;
// JmlAstPreparation must reject it instead of turning it into a spurious field.

class SetInClass {

    //@ ghost int g;
    
    /*@ set g = 42; */
    
    int m() { return 0; }
}
