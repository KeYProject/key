/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.njml;

import java.util.HashMap;
import java.util.List;

import de.uka.ilkd.key.java.JavaService;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.reference.TypeRef;
import de.uka.ilkd.key.ldt.JavaDLTheory;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.op.LocationVariable;
import de.uka.ilkd.key.rule.TacletForTests;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLSpecCase;
import de.uka.ilkd.key.speclang.jml.translation.JmlAstAdapter;
import de.uka.ilkd.key.speclang.translation.SLExpression;

import org.key_project.util.collection.ImmutableList;

import com.github.javaparser.JavaParser;
import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.body.ClassOrInterfaceDeclaration;
import com.github.javaparser.ast.body.MethodDeclaration;
import com.github.javaparser.ast.jml.clauses.JmlClause;
import com.github.javaparser.ast.jml.clauses.JmlContract;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;

/**
 * Locks the translation of the locset names {@code \\nothing}, {@code \\strictly_nothing} and
 * {@code \\everything} through the JMLtk front-end.
 */
public class LocsetClauseTranslationTest {
    private Services services;
    private JmlAstTranslator translator;

    @BeforeEach
    public void setup() {
        if (services != null) {
            return;
        }
        services = TacletForTests.services();
        JavaService r2k = services.getJavaService();
        r2k.parseSpecialClasses();
        var kjt = new KeYJavaType(JavaDLTheory.ANY);
        var tRef = new TypeRef(kjt);
        LocationVariable self = new LocationVariable(new ProgramElementName("self"), tRef);
        LocationVariable result = new LocationVariable(new ProgramElementName("result"), tRef);
        LocationVariable exc = new LocationVariable(new ProgramElementName("exc"), tRef);
        translator = new JmlAstTranslator(services, kjt, self, SpecMathMode.defaultMode(),
            ImmutableList.nil(), result, exc, new HashMap<>(), new HashMap<>());
    }

    private JTerm clauseTerm(String jmlComment) {
        var clause = reParsedClause(jmlComment);
        var sl = (SLExpression) translator.interpret(new JmlAst(clause));
        return sl.getTerm();
    }

    @Test
    public void strictlyNothingAssignClauseKeepsItsMeaning() {
        assertEquals(services.getTermBuilder().strictlyNothing(),
            clauseTerm("//@ assignable \\strictly_nothing;"));
    }

    @Test
    public void nothingAssignClauseKeepsItsMeaning() {
        assertEquals(services.getTermBuilder().empty(),
            clauseTerm("//@ assignable \\nothing;"));
    }

    @Test
    public void everythingAssignClauseKeepsItsMeaning() {
        assertEquals(services.getTermBuilder().createdLocs(),
            clauseTerm("//@ assignable \\everything;"));
    }

    @Test
    public void modifiesNothingClauseKeepsItsMeaning() {
        assertEquals(services.getTermBuilder().empty(),
            clauseTerm("//@ modifies \\nothing;"));
    }

    private JmlClause reParsedClause(String jmlComment) {
        String src = "class C {\n" + jmlComment + "\npublic void m() {\n}\n}\n";
        ParserConfiguration config = new ParserConfiguration();
        config.setLanguageLevel(ParserConfiguration.LanguageLevel.RAW);
        config.setProcessJml(true);
        config.setKeepJmlDocs(true);
        config.setJmlKeys(List.of(List.of("key")));
        var result = new JavaParser(config).parse(src);
        if (!result.isSuccessful()) {
            throw new AssertionError("JMLtk parse failed: " + result.getProblems());
        }
        CompilationUnit cu = result.getResult().get();
        ClassOrInterfaceDeclaration cls = cu.getTypes().get(0).asClassOrInterfaceDeclaration();
        MethodDeclaration m = cls.getMethods().get(0);
        JmlContract contract = m.getContracts().get(0);
        TextualJMLSpecCase specCase = JmlAstAdapter.toSpecCases(contract).get(0);
        JmlAst clause = null;
        for (var c : specCase.getClauses()) {
            clause = c;
        }
        return (JmlClause) clause.node();
    }
}
