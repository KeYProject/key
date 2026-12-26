/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.njml;

import java.util.HashMap;
import java.util.Objects;

import de.uka.ilkd.key.java.JavaService;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.reference.TypeRef;
import de.uka.ilkd.key.ldt.JavaDLTheory;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.op.LocationVariable;
import de.uka.ilkd.key.rule.TacletForTests;

import org.key_project.util.collection.ImmutableList;

import org.antlr.v4.runtime.CommonTokenStream;
import org.junit.jupiter.api.Assertions;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvFileSource;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * @author Alexander Weigl
 * @version 1 (5/14/20)
 */
// JUnit creates the test state before the tests run; the Initialization Checker cannot
// see that lifecycle.
@SuppressWarnings("initialization.field.uninitialized")
public class ExpressionTranslatorTest {
    private static final Logger LOGGER = LoggerFactory.getLogger(ExpressionTranslatorTest.class);

    private Services services;

    @BeforeEach
    public void setup() {
        if (services != null) {
            return;
        }
        services = TacletForTests.services();
        JavaService r2k = services.getJavaService();
        r2k.parseSpecialClasses();
    }

    @ParameterizedTest
    @CsvFileSource(resources = "exprs.txt", delimiter = '^')
    public void parseAndInterpret(String expr) {
        var kjt = new KeYJavaType(JavaDLTheory.ANY);
        var tRef = new TypeRef(kjt);
        LocationVariable self = new LocationVariable(new ProgramElementName("self"), tRef);
        LocationVariable result = new LocationVariable(new ProgramElementName("result"), tRef);
        LocationVariable exc = new LocationVariable(new ProgramElementName("exc"), tRef);
        JmlLexer lexer = JmlFacade.createLexer(expr);
        lexer._mode = JmlLexer.expr;
        JmlParser parser = new JmlParser(new CommonTokenStream(lexer));
        JmlParser.ExpressionContext ctx = parser.expressionEOF().expression();
        Assertions.assertEquals(0, parser.getNumberOfSyntaxErrors());
        Translator et = new Translator(services, kjt, null, self, SpecMathMode.defaultMode(),
            ImmutableList.nil(), result, exc, new HashMap<>(), new HashMap<>());
        LOGGER.debug("{}", Objects.requireNonNull(ctx.accept(et), "the translation result"));
    }
}
