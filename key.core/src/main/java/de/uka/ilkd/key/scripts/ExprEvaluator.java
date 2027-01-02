/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.scripts;

import java.net.URI;

import de.uka.ilkd.key.nparser.JavaKeYParser;
import de.uka.ilkd.key.nparser.JavaKeYParser.*;
import de.uka.ilkd.key.nparser.JavaKeYParserBaseVisitor;
import de.uka.ilkd.key.nparser.KeyAst;
import de.uka.ilkd.key.nparser.builder.ExpressionBuilder;

import org.key_project.prover.sequent.Sequent;

import org.antlr.v4.runtime.ParserRuleContext;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

import static org.key_project.util.java.StringUtil.trim;

/// Evaluates expression inside of proof script to their appropriate type.
///
/// - [JmlParser.ExpressionContext]: [Term]
/// - [SeqContext]: [Sequent]
/// - [Boolean_literalContext]: [Boolean]
/// - [IntegerContext]: [Integer]
/// - [DoubleLiteralContext]: [Double]
/// - [String_literalContext]: [String]
///
/// @author Alexander Weigl
/// @version 1 (18.01.25)
/// @see de.uka.ilkd.key.nparser.JavaKeYParser.ProofScriptExpressionContext
class ExprEvaluator extends JavaKeYParserBaseVisitor<Object> {
    private static final Logger LOGGER = LoggerFactory.getLogger(ExprEvaluator.class);
    private final EngineState state;

    ExprEvaluator(EngineState engineState) {
        this.state = engineState;
    }

    @Override
    public Object visitProofScriptCodeBlock(ProofScriptCodeBlockContext ctx) {
        URI uri = KeyAst.ProofScript.getUri(ctx.start);
        return KeyAst.ProofScript.asAst(uri, ctx);
    }

    @Override
    public Object visitBoolean_literal(Boolean_literalContext ctx) {
        return Boolean.parseBoolean(ctx.getText());
    }

    @Override
    public Object visitChar_literal(JavaKeYParser.Char_literalContext ctx) {
        return ctx.getText().charAt(1); // skip "'"
    }

    @Override
    public Object visitInteger(IntegerContext ctx) {
        return Integer.parseInt(ctx.getText());
    }

    @Override
    public Object visitFloatLiteral(JavaKeYParser.FloatLiteralContext ctx) {
        return Float.parseFloat(ctx.getText());
    }

    @Override
    public Object visitDoubleLiteral(DoubleLiteralContext ctx) {
        return Double.parseDouble(ctx.getText());
    }

    @Override
    public String visitString_literal(String_literalContext ctx) {
        return trim(ctx.getText(), '"');
    }

    @Override
    public Sequent visitSeq(SeqContext ctx) {
        var expressionBuilder =
            new ExpressionBuilder(state.getProof().getServices(), state.getCurrentNamespaces());
        expressionBuilder.setAbbrevMap(state.getAbbreviations());
        var t = (Sequent) ctx.accept(expressionBuilder);
        var warnings = expressionBuilder.getBuildingIssues();
        warnings.forEach(it -> LOGGER.warn("{}", it));
        warnings.clear();
        return t;

    }

    @Override
    public Object visitSimple_ident(Simple_identContext ctx) {
        return evaluateExpression(ctx);
    }

    @Override
    public Object visitTerm(JavaKeYParser.TermContext ctx) {
        return evaluateExpression(ctx);
    }

    private Object evaluateExpression(ParserRuleContext ctx) {
        var expressionBuilder =
            new ExpressionBuilder(state.getProof().getServices(), state.getCurrentNamespaces());
        expressionBuilder.setAbbrevMap(state.getAbbreviations());
        var t = ctx.accept(expressionBuilder);
        var warnings = expressionBuilder.getBuildingIssues();
        warnings.forEach(it -> LOGGER.warn("{}", it));
        warnings.clear();
        return t;
    }

    // the ANTLR visitor declares a non-null aggregate, but a subtree may evaluate to nothing
    @SuppressWarnings("override.return.invalid")
    @Override
    protected @Nullable Object aggregateResult(@Nullable Object aggregate,
            @Nullable Object nextResult) {
        return nextResult == null ? aggregate : nextResult;
    }
}
