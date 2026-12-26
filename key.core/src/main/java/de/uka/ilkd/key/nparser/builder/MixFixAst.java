/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.nparser.builder;

import java.util.List;

import org.key_project.logic.op.Function;

import org.antlr.v4.runtime.Token;

/**
 * Syntax tree produced by the mixfix parser. Token ranges refer to indices in the token list
 * passed to {@link MixFixResolver#parseExpression(List)} and are used for origins and error
 * reporting during translation.
 */
public final class MixFixAst {
    public static final int ACCESS_QUALIFIER = 1;
    public static final int ACCESS_SORT_ARGS = 2;
    public static final int ACCESS_CALL = 4;

    public static final int ATTR_STAR = 1;
    public static final int ATTR_COMPLEX = 2;
    public static final int ATTR_CALL = 4;
    public static final int ATTR_HEAP = 8;
    public static final int ATTR_HAS_BASE = 16;

    public static final int CALL_BOUND_VARS = 1;
    public static final int BRACKET_HAS_RANGE = 1;

    public enum Kind {
        LITERAL, CUSTOM_CALL, UNARY, BINARY, BOUND_VARS, SORT, MODALITY, QUANTIFIER,
        IF_THEN_ELSE, IF_EX_THEN_ELSE, SUBSTITUTION, UPDATE, CAST, ABBREVIATION, LABELED, LABELS,
        LOCSET, LOCATION, INDEX_ACCESS, HEAP_UPDATE, HEAP_TERM, STAR_ACCESS, HEAP_REPLACE, ACCESS,
        ATTRIBUTE, CALL_TAIL, TOKEN_RANGE, SORT_ARGS
    }

    private final Kind kind;
    private final Token token;
    private final int operatorType;
    private final Function function;
    private final List<MixFixAst> children;
    private final int start;
    private final int end;

    private MixFixAst(Kind kind, Token token, int operatorType, Function function,
            List<MixFixAst> children, int start, int end) {
        this.kind = kind;
        this.token = token;
        this.operatorType = operatorType;
        this.function = function;
        this.children = children;
        this.start = start;
        this.end = end;
    }

    public static MixFixAst literal(Token token, int start, int end) {
        return new MixFixAst(Kind.LITERAL, token, token.getType(), null, List.of(), start, end);
    }

    public static MixFixAst customCall(Function function, List<MixFixAst> arguments) {
        int start = arguments.isEmpty() ? 0 : arguments.get(0).start;
        int end = arguments.isEmpty() ? 0 : arguments.get(arguments.size() - 1).end;
        return new MixFixAst(Kind.CUSTOM_CALL, null, -1, function, List.copyOf(arguments), start,
            end);
    }

    public static MixFixAst unary(Token operator, MixFixAst operand, int start, int end) {
        return new MixFixAst(Kind.UNARY, operator, operator.getType(), null, List.of(operand),
            start, end);
    }

    public static MixFixAst binary(int operatorType, MixFixAst left, MixFixAst right) {
        return new MixFixAst(Kind.BINARY, null, operatorType, null, List.of(left, right),
            left.start, right.end);
    }

    public static MixFixAst boundVariables(Token first, int start, int end) {
        return new MixFixAst(Kind.BOUND_VARS, first, -1, null, List.of(), start, end);
    }

    public static MixFixAst sort(Token first, int start, int end) {
        return new MixFixAst(Kind.SORT, first, -1, null, List.of(), start, end);
    }

    public static MixFixAst modality(Token modality, MixFixAst operand, int start, int end) {
        return new MixFixAst(Kind.MODALITY, modality, modality.getType(), null,
            List.of(operand), start, end);
    }

    public static MixFixAst quantifier(Token quantifier, MixFixAst bound, MixFixAst body,
            int start, int end) {
        return new MixFixAst(Kind.QUANTIFIER, quantifier, quantifier.getType(), null,
            List.of(bound, body), start, end);
    }

    public static MixFixAst ifThenElse(MixFixAst condition, MixFixAst thenBranch,
            MixFixAst elseBranch, int start, int end) {
        return new MixFixAst(Kind.IF_THEN_ELSE, null, -1, null,
            List.of(condition, thenBranch, elseBranch), start, end);
    }

    public static MixFixAst substitution(MixFixAst bound, MixFixAst replacement, MixFixAst body,
            int start, int end) {
        return new MixFixAst(Kind.SUBSTITUTION, null, -1, null,
            List.of(bound, replacement, body), start, end);
    }

    public static MixFixAst update(MixFixAst update, MixFixAst operand, int start, int end) {
        return new MixFixAst(Kind.UPDATE, null, -1, null, List.of(update, operand), start, end);
    }

    public static MixFixAst cast(MixFixAst sort, MixFixAst operand, int start, int end) {
        return new MixFixAst(Kind.CAST, null, -1, null, List.of(sort, operand), start, end);
    }

    public static MixFixAst abbreviation(Token name, int start, int end) {
        return new MixFixAst(Kind.ABBREVIATION, name, name.getType(), null, List.of(), start, end);
    }

    public static MixFixAst of(Kind kind, Token token, int operatorType, List<MixFixAst> children,
            int start, int end) {
        return new MixFixAst(kind, token, operatorType, null, List.copyOf(children), start, end);
    }

    public static MixFixAst tokenRange(Kind kind, Token first, int start, int end) {
        return new MixFixAst(kind, first, -1, null, List.of(), start, end);
    }

    public static MixFixAst labeled(MixFixAst term, MixFixAst labels, int start, int end) {
        return new MixFixAst(Kind.LABELED, null, -1, null, List.of(term, labels), start, end);
    }

    public static MixFixAst ifExThenElse(MixFixAst bound, MixFixAst condition, MixFixAst thenBranch,
            MixFixAst elseBranch, int start, int end) {
        return new MixFixAst(Kind.IF_EX_THEN_ELSE, null, -1, null,
            List.of(bound, condition, thenBranch, elseBranch), start, end);
    }

    public static MixFixAst location(MixFixAst object, MixFixAst field) {
        return new MixFixAst(Kind.LOCATION, null, -1, null, List.of(object, field), object.start,
            field.end);
    }

    public Kind getKind() {
        return kind;
    }

    public Token getToken() {
        return token;
    }

    public int getOperatorType() {
        return operatorType;
    }

    public Function getFunction() {
        return function;
    }

    public List<MixFixAst> getChildren() {
        return children;
    }

    public MixFixAst child(int index) {
        return children.get(index);
    }

    public int getStart() {
        return start;
    }

    public int getEnd() {
        return end;
    }

    @Override
    public String toString() {
        if (children.isEmpty()) {
            String text = token == null ? "?" : token.getText();
            return kind + "[" + text + "]";
        }
        return kind + ":" + children;
    }
}
