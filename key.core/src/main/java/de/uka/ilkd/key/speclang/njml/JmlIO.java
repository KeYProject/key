/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.njml;

import java.util.List;
import java.util.Map;
import java.util.Objects;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.Label;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.abstraction.Type;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.UserInputValidator;
import de.uka.ilkd.key.logic.label.OriginTermLabel;
import de.uka.ilkd.key.logic.op.IObserverFunction;
import de.uka.ilkd.key.logic.op.LocationVariable;
import de.uka.ilkd.key.nparser.KeyAst;
import de.uka.ilkd.key.nparser.ParsingFacade;
import de.uka.ilkd.key.speclang.PositionedString;
import de.uka.ilkd.key.speclang.jml.translation.Context;
import de.uka.ilkd.key.speclang.translation.SLExpression;
import de.uka.ilkd.key.util.InfFlowSpec;
import de.uka.ilkd.key.util.mergerule.MergeParamsSpec;
import de.uka.ilkd.key.util.parsing.BuildingExceptions;
import de.uka.ilkd.key.util.parsing.BuildingIssue;

import org.key_project.logic.sort.Sort;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.Pair;

import org.antlr.v4.runtime.ParserRuleContext;
import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Stateful service for translating JML into KeY entities.
 * <p>
 * This facade stores the parsing context of JML constructs, e.g., the return or self variable, the
 * parameters. You can set these values via the builder methods. The {@code translate*} methods
 * translate a given {@link ParserRuleContext} into a KeY-entity.
 * <p>
 * It also maintains the list of translation warnings, see {@link #getWarnings()}.
 * <p>
 * Internally, this is a type-safe wrapper around the visitor {@link Translator}.
 *
 * @author Alexander Weigl
 * @version 1 (7/1/20)
 * @see Translator
 */
@NullMarked
public class JmlIO {

    private ImmutableList<PositionedString> warnings = ImmutableList.nil();

    private final Services services;

    private @Nullable KeYJavaType specInClass;
    private @Nullable LocationVariable selfVar;
    private @Nullable SpecMathMode specMathMode;
    private @Nullable ImmutableList<LocationVariable> paramVars;
    private @Nullable LocationVariable resultVar;
    private @Nullable LocationVariable excVar;
    private @Nullable Map<LocationVariable, JTerm> atPres;
    private @Nullable Map<LocationVariable, JTerm> atBefores;

    /**
     * Generate an empty jml i/o instance.
     *
     * @param services a service object used for constructing the terms
     */
    public JmlIO(Services services) {
        this.services = services;
    }

    /**
     * Full constructor of this class. Prefer the use via builder methods.
     *
     * @param services a service object used for constructing the terms
     * @param specInClass the class in which the expression and contracts should be evaluated
     * @param selfVar the self variable considered for {@code this}-references
     * @param paramVars a list of parameter variables
     * @param resultVar the {@code \return}-variable
     * @param excVar the variable to store exception
     * @param atPres i do not know
     * @param atBefores i do not know
     */
    public JmlIO(Services services, @Nullable KeYJavaType specInClass,
            @Nullable LocationVariable selfVar, @Nullable ImmutableList<LocationVariable> paramVars,
            @Nullable LocationVariable resultVar, @Nullable LocationVariable excVar,
            @Nullable Map<LocationVariable, JTerm> atPres,
            @Nullable Map<LocationVariable, JTerm> atBefores) {
        this.services = services;
        this.specInClass = specInClass;
        this.selfVar = selfVar;
        this.paramVars = paramVars;
        this.resultVar = resultVar;
        this.excVar = excVar;
        this.atBefores = atBefores;
        this.atPres = atPres;
    }

    // region translations

    /**
     * Interpret the given parse tree as a represents clause
     *
     * @throws ClassCastException if unsuitable parser rule context is given
     */
    @SuppressWarnings("unchecked")
    public Pair<IObserverFunction, JTerm> translateRepresents(ParserRuleContext clause) {
        Object interpret = interpret(clause);
        return (Pair<IObserverFunction, JTerm>) interpret;
    }

    /**
     * Interpret a given represents clause.
     * <p>
     * Note weigl: This method does not add the given term label to the returned objects. I am not
     * if this is currently wanted/needed.
     *
     * @throws ClassCastException if unsuitable parser rule context is given@param clause
     */
    public @NonNull Pair<IObserverFunction, JTerm> translateRepresents(
            @NonNull LabeledParserRuleContext clause) {
        Pair<IObserverFunction, JTerm> p =
            translateRepresents(Objects.requireNonNull(clause.first));
        return new Pair<>(p.first, p.second);
    }

    /**
     * Checks whether the given {@code functionName} is a known JML function for KeY.
     *
     * @param functionName a string
     * @return true if the function is known
     * @see JmlTermFactory#jml2jdl
     */
    public static boolean isKnownFunction(String functionName) {
        return JmlTermFactory.jml2jdl.containsKey(functionName);
    }

    private JTerm attachTermLabel(JTerm term, OriginTermLabel.SpecType type) {
        return services.getTermBuilder().addLabel(term, new OriginTermLabel.Origin(type));
    }


    /**
     * Interpret a labeled term (breaks clauses, continue clauses).
     */
    @SuppressWarnings("unchecked")
    public Pair<Label, JTerm> translateLabeledClause(LabeledParserRuleContext parserRuleContext,
            OriginTermLabel.SpecType type) {
        Pair<Label, JTerm> t =
            (Pair<Label, JTerm>) interpret(Objects.requireNonNull(parserRuleContext.first));
        return new Pair<>(t.first, attachTermLabel(t.second, type));
    }


    /**
     * Interpret a merge params.
     */
    public MergeParamsSpec translateMergeParams(JmlParser.MergeparamsspecContext ctx) {
        return (MergeParamsSpec) interpret(ctx);
    }



    /**
     * Parse and interpret the given string as an JML expression in the current context.
     */
    public JTerm parseExpression(PositionedString p) {
        ParserRuleContext ctx = JmlFacade.parseExpr(p);
        SLExpression expr = (SLExpression) interpret(ctx);
        // The parse result must actually be a term; a pure type without a term is a translation
        // error that would otherwise surface as a null dereference at the caller.
        return Objects.requireNonNull(expr.getTerm());
    }

    /**
     * Interpret the given parse tree as an JML expression in the current context.
     */
    // EISOP: this legacy code path carries null in slots declared non-null
    @SuppressWarnings("return.type.incompatible")
    private Object interpret(ParserRuleContext ctx) {
        // the source name of the lexer is the URI of the file of the JML text
        String sourceName = ctx.getStart() == null ? null
                : ctx.getStart().getInputStream().getSourceName();
        // The Translator needs a spec-in class and a spec math mode for resolving the JML
        // construct; they are part of the mandatory context (see the builder methods).
        Translator visitor = new Translator(services,
            Objects.requireNonNull(specInClass, "no spec-in class set"), sourceName, selfVar,
            Objects.requireNonNull(specMathMode, "no spec math mode set"), paramVars, resultVar,
            excVar, atPres, atBefores);
        Object obj = ctx.accept(visitor);
        ImmutableList<PositionedString> newWarnings = ImmutableList.fromList(visitor.getWarnings());
        warnings = warnings.prepend(newWarnings);
        // Validate the user-supplied JML term (e.g. reject generic sorts, see issue #3409). The set
        // of checks lives in UserInputValidator.
        List<String> issues = UserInputValidator.validate(termOf(obj), "a JML expression");
        if (!issues.isEmpty()) {
            // Bundle into a BuildingExceptions so that every rejected sort is reported separately
            // (ExceptionTools#getMessages, used by the GUI IssueDialog and the console).
            throw new BuildingExceptions(issues.stream()
                    .map(msg -> BuildingIssue.createError(msg, ctx, null))
                    .toList());
        }
        return obj;
    }

    /** Extracts the {@link JTerm} carried by a JML interpretation result, if any. */
    private static @Nullable JTerm termOf(@Nullable Object obj) {
        if (obj instanceof SLExpression e && e.isTerm()) {
            return e.getTerm();
        }
        if (obj instanceof JTerm t) {
            return t;
        }
        if (obj instanceof Pair<?, ?> p && p.second instanceof JTerm t) {
            return t;
        }
        return null;
    }

    /**
     * Interpret the given parse tree as an JML expression in the current context.
     */
    public JTerm translateTerm(KeyAst.Expression expr) {
        return translateTerm(ParsingFacade.getParseRuleContext(expr));
    }

    /**
     * Interpret the given parse tree as an JML expression in the current context.
     */
    public JTerm translateTerm(ParserRuleContext expr) {
        Object interpret = interpret(expr);
        if (interpret instanceof SLExpression) {
            // The expression was parsed as a term; a pure type would be a translation error.
            return Objects.requireNonNull(((SLExpression) interpret).getTerm());
        } else {
            return (JTerm) interpret;
        }
    }

    /**
     * Interpret the given parse tree as an KeYJavaType in the current context.
     * May return null if the KJT cannot be resolved.
     */
    public @Nullable KeYJavaType translateType(JmlParser.TypespecContext ctx) {
        Object interpreted = interpret(ctx);
        return switch (interpreted) {
            case SLExpression slExpression -> slExpression.getType();
            case Sort sort -> services.getJavaInfo().getKeYJavaType(sort);
            case KeYJavaType kjt -> kjt;
            case Type type -> services.getJavaInfo().getKeYJavaType(type);
            default -> throw new IllegalArgumentException("Cannot translate to KeYJavaType: " +
                interpreted + " of class " + interpreted.getClass());
        };
    }

    /**
     * Interpret the given parse tree as an JML expression in the current context. Label is
     * attached.
     */
    public JTerm translateTerm(LabeledParserRuleContext expr) {
        JTerm term = translateTerm(Objects.requireNonNull(expr.first));
        if (expr.second != null) {
            return services.getTermBuilder().addLabel(term, expr.second);
        } else {
            return term;
        }
    }

    /**
     * Interpret the given parse tree as an JML expression in the current context. Attach both given
     * labels {@code type} and in labeled parse tree.
     */
    public JTerm translateTerm(LabeledParserRuleContext expr, OriginTermLabel.SpecType type) {
        JTerm term = translateTerm(Objects.requireNonNull(expr.first));
        OriginTermLabel.Origin origin = new OriginTermLabel.Origin(type);
        if (expr.second != null) {
            return services.getTermBuilder().addLabel(term, expr.second);
        } else {
            return services.getTermBuilder().addLabel(term, origin);
        }
    }


    /**
     * Interpret the given parse tree as an JML expression in the current context. Given label is
     * attached.
     */
    public JTerm translateTerm(ParserRuleContext expr, OriginTermLabel.SpecType type) {
        JTerm t = translateTerm(expr);
        return attachTermLabel(t, type);
    }

    /**
     * Interpret the given parse tree as a boolean JML expression in the current context. This is
     * for cases where {@link #translateTerm(LabeledParserRuleContext)} would in some cases give a
     * Term of sort formula and in some cases of sort boolean. Label is attached.
     *
     * @param condition a parse tree of a boolean JML expression
     * @return a formula of the given parse tree
     * @see #translateTerm(LabeledParserRuleContext)
     */
    public JTerm translateTermAsFormula(final LabeledParserRuleContext condition) {
        JTerm term =
            services.getTermBuilder().convertToFormula(translateTerm(Objects.requireNonNull(
                condition.first)));
        if (condition.second != null) {
            return services.getTermBuilder().addLabel(term, condition.second);
        }
        return term;
    }

    /**
     * Parses and interpret the given input as an JML expression in the current context.
     */
    public JTerm parseExpression(String input) {
        ParserRuleContext ctx = JmlFacade.parseExpr(input);
        SLExpression expr = (SLExpression) interpret(ctx);
        // See parseExpression(PositionedString): the result must be a term, not a pure type.
        return Objects.requireNonNull(expr.getTerm());
    }

    /**
     * Translate the given context into an information flow specification.
     *
     * @param expr should be a {@link JmlParser.Separates_clauseContext} or
     *        {@link JmlParser.Determines_clauseContext}, or
     *        {@link JmlParser.Loop_separates_clauseContext} or
     *        {@link JmlParser.Loop_determines_clauseContext}.
     * @return a information flow specification from the given context.
     * @throws ClassCastException if the {@code expr} is not suitable
     */
    public @NonNull InfFlowSpec translateInfFlow(@NonNull ParserRuleContext expr) {
        return (InfFlowSpec) this.interpret(expr);
    }

    /**
     * Translate the given context into an information flow specification. Like
     * {@link #translateInfFlow(ParserRuleContext)} but this method can also handles the given
     * label.
     */
    public InfFlowSpec translateInfFlow(LabeledParserRuleContext expr) {
        return translateInfFlow(Objects.requireNonNull(expr.first));
    }

    /**
     * Translates the given context into a dependency contract, aka, accessible-clause or
     * depends-clause.
     *
     * @param ctx should a {@link JmlParser.Depends_clauseContext}
     * @return a dependency contract
     * @throws ClassCastException if the {@code ctx} is not suitable
     */
    @SuppressWarnings("unchecked")
    public TranslatedDependencyContract translateDependencyContract(ParserRuleContext ctx) {
        return (TranslatedDependencyContract) interpret(ctx);
    }

    /**
     * Translates a dependency contract.
     * <p>
     * Note (weigl): No label is currently attached.
     *
     * @param ctx a context
     * @return {@link #translateDependencyContract(ParserRuleContext)}
     * @throws ClassCastException if the {@code ctx} is not suitable
     */
    public TranslatedDependencyContract translateDependencyContract(LabeledParserRuleContext ctx) {
        return translateDependencyContract(Objects.requireNonNull(ctx.first));
    }
    // endregion

    // region builder methods

    /**
     * Sets the variable representing the {@code this} reference.
     */
    public JmlIO selfVar(@Nullable LocationVariable selfVar) {
        this.selfVar = selfVar;
        return this;
    }

    /**
     * Sets the spec math mode.
     */
    public JmlIO specMathMode(@NonNull SpecMathMode specMathMode) {
        this.specMathMode = specMathMode;
        return this;
    }

    /**
     * Sets the current list of known parameter. Can also be used to give additionally variables.
     */
    public JmlIO parameters(ImmutableList<LocationVariable> params) {
        this.paramVars = params;
        return this;
    }

    /**
     * Sets the variable that is used to store exceptions.
     */
    public JmlIO exceptionVariable(@Nullable LocationVariable excVar) {
        this.excVar = excVar;
        return this;
    }

    public JmlIO atPres(@Nullable Map<LocationVariable, JTerm> atPres) {
        this.atPres = atPres;
        return this;
    }

    /**
     * Sets the variable representing {@code \result}.
     */
    public JmlIO resultVariable(@Nullable LocationVariable resultVar) {
        this.resultVar = resultVar;
        return this;
    }

    /**
     * Sets the sort/type of the class containing the interpreted JML.
     */
    public JmlIO classType(@Nullable KeYJavaType classType) {
        this.specInClass = classType;
        return this;
    }

    public JmlIO atBefore(@Nullable Map<LocationVariable, JTerm> atBefores) {
        this.atBefores = atBefores;
        return this;
    }

    /**
     * Sets class type, spec math mode and selfVar.
     */
    public JmlIO context(Context context) {
        this.classType(context.classType());
        this.specMathMode(context.specMathMode());
        this.selfVar(context.selfVar());
        return this;
    }

    /**
     * Clears the internal fields.
     */
    public JmlIO clear() {
        resultVariable(null);
        atBefore(null);
        atPres(null);
        classType(null);
        selfVar(null);
        this.specMathMode = null;
        clearWarnings();
        exceptionVariable(null);
        parameters(ImmutableList.nil());
        return this;
    }

    // endregion

    /**
     * returns the gathered interpretation warnings, e.g., deprecated constructs.
     */
    public ImmutableList<PositionedString> getWarnings() {
        return warnings;
    }

    public void clearWarnings() {
        warnings = ImmutableList.nil();
    }

}
