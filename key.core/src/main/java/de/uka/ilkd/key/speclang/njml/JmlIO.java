/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.njml;

import java.util.List;
import java.util.Map;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.Label;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.abstraction.Type;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.UserInputValidator;
import de.uka.ilkd.key.logic.label.OriginTermLabel;
import de.uka.ilkd.key.logic.op.IObserverFunction;
import de.uka.ilkd.key.logic.op.LocationVariable;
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
import org.key_project.util.parsing.Location;

import com.github.javaparser.ast.Node;
import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Stateful service for translating JMLtk AST nodes into KeY entities. Internally a type-safe
 * wrapper around {@link JmlAstTranslator}.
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

    public JmlIO(Services services) {
        this.services = services;
    }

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
        this.atPres = atPres;
        this.atBefores = atBefores;
    }

    @SuppressWarnings("unchecked")
    public Pair<IObserverFunction, JTerm> translateRepresents(JmlAst clause) {
        return (Pair<IObserverFunction, JTerm>) interpret(clause);
    }

    @SuppressWarnings("unchecked")
    public Pair<IObserverFunction, JTerm> translateRepresents(JTerm clause) {
        throw new IllegalArgumentException("translateRepresents expects a JMLtk AST node");
    }

    public Services getServices() {
        return services;
    }

    public static boolean isKnownFunction(String functionName) {
        return JmlTermFactory.jml2jdl.containsKey(functionName);
    }

    @SuppressWarnings("unchecked")
    public Pair<Label, JTerm> translateLabeledClause(JmlAst ast,
            OriginTermLabel.SpecType type) {
        Pair<Label, JTerm> t = (Pair<Label, JTerm>) interpret(ast);
        return new Pair<>(t.first, services.getTermBuilder().addLabel(t.second,
            new OriginTermLabel.Origin(type)));
    }

    public MergeParamsSpec translateMergeParams(JmlAst ast) {
        return (MergeParamsSpec) interpret(ast);
    }

    public JTerm parseExpression(PositionedString p) {
        Node node = JmlFacade.parseExpr(p);
        SLExpression expr = (SLExpression) interpret(new JmlAst(node));
        return expr.getTerm();
    }

    private Object interpret(JmlAst ast) {
        JmlAstTranslator visitor = new JmlAstTranslator(services, specInClass, selfVar,
            specMathMode, paramVars, resultVar, excVar, atPres, atBefores);
        Object obj = visitor.interpret(ast);
        warnings = warnings.prepend(ImmutableList.fromList(visitor.getWarnings()));
        List<String> issues = UserInputValidator.validate(termOf(obj), "a JML expression");
        if (!issues.isEmpty()) {
            Location loc = ast.getLocation();
            String sourceName = loc.getFileUri() == null ? null : loc.getFileUri().toString();
            throw new BuildingExceptions(issues.stream()
                    .map(msg -> new BuildingIssue(msg, null, false, loc.getPosition(), sourceName))
                    .toList());
        }
        return obj;
    }

    private static @Nullable JTerm termOf(Object obj) {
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

    public JTerm translateTerm(JmlAst expr) {
        Object interpret = interpret(expr);
        if (interpret instanceof SLExpression) {
            return ((SLExpression) interpret).getTerm();
        } else {
            return (JTerm) interpret;
        }
    }

    public @Nullable KeYJavaType translateType(JmlAst expr) {
        Object interpreted = interpret(expr);
        return switch (interpreted) {
            case SLExpression slExpression -> slExpression.getType();
            case Sort sort -> services.getJavaInfo().getKeYJavaType(sort);
            case KeYJavaType kjt -> kjt;
            case Type type -> services.getJavaInfo().getKeYJavaType(type);
            default -> throw new IllegalArgumentException("Cannot translate to KeYJavaType: " +
                interpreted + " of class " + interpreted.getClass());
        };
    }

    public @Nullable KeYJavaType translateType(Node node) {
        return translateType(new JmlAst(node));
    }

    public JTerm translateTerm(JmlAst expr, OriginTermLabel.SpecType type) {
        JTerm term = translateTerm(expr);
        if (expr.second != null) {
            return services.getTermBuilder().addLabel(term, expr.second);
        } else {
            return services.getTermBuilder().addLabel(term, new OriginTermLabel.Origin(type));
        }
    }

    public JTerm translateTerm(Node node, OriginTermLabel.SpecType type) {
        return translateTerm(new JmlAst(node), type);
    }

    public JTerm translateTermAsFormula(final JmlAst condition) {
        JTerm term = services.getTermBuilder().convertToFormula(translateTerm(condition));
        if (condition.second != null) {
            return services.getTermBuilder().addLabel(term, condition.second);
        }
        return term;
    }

    public JTerm parseExpression(String input) {
        return parseExpression(new PositionedString(input));
    }

    public @NonNull InfFlowSpec translateInfFlow(@NonNull JmlAst expr) {
        return (InfFlowSpec) this.interpret(expr);
    }

    @SuppressWarnings("unchecked")
    public TranslatedDependencyContract translateDependencyContract(JmlAst ast) {
        return (TranslatedDependencyContract) interpret(ast);
    }

    // region builder methods

    public JmlIO selfVar(@Nullable LocationVariable selfVar) {
        this.selfVar = selfVar;
        return this;
    }

    public JmlIO specMathMode(@NonNull SpecMathMode specMathMode) {
        this.specMathMode = specMathMode;
        return this;
    }

    public JmlIO parameters(ImmutableList<LocationVariable> params) {
        this.paramVars = params;
        return this;
    }

    public JmlIO exceptionVariable(@Nullable LocationVariable excVar) {
        this.excVar = excVar;
        return this;
    }

    public JmlIO atPres(@Nullable Map<LocationVariable, JTerm> atPres) {
        this.atPres = atPres;
        return this;
    }

    public JmlIO resultVariable(@Nullable LocationVariable resultVar) {
        this.resultVar = resultVar;
        return this;
    }

    public JmlIO classType(@Nullable KeYJavaType classType) {
        this.specInClass = classType;
        return this;
    }

    public JmlIO atBefore(@Nullable Map<LocationVariable, JTerm> atBefores) {
        this.atBefores = atBefores;
        return this;
    }

    public JmlIO context(Context context) {
        this.classType(context.classType());
        this.specMathMode(context.specMathMode());
        this.selfVar(context.selfVar());
        return this;
    }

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

    public ImmutableList<PositionedString> getWarnings() {
        return warnings;
    }

    public void clearWarnings() {
        warnings = ImmutableList.nil();
    }
}
