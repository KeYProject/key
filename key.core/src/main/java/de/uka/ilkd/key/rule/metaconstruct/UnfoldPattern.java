/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.metaconstruct;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;

import de.uka.ilkd.key.java.KeYJavaASTFactory;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.Statement;
import de.uka.ilkd.key.java.ast.abstraction.PrimitiveType;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.expression.ParenthesizedExpression;
import de.uka.ilkd.key.java.ast.expression.operator.Instanceof;
import de.uka.ilkd.key.java.ast.expression.operator.InstanceofPattern;
import de.uka.ilkd.key.java.ast.expression.operator.TypeCast;
import de.uka.ilkd.key.java.ast.pattern.AnyPattern;
import de.uka.ilkd.key.java.ast.pattern.Pattern;
import de.uka.ilkd.key.java.ast.pattern.RecordPattern;
import de.uka.ilkd.key.java.ast.pattern.RecordPatternComponent;
import de.uka.ilkd.key.java.ast.pattern.TypePattern;
import de.uka.ilkd.key.java.ast.reference.ReferencePrefix;
import de.uka.ilkd.key.java.ast.reference.TypeRef;
import de.uka.ilkd.key.java.ast.reference.TypeReference;
import de.uka.ilkd.key.java.ast.statement.JmlAssert;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.op.LocationVariable;
import de.uka.ilkd.key.logic.op.ProgramVariable;
import de.uka.ilkd.key.nparser.KeyAst;
import de.uka.ilkd.key.proof.mgt.SpecificationRepository;
import de.uka.ilkd.key.rule.inst.SVInstantiations;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLAssertStatement;
import de.uka.ilkd.key.speclang.jml.translation.ProgramVariableCollection;
import de.uka.ilkd.key.speclang.njml.JmlFacade;
import de.uka.ilkd.key.speclang.njml.JmlParser;

import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.util.collection.ImmutableList;

// @formatter:off
/// The meta construct `#unfoldPattern`: lowers a pattern-matching `instanceof` into plain
/// statements.
///
/// The result variable receives the outcome of the match, and the pattern variables (declared by
/// the invoking rule) are assigned only on the paths where their pattern matched. The tested
/// expression is evaluated once. For `#v = subject instanceof String s` it generates
///
/// ```java
/// Object subj = subject;
/// #v = false;
/// if (subj instanceof String) {
///     s = (String) subj;
///     //@ assume subj = s & !s = null;
///     #v = true;
/// }
/// ```
///
/// A record pattern is destructured recursively, following JLS 14.30.2: the subject is tested
/// against the record type, then the accessors are invoked once in component order, and the
/// components of a nested record pattern are completed before the next outer component. A
/// component pattern that is not an any pattern guards the remaining components, so a failing
/// component stops the match and the later accessors are not invoked. For
/// `#v = subject instanceof Line(Point(int x, int y), String label)` with
/// `record Line(Point a, Object label)` it generates
///
/// ```java
/// Object subj = subject;
/// #v = false;
/// if (subj instanceof Line) {
///     Point c = ((Line) subj).a();
///     if (c instanceof Point) {
///         int c0 = ((Point) c).x();
///         x = c0;
///         //@ assume c0 = x;
///         int c1 = ((Point) c).y();
///         y = c1;
///         //@ assume c1 = y;
///         Object c2 = ((Line) subj).label();
///         if (c2 instanceof String) {
///             label = (String) c2;
///             //@ assume c2 = label & !label = null;
///             #v = true;
///         }
///     }
/// }
/// ```
///
/// An unconditional component pattern (an any pattern, including `var`, or a type pattern whose
/// type is the component's declared type or a supertype) is not tested: a variable is assigned the
/// value directly, so the pattern also matches a null component (JLS 14.30.1). A conditional or
/// type pattern is assigned from a cast of the tested value. The `//@ assume` statements are proof
/// hints: a conditional pattern is assumed equal to the tested value and non-null, an
/// unconditional any pattern is only assumed equal, and the assumption is omitted if the value
/// cannot be converted to a logic term.
///
/// The temporary program variables are fresh symbols without a name of their own yet; the example
/// numbers them (`c`, `c0`, `c1`, `c2`) so that the nesting stays readable. They receive their
/// final names when the declarations are added to the goal's namespace.
///
/// Records whose components declare their own accessor are rejected, because JLS 14.30.2 requires
/// accessor failures to be wrapped in a `MatchException`, which is not modelled yet.
// @formatter:on
@TransformerMeta(name = "#unfoldPattern")
public final class UnfoldPattern extends ProgramTransformer {
    private final SchemaVariable resultVariable;
    private final SchemaVariable expression;

    /**
     * @param resultVariable the boolean variable that receives the result of the pattern match
     * @param expression the expression {@code subject instanceof Pattern}
     */
    public UnfoldPattern(ProgramElement resultVariable, ProgramElement expression) {
        super("#unfoldPattern", resultVariable);
        this.resultVariable = (SchemaVariable) resultVariable;
        this.expression = (SchemaVariable) expression;
    }

    @Override
    public ImmutableList<ProgramElement> getArguments() {
        return ImmutableList.of((ProgramElement) resultVariable, (ProgramElement) expression);
    }

    @Override
    public ProgramElement[] transform(ProgramElement pe, Services services,
            SVInstantiations svInst) {
        var result = (ProgramVariable) svInst.getInstantiation(resultVariable);
        var test = unwrap((Expression) svInst.getInstantiation(expression));
        if (!(test instanceof InstanceofPattern pattern)) {
            throw new IllegalStateException(
                "#unfoldPattern expects a pattern instanceof, but got " + test);
        }

        Expression subject = pattern.getExpressionAt(0);
        TypeReference subjectType = subjectType(subject, services);
        LocationVariable subjectTemp = fresh("subj", subjectType, services);

        List<Statement> statements = new ArrayList<>();
        statements.add(KeYJavaASTFactory.declare(subjectTemp, subject, subjectType));
        statements.add(KeYJavaASTFactory.assign(result, KeYJavaASTFactory.falseLiteral()));

        Pattern bound = pattern.getPattern();
        if (bound instanceof TypePattern typePattern) {
            LocationVariable variable =
                (LocationVariable) typePattern.getVariable().getProgramVariable();
            List<Statement> then = new ArrayList<>();
            then.add(KeYJavaASTFactory.assign(variable,
                new TypeCast(subjectTemp, typePattern.getTypeReference())));
            var assumption = assumption(variable, subjectTemp, services);
            if (assumption != null) {
                then.add(assumption);
            }
            then.add(KeYJavaASTFactory.assign(result, KeYJavaASTFactory.trueLiteral()));
            statements.add(KeYJavaASTFactory.ifThen(
                new Instanceof(subjectTemp, typePattern.getTypeReference()),
                KeYJavaASTFactory.block(then)));
        } else if (bound instanceof AnyPattern anyPattern) {
            if (anyPattern.getVariable() != null) {
                var variable = (ProgramVariable) anyPattern.getVariable().getProgramVariable();
                statements.add(KeYJavaASTFactory.assign(variable, subjectTemp));
                var assumption = assumption(variable, subjectTemp, false, services);
                if (assumption != null) {
                    statements.add(assumption);
                }
            }
            statements.add(KeYJavaASTFactory.assign(result, KeYJavaASTFactory.trueLiteral()));
        } else if (bound instanceof RecordPattern recordPattern) {
            requireImplicitAccessors(recordPattern);
            statements.add(KeYJavaASTFactory.ifThen(
                new Instanceof(subjectTemp, recordPattern.getTypeReference()),
                KeYJavaASTFactory.block(components(recordPattern, subjectTemp,
                    List.of(KeYJavaASTFactory.assign(result, KeYJavaASTFactory.trueLiteral())),
                    services))));
        } else {
            throw new IllegalStateException("Unsupported pattern: " + bound);
        }
        return statements.toArray(ProgramElement[]::new);
    }

    /**
     * Compiles the component patterns of a record pattern. The statements in {@code after} run
     * only if every component pattern matches.
     */
    private List<Statement> components(RecordPattern pattern, Expression subject,
            List<Statement> after, Services services) {
        return components(pattern, 0, subject, after, services);
    }

    private List<Statement> components(RecordPattern pattern, int index, Expression subject,
            List<Statement> after, Services services) {
        if (index == pattern.getComponents().size()) {
            return after;
        }

        RecordPatternComponent component = pattern.getComponents().get(index);
        TypeReference componentType = componentType(component, services);
        LocationVariable value = fresh("c", componentType, services);

        Expression receiver = new ParenthesizedExpression(
            new TypeCast(subject, pattern.getTypeReference()));
        Expression accessor = KeYJavaASTFactory.methodCall((ReferencePrefix) receiver,
            component.getAccessorName().getProgramName());

        List<Statement> rest = components(pattern, index + 1, subject, after, services);
        List<Statement> result = new ArrayList<>();
        result.add(KeYJavaASTFactory.declare(value, accessor, componentType));

        Pattern componentPattern = component.getPattern();
        if (componentPattern instanceof AnyPattern anyPattern) {
            if (anyPattern.getVariable() != null) {
                var var = (ProgramVariable) anyPattern.getVariable().getProgramVariable();
                result.add(KeYJavaASTFactory.assign(var, value));
                var assumption = assumption(var, value, false, services);
                if (assumption != null) {
                    result.add(assumption);
                }
            }
            result.addAll(rest);
        } else if (componentPattern instanceof TypePattern typePattern) {
            LocationVariable variable =
                (LocationVariable) typePattern.getVariable().getProgramVariable();
            List<Statement> then = new ArrayList<>();
            then.add(KeYJavaASTFactory.assign(variable,
                new TypeCast(value, typePattern.getTypeReference())));
            var assumption = assumption(variable, value, services);
            if (assumption != null) {
                then.add(assumption);
            }
            then.addAll(rest);
            result.add(KeYJavaASTFactory.ifThen(
                new Instanceof(value, typePattern.getTypeReference()),
                KeYJavaASTFactory.block(then)));
        } else if (componentPattern instanceof RecordPattern nested) {
            result.add(KeYJavaASTFactory.ifThen(
                new Instanceof(value, nested.getTypeReference()),
                KeYJavaASTFactory.block(components(nested, 0, value, rest, services))));
        } else {
            throw new IllegalStateException("Unsupported component pattern: " + componentPattern);
        }
        return result;
    }

    /**
     * Builds the assume statement {@code variable == value} (optionally with {@code variable !=
     * null}). Returns {@code null} if the value cannot be converted to a logic term, for example
     * because it needs a method-frame context.
     */
    private static Statement assumption(ProgramVariable variable, Expression value,
            Services services) {
        return assumption(variable, value, true, services);
    }

    private static Statement assumption(ProgramVariable variable, Expression value,
            boolean nonNull, Services services) {
        var unwrapped = value instanceof TypeCast cast ? cast.getExpressionAt(0) : value;
        final JTerm valueTerm;
        try {
            valueTerm = services.getTypeConverter().convertToLogicElement(unwrapped, null);
        } catch (RuntimeException e) {
            return null;
        }
        var termBuilder = services.getTermBuilder();
        JTerm equality = termBuilder.equals(valueTerm, termBuilder.var(variable));
        if (nonNull && !(variable.getKeYJavaType().getJavaType() instanceof PrimitiveType)) {
            JTerm nonNullTerm = termBuilder
                    .not(termBuilder.equals(termBuilder.var(variable), termBuilder.NULL()));
            equality = termBuilder.and(equality, nonNullTerm);
        }

        var condition = (JmlParser.ExpressionContext) JmlFacade.parseExpr("true");
        var construct = new TextualJMLAssertStatement(TextualJMLAssertStatement.Kind.ASSUME,
            new KeyAst.Expression(condition));
        var assumption = new JmlAssert(TextualJMLAssertStatement.Kind.ASSUME, construct, null);
        var variables = new ProgramVariableCollection(null, ImmutableList.nil(), null, null,
            Map.of(), Map.of(), Map.of(), Map.of());
        services.getSpecificationRepository().addStatementSpec(assumption,
            new SpecificationRepository.JmlStatementSpec(variables, ImmutableList.of(equality)));
        return assumption;
    }

    private static void requireImplicitAccessors(RecordPattern pattern) {
        for (RecordPatternComponent component : pattern.getComponents()) {
            if (!component.hasImplicitAccessor()) {
                throw new IllegalStateException(
                    "Record patterns over records with an explicit accessor are not supported "
                        + "yet: JLS 14.30.2 requires wrapping accessor failures in MatchException "
                        + "(component '" + component.getAccessorName() + "')");
            }
            if (component.getPattern() instanceof RecordPattern nested) {
                requireImplicitAccessors(nested);
            }
        }
    }

    private static TypeReference subjectType(Expression subject, Services services) {
        try {
            return new TypeRef(subject.getKeYJavaType(services, null));
        } catch (RuntimeException e) {
            // a method call needs an execution context here; Object is a valid supertype
            return new TypeRef(services.getJavaInfo().getKeYJavaType("java.lang.Object"));
        }
    }

    private static TypeReference componentType(RecordPatternComponent component,
            Services services) {
        if (component.getComponentType() != null) {
            return component.getComponentType();
        }
        Pattern pattern = component.getPattern();
        if (pattern instanceof RecordPattern recordPattern) {
            return recordPattern.getTypeReference();
        }
        if (pattern instanceof AnyPattern anyPattern) {
            if (anyPattern.getVariable() != null) {
                var variable = anyPattern.getVariable().getProgramVariable();
                if (variable.getKeYJavaType() != null) {
                    return new TypeRef(variable.getKeYJavaType());
                }
            }
        }
        // a conditional type pattern may test against a subtype of the component's declared type;
        // java.lang.Object is always a valid temporary type for the accessor result
        return new TypeRef(services.getJavaInfo().getKeYJavaType("java.lang.Object"));
    }

    private static LocationVariable fresh(String base, TypeReference type, Services services) {
        return new LocationVariable(
            new ProgramElementName(services.getTermBuilder().newName(base)), type);
    }

    private static Expression unwrap(Expression expression) {
        Expression result = expression;
        while (result instanceof ParenthesizedExpression parenthesized) {
            result = parenthesized.getExpressionAt(0);
        }
        return result;
    }
}
