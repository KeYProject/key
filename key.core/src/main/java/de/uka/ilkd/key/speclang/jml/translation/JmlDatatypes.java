/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.jml.translation;

import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

import de.uka.ilkd.key.java.transformations.pipeline.JmlMatchElimination;

import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.body.Parameter;
import com.github.javaparser.ast.expr.BinaryExpr;
import com.github.javaparser.ast.expr.BooleanLiteralExpr;
import com.github.javaparser.ast.expr.ConditionalExpr;
import com.github.javaparser.ast.expr.EnclosedExpr;
import com.github.javaparser.ast.expr.Expression;
import com.github.javaparser.ast.expr.IntegerLiteralExpr;
import com.github.javaparser.ast.expr.MethodCallExpr;
import com.github.javaparser.ast.expr.NameExpr;
import com.github.javaparser.ast.expr.UnaryExpr;
import com.github.javaparser.ast.jml.body.JmlDatatypeConstructor;
import com.github.javaparser.ast.jml.body.JmlDatatypeDeclaration;
import com.github.javaparser.ast.jml.body.JmlDatatypeFunction;
import com.github.javaparser.ast.jml.body.JmlDatatypeFunctionClause;
import com.github.javaparser.ast.jml.expr.JmlConstructorPattern;
import com.github.javaparser.ast.jml.expr.JmlPattern;
import com.github.javaparser.ast.jml.expr.JmlVariablePattern;
import com.github.javaparser.ast.jml.expr.JmlWildcardPattern;

/**
 * Translates JMLtk {@code \datatype} declarations into KeY's algebraic-datatype declarations
 * (JMLTK_GAPS §28).
 * <p>
 * KeY already implements free datatypes (sorts, constructors, selectors/destructors and the
 * derived induction/injectivity taclets), so the JML declaration is lowered onto KeY's
 * {@code \datatypes} block and evaluated by KeY's own declaration builders; no new theory is
 * introduced. The JML syntax
 * <pre>{@code \datatype Nat { zero(); succ(Nat pred); } }</pre>
 * becomes
 * <pre>{@code \datatypes { Nat = zero | succ(Nat pred); } }</pre>
 * and the constructor argument names ({@code pred}) become the selectors that the
 * {@code \match} elimination uses.
 * <p>
 * Datatype functions are lowered as well: the declaration becomes a KeY {@code \functions}
 * entry, a definitional body ({@code int f(T x) = e;}) and the equation clauses
 * ({@code f(zero()) = 0;}) become {@code \axioms} lemmas with the pattern variables quantified
 * over their inferred sorts.
 * <p>
 * Parametric datatypes are rejected: KeY's JML grammar has no syntax for instantiating a
 * parametric logic function in a specification call, and JMLtk's symbol solver does not resolve
 * datatype constructor calls, so there is no instantiation information to monomorphise with.
 */
public final class JmlDatatypes {

    /**
     * A constructor of a JML datatype. The parameter names are also the names of the selectors
     * (destructor functions) that KeY generates for the constructor.
     */
    public record Constructor(String name, List<Parameter> parameters) {
        public List<String> selectors() {
            return parameters.stream().map(Parameter::getNameAsString).toList();
        }
    }

    /** One equation clause of a datatype function. */
    public record Clause(List<JmlPattern> patterns, Expression body) {
    }

    /** A function declared inside a JML datatype. */
    public record Function(String name, String returnType, List<Parameter> parameters,
            Expression body, List<Clause> clauses) {
    }

    /** A monomorphic JML datatype declaration. */
    public record Datatype(String name, List<Constructor> constructors, List<Function> functions) {
    }

    private JmlDatatypes() {
    }

    /**
     * Collects and validates all JML datatype declarations of the given compilation units.
     *
     * @param units the parsed compilation units
     * @return the datatypes in declaration order
     * @throws IllegalArgumentException for datatypes without a KeY lowering (parametric
     *         datatypes, unsupported argument types)
     */
    public static List<Datatype> collect(Iterable<CompilationUnit> units) {
        List<JmlDatatypeDeclaration> declarations = new ArrayList<>();
        for (CompilationUnit unit : units) {
            for (JmlDatatypeDeclaration declaration : unit.findAll(JmlDatatypeDeclaration.class)) {
                declarations.add(declaration);
            }
        }
        Set<String> names = new LinkedHashSet<>();
        declarations.forEach(d -> names.add(d.getNameAsString()));
        // The Java transformation pipeline may leave more than one copy of the same JML
        // declaration node in the unit; copies share name and source range. Two different
        // declarations with the same name would clash in the global KeY namespaces.
        Map<String, JmlDatatypeDeclaration> byName = new LinkedHashMap<>();
        for (JmlDatatypeDeclaration declaration : declarations) {
            var previous = byName.putIfAbsent(declaration.getNameAsString(), declaration);
            if (previous != null && !sameSourceLocation(previous, declaration)) {
                throw new IllegalArgumentException("Duplicate JML datatype '"
                    + declaration.getNameAsString() + "' at line "
                    + declaration.getRange().map(r -> r.begin.line).orElse(0)
                    + "; datatype names are global in a KeY problem");
            }
        }
        Map<String, Datatype> result = new LinkedHashMap<>();
        byName.forEach((name, declaration) -> result.put(name, toDatatype(declaration, names)));
        return new ArrayList<>(result.values());
    }

    private static boolean sameSourceLocation(JmlDatatypeDeclaration a, JmlDatatypeDeclaration b) {
        return a.getRange().equals(b.getRange()) && a.findCompilationUnit()
                .flatMap(CompilationUnit::getStorage).map(s -> s.getFileName().toString())
                .equals(b.findCompilationUnit().flatMap(CompilationUnit::getStorage)
                        .map(s -> s.getFileName().toString()));
    }

    private static Datatype toDatatype(JmlDatatypeDeclaration declaration,
            Set<String> datatypeNames) {
        String name = declaration.getNameAsString();
        if (!declaration.getTypeParameters().isEmpty()) {
            throw new IllegalArgumentException(
                "JML parametric datatype '" + name + "' is not supported by KeY yet at line "
                    + declaration.getRange().map(r -> r.begin.line).orElse(0)
                    + ": KeY's JML grammar has no syntax for instantiating a generic datatype "
                    + "function call, so parametric uses cannot be translated");
        }
        List<Constructor> constructors = new ArrayList<>();
        for (JmlDatatypeConstructor constructor : declaration.getConstructors()) {
            for (Parameter parameter : constructor.getParameters()) {
                requireSupportedSort(parameter, declaration, name, datatypeNames);
            }
            constructors.add(
                new Constructor(constructor.getNameAsString(),
                    new ArrayList<>(constructor.getParameters())));
        }
        List<Function> functions = new ArrayList<>();
        for (JmlDatatypeFunction function : declaration.getFunctions()) {
            if (!supportedSort(function.getType().asString(), datatypeNames)) {
                throw new IllegalArgumentException("Unsupported JML datatype function result type '"
                    + function.getType() + "' in datatype '" + name + "' at line "
                    + declaration.getRange().map(r -> r.begin.line).orElse(0));
            }
            for (Parameter parameter : function.getParameters()) {
                requireSupportedSort(parameter, declaration, name, datatypeNames);
            }
            List<Clause> clauses = new ArrayList<>();
            for (JmlDatatypeFunctionClause clause : function.getClauses()) {
                clauses.add(new Clause(new ArrayList<>(clause.getPatterns()), clause.getBody()));
            }
            functions.add(new Function(function.getNameAsString(), function.getType().asString(),
                new ArrayList<>(function.getParameters()),
                function.getBody().orElse(null), clauses));
        }
        return new Datatype(name, constructors, functions);
    }

    /**
     * KeY's datatype declaration has no notion of Java types, so datatype members must be
     * primitives with a logic sort or other datatypes.
     */
    private static void requireSupportedSort(Parameter parameter,
            JmlDatatypeDeclaration declaration, String datatype, Set<String> datatypeNames) {
        if (!supportedSort(parameter.getType().asString(), datatypeNames)) {
            throw new IllegalArgumentException("Unsupported JML datatype member type '"
                + parameter.getType() + "' in datatype '" + datatype + "' at line "
                + declaration.getRange().map(r -> r.begin.line).orElse(0)
                + "; only int, boolean and other datatypes are supported");
        }
    }

    private static boolean supportedSort(String type, Set<String> datatypeNames) {
        return type.equals("int") || type.equals("boolean") || datatypeNames.contains(type);
    }

    /**
     * Returns the KeY sort name for a datatype member type: primitives keep their name, a
     * datatype reference is resolved through the whole compilation (forward references included).
     */
    private static String keySortOf(String type, Set<String> datatypeNames) {
        if (type.equals("int") || type.equals("boolean")) {
            return type;
        }
        if (datatypeNames.contains(type)) {
            return type;
        }
        throw new IllegalArgumentException("No KeY sort for JML type '" + type + "'");
    }

    /**
     * Renders the given datatypes as KeY declarations: {@code \datatypes} for the sorts and
     * constructors, {@code \functions} for the datatype functions and {@code \axioms} for their
     * defining equations.
     *
     * @param datatypes the datatypes to render
     * @return the declaration text, or the empty string if there is nothing to declare
     */
    public static String toKeyDeclarations(List<Datatype> datatypes) {
        if (datatypes.isEmpty()) {
            return "";
        }
        Set<String> datatypeNames = new LinkedHashSet<>();
        datatypes.forEach(d -> datatypeNames.add(d.name()));
        Map<String, Constructor> constructorIndex = new LinkedHashMap<>();
        datatypes.forEach(d -> d.constructors()
                .forEach(c -> constructorIndex.put(c.name(), c)));

        StringBuilder text = new StringBuilder("\\datatypes {\n");
        for (Datatype datatype : datatypes) {
            text.append(datatype.name()).append(" = ");
            for (int i = 0; i < datatype.constructors().size(); i++) {
                if (i > 0) {
                    text.append(" | ");
                }
                text.append(renderConstructor(datatype.constructors().get(i), datatypeNames));
            }
            text.append(";\n");
        }
        text.append("}\n");

        List<String> functions = new ArrayList<>();
        List<String> axioms = new ArrayList<>();
        for (Datatype datatype : datatypes) {
            for (Function function : datatype.functions()) {
                functions.add(renderFunction(function, datatypeNames));
                renderAxioms(datatype, function, datatypeNames, constructorIndex, axioms);
            }
        }
        if (!functions.isEmpty()) {
            text.append("\\functions {\n");
            functions.forEach(f -> text.append(f).append('\n'));
            text.append("}\n");
        }
        if (!axioms.isEmpty()) {
            text.append("\\axioms {\n");
            axioms.forEach(a -> text.append(a).append('\n'));
            text.append("}\n");
        }
        return text.toString();
    }

    private static String renderConstructor(Constructor constructor, Set<String> datatypeNames) {
        StringBuilder text = new StringBuilder(constructor.name());
        if (!constructor.parameters().isEmpty()) {
            text.append('(');
            for (int p = 0; p < constructor.parameters().size(); p++) {
                if (p > 0) {
                    text.append(", ");
                }
                Parameter parameter = constructor.parameters().get(p);
                text.append(keySortOf(parameter.getType().asString(), datatypeNames)).append(' ')
                        .append(parameter.getNameAsString());
            }
            text.append(')');
        }
        return text.toString();
    }

    private static String renderFunction(Function function, Set<String> datatypeNames) {
        StringBuilder text = new StringBuilder(keySortOf(function.returnType(), datatypeNames));
        text.append(' ').append(function.name()).append('(');
        for (int p = 0; p < function.parameters().size(); p++) {
            if (p > 0) {
                text.append(", ");
            }
            Parameter parameter = function.parameters().get(p);
            text.append(keySortOf(parameter.getType().asString(), datatypeNames));
        }
        return text.append(");").toString();
    }

    private static void renderAxioms(Datatype datatype, Function function,
            Set<String> datatypeNames, Map<String, Constructor> constructorIndex,
            List<String> axioms) {
        Map<String, List<String>> selectors = new LinkedHashMap<>();
        constructorIndex
                .forEach((name, constructor) -> selectors.put(name, constructor.selectors()));
        if (function.body() != null) {
            // int f(T1 p1, T2 p2) = body; ==> \forall T1 p1; T2 p2; f(p1, p2) = body;
            List<String> binders = new ArrayList<>();
            List<String> args = new ArrayList<>();
            for (Parameter parameter : function.parameters()) {
                binders.add("[ " + keySortOf(parameter.getType().asString(), datatypeNames) + " "
                    + parameter.getNameAsString() + " ]");
                args.add(parameter.getNameAsString());
            }
            axioms.add(lemma(datatype, function, 0,
                quantify(binders,
                    call(function.name(), args) + " = " + renderBody(function.body(), selectors))));
        }
        int index = 1;
        for (Clause clause : function.clauses()) {
            List<String> binders = new ArrayList<>();
            List<String> args = new ArrayList<>();
            for (int i = 0; i < clause.patterns().size(); i++) {
                String expected =
                    i < function.parameters().size()
                            ? keySortOf(function.parameters().get(i).getType().asString(),
                                datatypeNames)
                            : null;
                if (expected == null) {
                    throw new IllegalArgumentException(
                        "Too many arguments in an equation of datatype function '" + function.name()
                            + "' in datatype '" + datatype.name() + "'");
                }
                args.add(patternTerm(clause.patterns().get(i), expected, datatypeNames,
                    constructorIndex, binders, "w" + i));
            }
            axioms.add(lemma(datatype, function, index++,
                quantify(binders,
                    call(function.name(), args) + " = " + renderBody(clause.body(), selectors))));
        }
    }

    private static String lemma(Datatype datatype, Function function, int index, String formula) {
        return "  \\lemma " + datatype.name() + "_" + function.name() + "_" + index + " { "
            + formula
            + " };";
    }

    private static String quantify(List<String> binders, String formula) {
        StringBuilder text = new StringBuilder();
        for (String binder : binders) {
            text.append("\\forall ").append(binder.substring(2, binder.length() - 2)).append("; ");
        }
        return text.append(formula).toString();
    }

    private static String call(String name, List<String> args) {
        if (args.isEmpty()) {
            return name + "()";
        }
        return name + "(" + String.join(", ", args) + ")";
    }

    /**
     * Renders a JML expression of a function body or equation as a KeY term. JML's
     * {@code \match} and selector syntax are eliminated first, so the remaining expression is a
     * plain term. Only the term subset shared by JML and KeY is accepted; anything else is
     * rejected loudly rather than emitted as text that KeY would misparse.
     */
    private static String renderBody(Expression body, Map<String, List<String>> selectors) {
        EnclosedExpr holder = new EnclosedExpr(body.clone());
        JmlMatchElimination.eliminate(holder, selectors);
        return renderTerm(holder.getInner());
    }

    private static String renderTerm(Expression expression) {
        if (expression instanceof NameExpr name) {
            return name.getNameAsString();
        }
        if (expression instanceof BooleanLiteralExpr literal) {
            return Boolean.toString(literal.getValue());
        }
        if (expression instanceof IntegerLiteralExpr literal) {
            return literal.getValue();
        }
        if (expression instanceof EnclosedExpr enclosed) {
            return "(" + renderTerm(enclosed.getInner()) + ")";
        }
        if (expression instanceof MethodCallExpr call) {
            if (call.getScope().isPresent()) {
                throw unsupported(call, "qualified call '" + call + "'");
            }
            return call(call.getNameAsString(),
                call.getArguments().stream().map(JmlDatatypes::renderTerm).toList());
        }
        if (expression instanceof UnaryExpr unary) {
            return switch (unary.getOperator()) {
                case MINUS -> "-" + asOperand(unary.getExpression());
                case LOGICAL_COMPLEMENT -> "!" + asOperand(unary.getExpression());
                default -> throw unsupported(unary,
                    "unary operator '" + unary.getOperator().asString() + "'");
            };
        }
        if (expression instanceof BinaryExpr binary) {
            String left = renderTerm(binary.getLeft());
            String right = renderTerm(binary.getRight());
            return switch (binary.getOperator()) {
                case PLUS -> "(" + left + " + " + right + ")";
                case MINUS -> "(" + left + " - " + right + ")";
                case MULTIPLY -> "(" + left + " * " + right + ")";
                case EQUALS -> "(" + left + " = " + right + ")";
                case NOT_EQUALS -> "!(" + left + " = " + right + ")";
                case LESS -> "(" + left + " < " + right + ")";
                case LESS_EQUALS -> "(" + left + " <= " + right + ")";
                case GREATER -> "(" + left + " > " + right + ")";
                case GREATER_EQUALS -> "(" + left + " >= " + right + ")";
                case AND -> "(" + left + " & " + right + ")";
                case OR -> "(" + left + " | " + right + ")";
                default -> throw unsupported(binary,
                    "binary operator '" + binary.getOperator().asString() + "'");
            };
        }
        if (expression instanceof ConditionalExpr conditional) {
            // \match elimination produces nested conditionals
            return "\\if (" + renderTerm(conditional.getCondition()) + ") ("
                + renderTerm(conditional.getThenExpr()) + ") \\else ("
                + renderTerm(conditional.getElseExpr()) + ")";
        }
        throw unsupported(expression, expression.getClass().getSimpleName());
    }

    private static String asOperand(Expression expression) {
        String text = renderTerm(expression);
        return text.startsWith("(") || text.startsWith("\\if") ? text : "(" + text + ")";
    }

    private static IllegalArgumentException unsupported(Expression expression, String what) {
        return new IllegalArgumentException("JML datatype expression '" + expression
            + "' is not supported in a datatype function body or equation at line "
            + expression.getRange().map(r -> r.begin.line).orElse(0) + " (" + what + ")");
    }

    /**
     * Renders an equation pattern to a term and records the sorts of the pattern variables.
     */
    private static String patternTerm(JmlPattern pattern, String expectedSort,
            Set<String> datatypeNames, Map<String, Constructor> constructorIndex,
            List<String> binders, String wildcardPrefix) {
        if (pattern instanceof JmlVariablePattern variable) {
            String name = variable.getNameAsString();
            binders.add("[ " + expectedSort + " " + name + " ]");
            return name;
        }
        if (pattern instanceof JmlWildcardPattern) {
            int i = 0;
            String name;
            Set<String> bound = new LinkedHashSet<>();
            binders.forEach(b -> bound.add(b.substring(b.lastIndexOf(' ') + 1)));
            do {
                name = "_" + wildcardPrefix + i++;
            } while (bound.contains(name));
            binders.add("[ " + expectedSort + " " + name + " ]");
            return name;
        }
        if (pattern instanceof JmlConstructorPattern constructorPattern) {
            Constructor constructor = constructorIndex.get(constructorPattern.getNameAsString());
            if (constructor == null
                    || constructor.parameters().size() != constructorPattern.getArguments()
                            .size()) {
                throw new IllegalArgumentException(
                    "Unknown JML constructor pattern '" + constructorPattern.getNameAsString()
                        + "' in an equation at line "
                        + constructorPattern.getRange().map(r -> r.begin.line).orElse(0));
            }
            List<String> args = new ArrayList<>();
            for (int i = 0; i < constructor.parameters().size(); i++) {
                args.add(patternTerm(constructorPattern.getArguments().get(i),
                    keySortOf(constructor.parameters().get(i).getType().asString(), datatypeNames),
                    datatypeNames, constructorIndex, binders, wildcardPrefix + "_" + i));
            }
            return call(constructor.name(), args);
        }
        throw new IllegalArgumentException("Unsupported JML pattern in an equation: "
            + pattern.getClass().getSimpleName() + " at line "
            + pattern.getRange().map(r -> r.begin.line).orElse(0));
    }

    /**
     * Maps every constructor name to its selector names, as consumed by the {@code \match}
     * elimination.
     *
     * @param datatypes the datatypes
     * @return constructor name to selector names
     */
    public static Map<String, List<String>> constructorSelectors(List<Datatype> datatypes) {
        Map<String, List<String>> result = new LinkedHashMap<>();
        for (Datatype datatype : datatypes) {
            for (Constructor constructor : datatype.constructors()) {
                result.put(constructor.name(), constructor.selectors());
            }
        }
        return result;
    }
}
