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
import com.github.javaparser.ast.Node;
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
import com.github.javaparser.ast.type.ClassOrInterfaceType;
import com.github.javaparser.ast.type.TypeParameter;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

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
 * Parametric datatypes are monomorphised: KeY's JML grammar has no syntax for instantiating a
 * parametric logic function in a specification call and JMLtk's symbol solver does not resolve
 * datatype types, so the instantiation is read from the specification's type uses. A datatype
 * must have exactly one instantiation in the problem (e.g. {@code List<Integer>} everywhere);
 * its declaration is then emitted monomorphically under the original name and the type arguments
 * are dropped from the specification type nodes, so constructor and function calls keep their
 * names. Instantiating one datatype with different sort tuples, or with a non-logic type, is
 * rejected loudly.
 */
public final class JmlDatatypes {

    private static final Logger LOGGER = LoggerFactory.getLogger(JmlDatatypes.class);

    /**
     * A constructor of a JML datatype. The parameter names are also the names of the selectors
     * (destructor functions) that KeY generates for the constructor.
     */
    public record Constructor(String name, List<String> parameterNames,
            List<String> parameterTypes) {
        public List<String> selectors() {
            return parameterNames;
        }
    }

    /** One equation clause of a datatype function. */
    public record Clause(List<JmlPattern> patterns, Expression body) {
    }

    /** A function declared inside a JML datatype. */
    public record Function(String name, String returnType, List<String> parameterNames,
            List<String> parameterTypes, Expression body, List<Clause> clauses) {
    }

    /**
     * A JML datatype declaration. {@code typeParameters} is empty for a monomorphic datatype;
     * {@code instantiations} holds the type-argument lists of the JML type uses found in the
     * specification (empty for a monomorphic datatype).
     */
    public record Datatype(String name, List<String> typeParameters, List<Constructor> constructors,
            List<Function> functions, List<List<String>> instantiations) {
        public boolean isParametric() {
            return !typeParameters.isEmpty();
        }
    }

    private JmlDatatypes() {
    }

    /**
     * Collects all JML datatype declarations of the given compilation units, together with the
     * type-argument lists with which a parametric datatype is used in a JML type position.
     *
     * @param units the parsed compilation units
     * @return the datatypes in declaration order
     */
    public static List<Datatype> collect(Iterable<CompilationUnit> units) {
        List<CompilationUnit> unitList = new ArrayList<>();
        units.forEach(unitList::add);
        List<JmlDatatypeDeclaration> declarations = new ArrayList<>();
        for (CompilationUnit unit : unitList) {
            for (JmlDatatypeDeclaration declaration : unit.findAll(JmlDatatypeDeclaration.class)) {
                declarations.add(declaration);
            }
        }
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
        byName.forEach((name, declaration) -> result.put(name,
            toDatatype(declaration, findInstantiations(unitList, declaration))));
        return new ArrayList<>(result.values());
    }

    private static boolean sameSourceLocation(JmlDatatypeDeclaration a, JmlDatatypeDeclaration b) {
        return a.getRange().equals(b.getRange()) && a.findCompilationUnit()
                .flatMap(CompilationUnit::getStorage).map(s -> s.getFileName().toString())
                .equals(b.findCompilationUnit().flatMap(CompilationUnit::getStorage)
                        .map(s -> s.getFileName().toString()));
    }

    private static Datatype toDatatype(JmlDatatypeDeclaration declaration,
            List<List<String>> instantiations) {
        String name = declaration.getNameAsString();
        List<String> typeParameters = declaration.getTypeParameters().stream()
                .map(TypeParameter::getNameAsString).toList();
        List<Constructor> constructors = new ArrayList<>();
        for (JmlDatatypeConstructor constructor : declaration.getConstructors()) {
            constructors.add(new Constructor(constructor.getNameAsString(),
                constructor.getParameters().stream().map(Parameter::getNameAsString).toList(),
                constructor.getParameters().stream().map(p -> p.getType().asString()).toList()));
        }
        List<Function> functions = new ArrayList<>();
        for (JmlDatatypeFunction function : declaration.getFunctions()) {
            List<Clause> clauses = new ArrayList<>();
            for (JmlDatatypeFunctionClause clause : function.getClauses()) {
                clauses.add(new Clause(new ArrayList<>(clause.getPatterns()), clause.getBody()));
            }
            functions.add(new Function(function.getNameAsString(), function.getType().asString(),
                function.getParameters().stream().map(Parameter::getNameAsString).toList(),
                function.getParameters().stream().map(p -> p.getType().asString()).toList(),
                function.getBody().orElse(null), clauses));
        }
        return new Datatype(name, typeParameters, constructors, functions, instantiations);
    }

    /**
     * Finds the JML type uses {@code D<…>} of the given datatype. Only JML type positions are
     * considered, so that Java uses of a class with the same name (e.g. {@code java.util.List})
     * are not mistaken for datatype instantiations.
     */
    private static List<List<String>> findInstantiations(List<CompilationUnit> units,
            JmlDatatypeDeclaration declaration) {
        if (declaration.getTypeParameters().isEmpty()) {
            return List.of();
        }
        Set<List<String>> instantiations = new LinkedHashSet<>();
        for (CompilationUnit unit : units) {
            for (ClassOrInterfaceType type : unit.findAll(ClassOrInterfaceType.class)) {
                if (!type.getNameAsString().equals(declaration.getNameAsString())
                        || type.getTypeArguments().isEmpty()
                        || !inJmlContext(type)
                        || isInside(declaration, type)) {
                    continue;
                }
                instantiations.add(type.getTypeArguments().get().stream()
                        .map(arg -> arg.asString()).toList());
            }
        }
        return new ArrayList<>(instantiations);
    }

    private static boolean inJmlContext(Node node) {
        return node.findAncestor(
            ancestor -> ancestor.getClass().getPackageName()
                    .startsWith("com.github.javaparser.ast.jml")) != null;
    }

    private static boolean isInside(Node ancestor, Node node) {
        Node current = node;
        while (current != null) {
            if (current == ancestor) {
                return true;
            }
            current = current.getParentNode().orElse(null);
        }
        return false;
    }

    /**
     * Drops the type arguments of JML type uses of monomorphised datatypes, so that the
     * serialized specification contains {@code List} instead of {@code List<Integer>}, which
     * KeY's JML grammar can parse. Only JML type positions are rewritten.
     *
     * @param units the compilation units to rewrite in place
     * @param datatypes the collected datatypes
     */
    public static void dropTypeArguments(Iterable<CompilationUnit> units,
            List<Datatype> datatypes) {
        Set<String> parametric = new LinkedHashSet<>();
        for (Datatype datatype : datatypes) {
            if (datatype.isParametric() && resolveInstantiation(datatype, datatypes) != null) {
                parametric.add(datatype.name());
            }
        }
        if (parametric.isEmpty()) {
            return;
        }
        for (CompilationUnit unit : units) {
            for (ClassOrInterfaceType type : unit.findAll(ClassOrInterfaceType.class)) {
                if (type.getTypeArguments().isPresent()
                        && parametric.contains(type.getNameAsString())
                        && inJmlContext(type)
                        && type.findAncestor(JmlDatatypeDeclaration.class).isEmpty()) {
                    type.setTypeArguments(
                        (com.github.javaparser.ast.NodeList<com.github.javaparser.ast.type.Type>) null);
                }
            }
        }
    }

    /**
     * Renders the given datatypes as KeY declarations: {@code \datatypes} for the sorts and
     * constructors, {@code \functions} for the datatype functions and {@code \axioms} for their
     * defining equations.
     *
     * @param datatypes the datatypes to render
     * @return the declaration text, or the empty string if there is nothing to declare
     * @throws IllegalArgumentException if a parametric datatype is used with no unambiguous
     *         instantiation or a member type has no KeY sort
     */
    public static String toKeyDeclarations(List<Datatype> datatypes) {
        Set<String> datatypeNames = new LinkedHashSet<>();
        datatypes.forEach(d -> datatypeNames.add(d.name()));
        // Resolve the instantiation of every parametric datatype first: a datatype without a
        // JML use is simply not declared, an ambiguous one is rejected.
        Map<String, Map<String, String>> substitutions = new LinkedHashMap<>();
        List<Datatype> declared = new ArrayList<>();
        for (Datatype datatype : datatypes) {
            if (!datatype.isParametric()) {
                declared.add(datatype);
                continue;
            }
            Map<String, String> substitution = resolveInstantiation(datatype, datatypes);
            if (substitution == null) {
                LOGGER.warn("JML parametric datatype '{}' is not instantiated in any JML type "
                    + "use; it is not declared", datatype.name());
                continue;
            }
            substitutions.put(datatype.name(), substitution);
            declared.add(datatype);
        }
        if (declared.isEmpty()) {
            return "";
        }
        datatypeNames.retainAll(declared.stream().map(Datatype::name).toList());

        Map<String, Constructor> constructorIndex = new LinkedHashMap<>();
        declared.forEach(d -> d.constructors()
                .forEach(c -> constructorIndex.put(c.name(), c)));

        StringBuilder text = new StringBuilder("\\datatypes {\n");
        for (Datatype datatype : declared) {
            Map<String, String> substitution = substitutions.getOrDefault(datatype.name(),
                Map.of());
            text.append(datatype.name()).append(" = ");
            for (int i = 0; i < datatype.constructors().size(); i++) {
                if (i > 0) {
                    text.append(" | ");
                }
                text.append(renderConstructor(datatype, datatype.constructors().get(i),
                    substitution, datatypeNames));
            }
            text.append(";\n");
        }
        text.append("}\n");

        List<String> functions = new ArrayList<>();
        List<String> axioms = new ArrayList<>();
        for (Datatype datatype : declared) {
            Map<String, String> substitution = substitutions.getOrDefault(datatype.name(),
                Map.of());
            for (Function function : datatype.functions()) {
                functions.add(renderFunction(datatype, function, substitution, datatypeNames));
                renderAxioms(datatype, function, substitution, datatypeNames, constructorIndex,
                    axioms);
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

    /**
     * Resolves the single instantiation of a parametric datatype. Returns {@code null} if the
     * datatype is not used with type arguments anywhere.
     */
    private static Map<String, String> resolveInstantiation(Datatype datatype,
            List<Datatype> datatypes) {
        Set<String> datatypeNames = new LinkedHashSet<>();
        datatypes.forEach(d -> datatypeNames.add(d.name()));
        Set<List<String>> resolved = new LinkedHashSet<>();
        for (List<String> instantiation : datatype.instantiations()) {
            if (instantiation.size() != datatype.typeParameters().size()) {
                throw new IllegalArgumentException("JML datatype '" + datatype.name()
                    + "' expects " + datatype.typeParameters().size()
                    + " type argument(s) but is used with " + instantiation.size());
            }
            List<String> sorts = new ArrayList<>();
            for (String argument : instantiation) {
                sorts.add(resolveTypeArgument(datatype, argument, datatypeNames));
            }
            resolved.add(sorts);
        }
        if (resolved.isEmpty()) {
            return null;
        }
        if (resolved.size() > 1) {
            throw new IllegalArgumentException("JML parametric datatype '" + datatype.name()
                + "' is used with different type arguments " + resolved
                + "; KeY monomorphises a JML datatype to a single instantiation per problem");
        }
        Map<String, String> substitution = new LinkedHashMap<>();
        List<String> sorts = resolved.iterator().next();
        for (int i = 0; i < datatype.typeParameters().size(); i++) {
            substitution.put(datatype.typeParameters().get(i), sorts.get(i));
        }
        return substitution;
    }

    private static String resolveTypeArgument(Datatype datatype, String argument,
            Set<String> datatypeNames) {
        String text = argument.trim();
        // JML parses primitive type arguments, but reports a problem; accepting them here keeps
        // the diagnostic about the actual limitation instead of a parser problem.
        switch (text) {
            case "int", "Integer", "java.lang.Integer" -> {
                return "int";
            }
            case "boolean", "Boolean", "java.lang.Boolean" -> {
                return "boolean";
            }
            default -> {
                if (datatypeNames.contains(text)) {
                    return text;
                }
                throw new IllegalArgumentException("JML datatype '" + datatype.name()
                    + "' cannot be instantiated with type '" + argument
                    + "': only int, boolean and monomorphic datatypes have a KeY sort");
            }
        }
    }

    private static String renderConstructor(Datatype datatype, Constructor constructor,
            Map<String, String> substitution, Set<String> datatypeNames) {
        StringBuilder text = new StringBuilder(constructor.name());
        if (!constructor.parameterNames().isEmpty()) {
            text.append('(');
            for (int p = 0; p < constructor.parameterNames().size(); p++) {
                if (p > 0) {
                    text.append(", ");
                }
                text.append(keySortOf(datatype, constructor.parameterTypes().get(p), substitution,
                    datatypeNames)).append(' ').append(constructor.parameterNames().get(p));
            }
            text.append(')');
        }
        return text.toString();
    }

    private static String renderFunction(Datatype datatype, Function function,
            Map<String, String> substitution, Set<String> datatypeNames) {
        StringBuilder text = new StringBuilder(
            keySortOf(datatype, function.returnType(), substitution, datatypeNames));
        text.append(' ').append(function.name()).append('(');
        for (int p = 0; p < function.parameterTypes().size(); p++) {
            if (p > 0) {
                text.append(", ");
            }
            text.append(keySortOf(datatype, function.parameterTypes().get(p), substitution,
                datatypeNames));
        }
        return text.append(");").toString();
    }

    /**
     * Returns the KeY sort name for a datatype member type: primitives keep their name, a type
     * parameter is replaced by its instantiation, the datatype itself (an occurrence of
     * {@code D<…>} inside {@code D}) becomes {@code D}, and another datatype keeps its name.
     */
    private static String keySortOf(Datatype datatype, String type,
            Map<String, String> substitution, Set<String> datatypeNames) {
        String text = type.trim();
        if (substitution.containsKey(text)) {
            return substitution.get(text);
        }
        if (text.equals("int") || text.equals("boolean")) {
            return text;
        }
        int genericStart = text.indexOf('<');
        if (genericStart >= 0) {
            String base = text.substring(0, genericStart).trim();
            if (base.equals(datatype.name())) {
                return base;
            }
            throw new IllegalArgumentException("JML datatype '" + datatype.name()
                + "' uses '" + type + "' as a member type; a parametric datatype may only refer "
                + "to itself or to monomorphic datatypes");
        }
        if (datatypeNames.contains(text)) {
            return text;
        }
        throw new IllegalArgumentException("JML datatype '" + datatype.name()
            + "' uses '" + type + "' as a member type; only int, boolean and datatypes have a "
            + "KeY sort");
    }

    private static void renderAxioms(Datatype datatype, Function function,
            Map<String, String> substitution, Set<String> datatypeNames,
            Map<String, Constructor> constructorIndex, List<String> axioms) {
        Map<String, List<String>> selectors = new LinkedHashMap<>();
        constructorIndex
                .forEach((name, constructor) -> selectors.put(name, constructor.selectors()));
        if (function.body() != null) {
            // int f(T1 p1, T2 p2) = body; ==> \forall T1 p1; T2 p2; f(p1, p2) = body;
            List<String> binders = new ArrayList<>();
            List<String> args = new ArrayList<>();
            for (int i = 0; i < function.parameterNames().size(); i++) {
                binders.add("[ "
                    + keySortOf(datatype, function.parameterTypes().get(i), substitution,
                        datatypeNames)
                    + " " + function.parameterNames().get(i) + " ]");
                args.add(function.parameterNames().get(i));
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
                if (i >= function.parameterTypes().size()) {
                    throw new IllegalArgumentException(
                        "Too many arguments in an equation of datatype function '" + function.name()
                            + "' in datatype '" + datatype.name() + "'");
                }
                String expected = keySortOf(datatype, function.parameterTypes().get(i),
                    substitution, datatypeNames);
                args.add(patternTerm(datatype, clause.patterns().get(i), expected, substitution,
                    datatypeNames, constructorIndex, binders, "w" + i));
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
            return "\\if (" + renderTerm(conditional.getCondition()) + ") \\then ("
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
    private static String patternTerm(Datatype datatype, JmlPattern pattern, String expectedSort,
            Map<String, String> substitution, Set<String> datatypeNames,
            Map<String, Constructor> constructorIndex, List<String> binders,
            String wildcardPrefix) {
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
                    || constructor.parameterTypes().size() != constructorPattern.getArguments()
                            .size()) {
                throw new IllegalArgumentException(
                    "Unknown JML constructor pattern '" + constructorPattern.getNameAsString()
                        + "' in an equation at line "
                        + constructorPattern.getRange().map(r -> r.begin.line).orElse(0));
            }
            List<String> args = new ArrayList<>();
            for (int i = 0; i < constructor.parameterTypes().size(); i++) {
                args.add(patternTerm(datatype, constructorPattern.getArguments().get(i),
                    keySortOf(datatype, constructor.parameterTypes().get(i), substitution,
                        datatypeNames),
                    substitution, datatypeNames, constructorIndex, binders,
                    wildcardPrefix + "_" + i));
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
