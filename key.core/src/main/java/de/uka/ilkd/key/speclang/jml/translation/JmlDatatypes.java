/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.jml.translation;

import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;

import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.body.Parameter;
import com.github.javaparser.ast.jml.body.JmlDatatypeConstructor;
import com.github.javaparser.ast.jml.body.JmlDatatypeDeclaration;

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
 * Supported in this step: monomorphic datatypes with constructors, and datatype values in
 * specification expressions. Parametric datatypes and datatype functions with equations are
 * rejected with an explicit diagnostic until they are lowered as well.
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

    /** A monomorphic JML datatype declaration. */
    public record Datatype(String name, List<Constructor> constructors) {
    }

    private JmlDatatypes() {
    }

    /**
     * Collects and validates all JML datatype declarations of the given compilation units.
     *
     * @param units the parsed compilation units
     * @return the datatypes in declaration order
     * @throws IllegalArgumentException for datatypes without a KeY lowering (parametric
     *         datatypes, datatype functions/equations, unsupported argument types)
     */
    public static List<Datatype> collect(Iterable<CompilationUnit> units) {
        List<Datatype> result = new ArrayList<>();
        for (CompilationUnit unit : units) {
            for (JmlDatatypeDeclaration declaration : unit.findAll(JmlDatatypeDeclaration.class)) {
                result.add(toDatatype(declaration));
            }
        }
        return result;
    }

    private static Datatype toDatatype(JmlDatatypeDeclaration declaration) {
        String name = declaration.getNameAsString();
        if (!declaration.getTypeParameters().isEmpty()) {
            throw new IllegalArgumentException(
                "JML parametric datatype '" + name + "' is not supported by KeY yet at line "
                    + declaration.getRange().map(r -> r.begin.line).orElse(0));
        }
        if (!declaration.getFunctions().isEmpty()) {
            throw new IllegalArgumentException(
                "JML datatype functions/equations of '" + name
                    + "' are not supported by KeY yet at line "
                    + declaration.getRange().map(r -> r.begin.line).orElse(0));
        }
        List<Constructor> constructors = new ArrayList<>();
        for (JmlDatatypeConstructor constructor : declaration.getConstructors()) {
            for (Parameter parameter : constructor.getParameters()) {
                requireSupportedSort(parameter, declaration, name);
            }
            constructors.add(
                new Constructor(constructor.getNameAsString(),
                    new ArrayList<>(constructor.getParameters())));
        }
        return new Datatype(name, constructors);
    }

    /**
     * KeY's datatype declaration has no notion of Java types, so constructor arguments must be
     * primitives with a logic sort or other datatypes.
     */
    private static void requireSupportedSort(Parameter parameter,
            JmlDatatypeDeclaration declaration, String datatype) {
        String type = parameter.getType().asString();
        if (!(type.equals("int") || type.equals("boolean") || isDatatypeName(declaration, type))) {
            throw new IllegalArgumentException("Unsupported JML datatype argument type '" + type
                + "' in datatype '" + datatype + "' at line "
                + declaration.getRange().map(r -> r.begin.line).orElse(0)
                + "; only int, boolean and other datatypes are supported");
        }
    }

    /**
     * Returns the KeY sort name for a constructor parameter type: primitives keep their name, a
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

    private static boolean isDatatypeName(JmlDatatypeDeclaration declaration, String type) {
        return declaration.findCompilationUnit()
                .map(unit -> unit.findAll(JmlDatatypeDeclaration.class).stream()
                        .anyMatch(d -> d.getNameAsString().equals(type)))
                .orElse(false);
    }

    /**
     * Renders the given datatypes as a KeY {@code \datatypes} declaration block.
     *
     * @param datatypes the datatypes to render
     * @return the declaration text, or the empty string if there is nothing to declare
     */
    public static String toKeyDeclarations(List<Datatype> datatypes) {
        if (datatypes.isEmpty()) {
            return "";
        }
        Set<String> datatypeNames = datatypes.stream().map(Datatype::name)
                .collect(java.util.stream.Collectors.toSet());
        StringBuilder text = new StringBuilder("\\datatypes {\n");
        for (Datatype datatype : datatypes) {
            text.append(datatype.name()).append(" = ");
            for (int i = 0; i < datatype.constructors().size(); i++) {
                if (i > 0) {
                    text.append(" | ");
                }
                Constructor constructor = datatype.constructors().get(i);
                text.append(constructor.name());
                if (!constructor.parameters().isEmpty()) {
                    text.append('(');
                    for (int p = 0; p < constructor.parameters().size(); p++) {
                        if (p > 0) {
                            text.append(", ");
                        }
                        Parameter parameter = constructor.parameters().get(p);
                        text.append(keySortOf(parameter.getType().asString(), datatypeNames))
                                .append(' ').append(parameter.getNameAsString());
                    }
                    text.append(')');
                }
            }
            text.append(";\n");
        }
        return text.append("}\n").toString();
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
