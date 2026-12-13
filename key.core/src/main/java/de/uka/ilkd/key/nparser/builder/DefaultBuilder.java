/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.nparser.builder;

import java.util.ArrayList;
import java.util.Collection;
import java.util.List;
import java.util.Objects;
import java.util.ResourceBundle;
import java.util.regex.Pattern;
import java.util.stream.Collectors;

import de.uka.ilkd.key.java.JavaInfo;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.StatementBlock;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.abstraction.PrimitiveType;
import de.uka.ilkd.key.java.ast.abstraction.Type;
import de.uka.ilkd.key.java.ast.declaration.VariableDeclaration;
import de.uka.ilkd.key.ldt.JavaDLTheory;
import de.uka.ilkd.key.logic.*;
import de.uka.ilkd.key.logic.op.*;
import de.uka.ilkd.key.logic.sort.*;
import de.uka.ilkd.key.nparser.JavaKeYParser;

import org.key_project.logic.*;
import org.key_project.logic.op.Function;
import org.key_project.logic.op.Operator;
import org.key_project.logic.op.ParsableVariable;
import org.key_project.logic.op.QuantifiableVariable;
import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.logic.sort.Sort;
import org.key_project.prover.rules.RuleSet;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.Pair;

import org.antlr.v4.runtime.ParserRuleContext;
import org.antlr.v4.runtime.Token;
import org.antlr.v4.runtime.tree.TerminalNode;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Helper class for are visitor that requires a namespaces and services. Also it provides the
 * evaluation of some basic {@link ParserRuleContext}s. This builder provides lookup functions for
 * the namespace set and also namespace for {@link SchemaVariable}. But it does not evaluate
 * schemaVariables, or other declarations.
 *
 * @author weigl
 * @version 1
 */
@NullMarked
public class DefaultBuilder extends AbstractBuilder<Object> {
    public static final String LIMIT_SUFFIX = "$lmtd";

    private static final ResourceBundle bundle =
        ResourceBundle.getBundle("de.uka.ilkd.key.nparser.builder.resources");

    protected final Services services;
    protected final NamespaceSet nss;

    private Namespace<SchemaVariable> schemaVariablesNamespace = new Namespace<>();

    public DefaultBuilder(Services services, NamespaceSet nss) {
        this.services = services;
        this.nss = nss;
    }

    @Override
    public List<String> visitPvset(JavaKeYParser.PvsetContext ctx) {
        return mapOf(ctx.varId());
    }

    @Override
    public List<RuleSet> visitRulesets(JavaKeYParser.RulesetsContext ctx) {
        return mapOf(ctx.ruleset());
    }

    @Override
    public RuleSet visitRuleset(JavaKeYParser.RulesetContext ctx) {
        String id = ctx.IDENT().getText();
        RuleSet h = ruleSets().lookup(new Name(id));
        if (h == null) {
            return semanticError(ctx, "Rule set %s was not previous defined.", id);
        }
        return h;
    }

    @Override
    public String visitSimple_ident_dots(JavaKeYParser.Simple_ident_dotsContext ctx) {
        return ctx.getText();
    }

    protected @Nullable Named lookup(Name n) {
        final Namespace<?>[] lookups =
            { programVariables(), variables(), schemaVariables(), functions() };
        return doLookup(n, lookups);
    }

    @SuppressWarnings("unchecked") // the namespace lookup is untyped; T is the caller-chosen
    // target type and enforced by the try/catch ClassCastException below
    protected @Nullable <T> T doLookup(Name n, Namespace<?>... lookups) {
        for (Namespace<?> lookup : lookups) {
            Object l;
            if (lookup != null && (l = lookup.lookup(n)) != null) {
                try {
                    return (T) l;
                } catch (ClassCastException e) {
                }
            }
        }
        return null;
    }

    protected void unbindVars(Namespace<QuantifiableVariable> orig) {
        namespaces().setVariables(orig);
    }

    /*
     * @Override public Integer visitLocation_ident(JavaKeYParser.Location_identContext ctx) { var
     * id =
     * accept(ctx.simple_ident()); if ("Location".equals(id)) { return LOCATION_MODIFIER; } else if
     * (!"Location".equals(id)) { semanticError(ctx,
     * "%s Attribute of a Non Rigid Function can only be 'Location'", id); } return NORMAL_NONRIGID;
     * }
     */

    @Override
    public List<Sort> visitArg_sorts_or_formula(JavaKeYParser.Arg_sorts_or_formulaContext ctx) {
        return mapOf(ctx.arg_sorts_or_formula_helper());
    }

    @SuppressWarnings({ "nullness:override.return.invalid", "NullAway" })
    @Override
    public @Nullable Sort visitArg_sorts_or_formula_helper(
            JavaKeYParser.Arg_sorts_or_formula_helperContext ctx) {
        if (ctx.FORMULA() != null) {
            return JavaDLTheory.FORMULA;
        } else {
            return accept(ctx.sortId());
        }
    }

    /*
     * @Override public Sort visitAny_sortId(JavaKeYParser.Any_sortIdContext ctx) { Pair<Sort, Type>
     * p =
     * accept(ctx.any_sortId_help()); return toArraySort(p, ctx.EMPTYBRACKETS().size()); }
     */

    /**
     * looks up a function, (program) variable or static query of the given name varfunc_id and the
     * argument terms args in the namespaces and java info.
     *
     * @param varfuncName
     *        the String with the symbols name
     * @param genericArgsCtxt
     *        the formal sort arguments, may be {@code null} when no parametric function arguments
     *        are present in the parse tree
     */
    protected Operator lookupVarfuncId(ParserRuleContext ctx, String varfuncName,
            JavaKeYParser.@Nullable Formal_sort_argsContext genericArgsCtxt) {
        Name name = new Name(varfuncName);
        @Nullable
        Operator[] operators =
            { schemaVariables().lookup(name), variables().lookup(name),
                programVariables().lookup(new ProgramElementName(varfuncName)),
                functions().lookup(name),
                AbstractTermTransformer.name2metaop(varfuncName),
            };

        for (@Nullable
        Operator op : operators) {
            if (op != null) {
                if (genericArgsCtxt != null) {
                    semanticError(genericArgsCtxt,
                        "The operator %s expect no generic arguments; got %s", op.name(),
                        genericArgsCtxt.getText());
                }
                return op;
            }
        }

        if (genericArgsCtxt != null) {
            var d = nss.parametricFunctions().lookup(name);
            if (d == null) {
                return semanticError(ctx, "Could not find parametric function: %s", name);
            }
            var args = getGenericArgs(genericArgsCtxt, d.getParameters());
            return ParametricFunctionInstance.get(d, args, services);
        }
        return semanticError(ctx, "Could not find (program) variable or constant %s", varfuncName);
    }

    public Sort toArraySort(Pair<Sort, Type> p, int numOfDimensions) {
        if (numOfDimensions != 0) {
            final JavaInfo ji = getJavaInfo();
            Sort sort = ArraySort.getArraySortForDim(p.first, p.second, numOfDimensions,
                ji.objectSort(), ji.cloneableSort(), ji.serializableSort());
            Sort s = sort;
            do {
                final ArraySort as = (ArraySort) s;
                sorts().add(as);
                s = as.elementSort();
            } while (s instanceof ArraySort && sorts().lookup(s.name()) == null);
            return sort;
        } else {
            return p.first;
        }
    }

    /**
     * looks up and returns the sort of the given name or null if none has been found. If the sort
     * is not found for the first time, the name is expanded with "java.lang." and the look up
     * restarts
     */
    protected @Nullable Sort lookupSort(String name) {
        Sort result = sorts().lookup(new Name(name));
        if (result == null) {
            if (name.equals(NullSort.NAME.toString())) {
                Sort objectSort = sorts().lookup(new Name("java.lang.Object"));
                if (objectSort == null) {
                    return semanticError(null,
                        "Null sort cannot be used before java.lang.Object is declared");
                }
                result = new NullSort(objectSort);
                sorts().add(result);
            } else {
                result = sorts().lookup(new Name("java.lang." + name));
            }
        }
        // Look for alias
        if (result == null) {
            SortAlias alias = namespaces().sortAliases().lookup(name);
            if (alias != null) {
                result = alias.aliasedSort();
            }
        }
        return result;
    }

    public NamespaceSet namespaces() {
        return nss;
    }

    protected Namespace<Sort> sorts() {
        return namespaces().sorts();
    }

    protected Namespace<Function> functions() {
        return namespaces().functions();
    }

    protected Namespace<RuleSet> ruleSets() {
        return namespaces().ruleSets();
    }

    protected Namespace<QuantifiableVariable> variables() {
        return namespaces().variables();
    }

    protected Namespace<IProgramVariable> programVariables() {
        return namespaces().programVariables();
    }

    protected Namespace<Choice> choices() {
        return namespaces().choices();
    }

    protected org.key_project.logic.MetaSpace docsSpace() {
        return namespaces().docs();
    }


    @Override
    public String visitString_value(JavaKeYParser.String_valueContext ctx) {
        return ctx.getText().substring(1, ctx.getText().length() - 1);
    }

    public JavaInfo getJavaInfo() {
        return getServices().getJavaInfo();
    }

    public Services getServices() {
        return services;
    }

    public Namespace<SchemaVariable> schemaVariables() {
        return schemaVariablesNamespace;
    }

    public void setSchemaVariables(Namespace<SchemaVariable> ns) {
        this.schemaVariablesNamespace = ns;
    }

    /**
     * Resolves the given list of variable identifiers against the current namespaces.
     * <p>
     * The identifier list of a variable-ids context is always present; the dereference of the
     * (nullable) accepted list is suppressed with a scoped key.
     */
    @Override
    @SuppressWarnings("nullness:dereference.of.nullable")
    public Object visitVarIds(JavaKeYParser.VarIdsContext ctx) {
        Collection<String> ids = Objects.requireNonNull(accept(ctx.simple_ident_comma_list()));
        List<ParsableVariable> list = new ArrayList<>(ids.size());
        for (String id : ids) {
            ParsableVariable v = (ParsableVariable) lookup(new Name(id));
            if (v == null) {
                return semanticError(ctx, "Variable " + id + " not declared.");
            }
            list.add(v);
        }
        return list;
    }


    @Override
    public Object visitSimple_ident_dots_comma_list(
            JavaKeYParser.Simple_ident_dots_comma_listContext ctx) {
        return mapOf(ctx.simple_ident_dots());
    }

    @Override
    public String visitSimple_ident(JavaKeYParser.Simple_identContext ctx) {
        return ctx.getText();
    }

    @Override
    public List<String> visitSimple_ident_comma_list(
            JavaKeYParser.Simple_ident_comma_listContext ctx) {
        return mapOf(ctx.simple_ident());
    }

    @Override
    public List<Boolean> visitWhere_to_bind(JavaKeYParser.Where_to_bindContext ctx) {
        List<Boolean> list = new ArrayList<>(ctx.children.size());
        ctx.b.forEach(it -> list.add(it.getText().equalsIgnoreCase("true")));
        return list;
    }

    @Override
    public List<Sort> visitArg_sorts(JavaKeYParser.Arg_sortsContext ctx) {
        return mapOf(ctx.sortId());
    }

    /**
     * The array-sort path forwards a possibly-absent primitive Java type ({@code t} remains
     * {@code null} for non-primitive sort aliases) through {@code Pair}, which only admits non-null
     * type arguments; the pre-existing nullable component cannot be expressed, so the type
     * inference difference is suppressed with a scoped key. The looked-up parametric sort
     * declaration is asserted present below; its dereference is suppressed with a scoped key.
     */
    @SuppressWarnings({ "nullness:type.arguments.not.inferred",
        "nullness:dereference.of.nullable", "NullAway" })
    @Override
    public Sort visitSortId(JavaKeYParser.SortIdContext ctx) {
        String primitiveName = ctx.id.getText();
        if (ctx.formal_sort_args() != null) {
            // parametric sorts should be instantiated
            ParametricSortDecl sortDecl = nss.parametricSorts().lookup(primitiveName);
            if (sortDecl == null) {
                return semanticError(ctx, "Could not find polymorphic sort: %s", primitiveName);
            }
            ImmutableList<GenericArgument> params =
                getGenericArgs(ctx.formal_sort_args(), sortDecl.getParameters());
            return ParametricSortInstance.get(sortDecl, params, services);
        }
        // Special handling for byte, char, short, long:
        // these are *not* sorts, but they are nevertheless valid
        // prefixes for array sorts such as byte[], char[][][].
        // Thus, we consider them aliases for the "int" sort, and remember
        // the corresponding Java type for the case that an array sort
        // is being declared.
        Type t = null;
        if (primitiveName.equals(PrimitiveType.JAVA_BYTE.getName())) {
            t = PrimitiveType.JAVA_BYTE;
            primitiveName = PrimitiveType.JAVA_INT.getName();
        } else if (primitiveName.equals(PrimitiveType.JAVA_CHAR.getName())) {
            t = PrimitiveType.JAVA_CHAR;
            primitiveName = PrimitiveType.JAVA_INT.getName();
        } else if (primitiveName.equals(PrimitiveType.JAVA_SHORT.getName())) {
            t = PrimitiveType.JAVA_SHORT;
            primitiveName = PrimitiveType.JAVA_INT.getName();
        } else if (primitiveName.equals(PrimitiveType.JAVA_INT.getName())) {
            t = PrimitiveType.JAVA_INT;
            primitiveName = PrimitiveType.JAVA_INT.getName();
        } else if (primitiveName.equals(PrimitiveType.JAVA_LONG.getName())) {
            t = PrimitiveType.JAVA_LONG;
            primitiveName = PrimitiveType.JAVA_INT.getName();
        } else if (primitiveName.equals(PrimitiveType.JAVA_BIGINT.getName())) {
            t = PrimitiveType.JAVA_BIGINT;
            primitiveName = PrimitiveType.JAVA_BIGINT.getName();
        }
        Sort s = lookupSort(primitiveName);
        if (s == null) {
            return semanticError(ctx, "Could not find sort: %s", ctx.getText());
        }

        if (!ctx.EMPTYBRACKETS().isEmpty()) {
            return toArraySort(new Pair<>(s, t), ctx.EMPTYBRACKETS().size());
        }
        return s;
    }

    private ImmutableList<GenericArgument> getGenericArgs(JavaKeYParser.Formal_sort_argsContext ctx,
            ImmutableList<GenericParameter> params) {
        if (ctx.sortId().size() != params.size()) {
            semanticError(ctx, "Expected %d sort arguments, got only %d",
                params.size(), ctx.sortId().size());
        }
        ImmutableList<GenericArgument> args = ImmutableList.nil();
        for (int i = params.size() - 1; i >= 0; i--) {
            var arg = ctx.sortId(i);
            var sort = visitSortId(arg);
            args = args.prepend(new GenericArgument(sort));
        }
        return args;
    }

    /**
     * Resolves the KeY Java type for the given type mapping, trying the Java info lookup and the
     * array-sort parser before falling back to a sort-only type.
     * <p>
     * The synthesized array declaration's type reference is guaranteed to carry a KeY Java type;
     * the dereference of the (nullable) type reference is suppressed with a scoped key.
     */
    @Override
    @SuppressWarnings({ "nullness:dereference.of.nullable", "NullAway" })
    public KeYJavaType visitTypemapping(JavaKeYParser.TypemappingContext ctx) {
        boolean array = false;
        StringBuilder type = new StringBuilder(visitSimple_ident_dots(ctx.simple_ident_dots()));
        for (int i = 0; i < ctx.EMPTYBRACKETS().size(); i++) {
            array = true;
            type.append("[]");
        }

        KeYJavaType kjt;
        kjt = getJavaInfo().getKeYJavaType(type.toString());

        // expand to "java.lang"
        if (kjt == null) {
            try {
                String guess = "java.lang." + type;
                kjt = getJavaInfo().getKeYJavaType(guess);
            } catch (Exception ignored) {
            }
        }

        // arrays
        if (kjt == null && array) {
            try {
                JavaBlock jb = getJavaInfo().readJavaBlock("{" + type + " k;}");
                kjt = ((VariableDeclaration) ((StatementBlock) jb.program()).getChildAt(0))
                        .getTypeReference().getKeYJavaType();
            } catch (Exception ignored) {
            }
        }

        // try as sort without Java type (need e.g. for "Heap")
        if (kjt == null) {
            Sort sort = lookupSort(type.toString());
            if (sort != null) {
                kjt = new KeYJavaType(sort);
            }
        }

        if (kjt == null) {
            return semanticError(ctx, "Unknown type: " + type);
        }

        return kjt;
    }

    @Override
    public Object visitFuncpred_name(JavaKeYParser.Funcpred_nameContext ctx) {
        return ctx.getText();
    }

    /**
     * The overridden declaration requires a non-null return type, but this implementation may
     * legitimately return {@code null}; the difference is suppressed with a scoped key.
     */
    @SuppressWarnings({ "nullness:override.return.invalid", "NullAway" })
    @Override
    public @Nullable List<GenericParameter> visitFormal_sort_param_decls(
            JavaKeYParser.Formal_sort_param_declsContext ctx) {
        return mapOf(ctx.formal_sort_param_decl());
    }

    /**
     * The overridden declaration requires a non-null return type, but this implementation may
     * legitimately return {@code null}; the difference is suppressed with a scoped key.
     */
    @SuppressWarnings({ "nullness:override.return.invalid", "NullAway" })
    @Override
    public @Nullable GenericParameter visitFormal_sort_param_decl(
            JavaKeYParser.Formal_sort_param_declContext ctx) {

        GenericParameter.Variance variance;
        if (ctx.PLUS() != null) {
            variance = GenericParameter.Variance.COVARIANT;
        } else if (ctx.MINUS() != null) {
            variance = GenericParameter.Variance.CONTRAVARIANT;
        } else {
            variance = GenericParameter.Variance.INVARIANT;
        }

        var name = ctx.simple_ident().getText();
        Sort paramSort = sorts().lookup(name);
        if (paramSort == null) {
            return semanticError(ctx, "Parameter sort %s not found", name);
        }
        if (!(paramSort instanceof GenericSort)) {
            return semanticError(ctx, "Parameter sort %s is not a generic sort", name);
        }
        return new GenericParameter((GenericSort) paramSort, variance);
    }


    protected @Nullable String processDocumentation(TerminalNode terminalNode) {
        if (terminalNode != null)
            return processDocumentation(terminalNode.getSymbol());
        return null;
    }

    protected String processDocumentation(List<Token> maindoc) {
        return maindoc.stream().map(this::processDocumentation).collect(Collectors.joining("\n\n"));
    }

    protected @Nullable String processDocumentation(Token doc) {
        if (doc == null) {
            return null;
        }

        var text = doc.getText();
        int prefix = doc.getCharPositionInLine() + 2;
        Pattern REMOVE_INDENT = Pattern.compile("^[ ]{1," + prefix + "}", Pattern.MULTILINE);
        text = text.strip().substring(3, text.length() - 2);
        return REMOVE_INDENT.matcher(text).replaceAll("").trim();
    }

}
