/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.nparser.builder;

import java.util.List;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.ldt.JavaDLTheory;
import de.uka.ilkd.key.logic.GenericArgument;
import de.uka.ilkd.key.logic.GenericParameter;
import de.uka.ilkd.key.logic.NamespaceSet;
import de.uka.ilkd.key.logic.op.*;
import de.uka.ilkd.key.logic.sort.ParametricSortInstance;
import de.uka.ilkd.key.nparser.JavaKeYParser;

import org.key_project.logic.Name;
import org.key_project.logic.Namespace;
import org.key_project.logic.op.Function;
import org.key_project.logic.op.SortedOperator;
import org.key_project.logic.sort.Sort;
import org.key_project.util.collection.ImmutableList;

import org.antlr.v4.runtime.Token;
import org.jspecify.annotations.NonNull;


/**
 * This visitor evaluates all secondary (level 1) declarations. This includes:
 * <ul>
 * <li>Predicates</li>
 * <li>Functions</li>
 * <li>Transformers</li>
 * </ul>
 * <p>
 * These information are registered into the given {@link NamespaceSet}.
 *
 * @author Alexander Weigl
 * @version 1
 */
public class FunctionPredicateBuilder extends DefaultBuilder {
    public FunctionPredicateBuilder(Services services, NamespaceSet nss) {
        super(services, nss);
    }

    @Override
    public Object visitFile(JavaKeYParser.FileContext ctx) {
        return accept(ctx.decls());
    }

    @Override
    @SuppressWarnings("unchecked") // mapMapOf's parameterized varargs (List<? extends
    // RuleContext>...) trigger a generic-array-creation warning that cannot be silenced at the
    // helper (protected, non-final => no @SafeVarargs)
    public Object visitDecls(JavaKeYParser.DeclsContext ctx) {
        mapMapOf(ctx.pred_decls(), ctx.func_decls(), ctx.transform_decls(), ctx.datatype_decls());
        return null;
    }

    @Override
    public Object visitDatatype_decl(JavaKeYParser.Datatype_declContext ctx) {
        // weigl: all datatypes are free ==> functions are unique!
        // boolean freeAdt = ctx.FREE() != null;
        Sort sort;
        var dtFnNamespace = new Namespace<@NonNull Function>();
        var dtPfnNamespace = new Namespace<@NonNull ParametricFunctionDecl>();
        ImmutableList<GenericParameter> genericParams;
        if (sorts().lookup(ctx.name.getText()) == null) {
            // Is polymorphic
            var psd = namespaces().parametricSorts().lookup(ctx.name.getText());
            assert psd != null;
            genericParams = psd.getParameters();
            ImmutableList<GenericArgument> args = ImmutableList.of();
            for (int i = psd.getParameters().size() - 1; i >= 0; i--) {
                var param = psd.getParameters().get(i);
                args = args.prepend(new GenericArgument(param.sort()));
            }
            sort = ParametricSortInstance.get(psd, args, services);
        } else {
            sort = sorts().lookup(ctx.name.getText());
            genericParams = null;
        }
        for (JavaKeYParser.Datatype_constructorContext constructorContext : ctx
                .datatype_constructor()) {
            Name name = new Name(constructorContext.name.getText());
            Sort[] args = new Sort[constructorContext.sortId().size()];
            var argNames = constructorContext.argName;
            var doc = processDocumentation(constructorContext.doc);
            for (int i = 0; i < args.length; i++) {
                Sort argSort = accept(constructorContext.sortId(i));
                args[i] = argSort;
                var argName = argNames.get(i).getText();
                SortedOperator alreadyDefinedFn = dtFnNamespace.lookup(argName);
                if (alreadyDefinedFn == null) {
                    alreadyDefinedFn = namespaces().functions().lookup(argName);
                }
                if (alreadyDefinedFn == null) {
                    alreadyDefinedFn = namespaces().programVariables().lookup(argName);
                }
                if (alreadyDefinedFn == null) {
                    var alreadyDefinedPfn = dtPfnNamespace.lookup(argName);
                    if (alreadyDefinedPfn != null) {
                        alreadyDefinedFn = ParametricFunctionInstance.get(alreadyDefinedPfn,
                            ImmutableList.of(new GenericArgument(sort)), services);
                    }
                }
                if (alreadyDefinedFn != null
                        && (!alreadyDefinedFn.sort().equals(argSort)
                                || !alreadyDefinedFn.argSorts().equals(ImmutableList.of(sort)))) {
                    // The condition checks whether there is already a function with the same name
                    // but different signature. This is necessarily true if there is a globally
                    // defined function of the same name and may or may not be true if there
                    // is another constructor argument of the same name.
                    semanticError(argNames.get(i), "Name already in namespace: %s" +
                        ". Identifiers in datatype definitions must be unique (also wrt. global functions).",
                        argName);
                }
                if (genericParams == null) {
                    Function fn =
                        new JFunction(new Name(argName), argSort, new Sort[] { sort }, null, false);
                    dtFnNamespace.add(fn);
                } else {
                    var fn = new ParametricFunctionDecl(new Name(argName), genericParams,
                        ImmutableList.of(sort), argSort, null, false, true, false);
                    dtPfnNamespace.add(fn);
                }
            }
            if (genericParams == null) {
                var fn = new JFunction(name, sort, args, null, true);
                functions().addSafely(fn);
                docsSpace().setDocumentation(fn, doc);
            } else {
                var fn = new ParametricFunctionDecl(name, genericParams, ImmutableList.of(args),
                    sort, null, true, true, false);
                namespaces().parametricFunctions().add(fn);
                docsSpace().setDocumentation(fn, doc);
            }
        }
        if (genericParams != null) {
            namespaces().parametricFunctions().addSafely(dtPfnNamespace.allElements());
        } else {
            namespaces().functions().addSafely(dtFnNamespace.allElements());
        }
        return null;
    }

    @Override
    public Object visitPred_decl(JavaKeYParser.Pred_declContext ctx) {
        String pred_name = accept(ctx.funcpred_name());
        List<GenericParameter> params = ctx.formal_sort_param_decls() == null ? null
                : visitFormal_sort_param_decls(ctx.formal_sort_param_decls());
        String doc = processDocumentation(ctx.doc);
        List<Boolean> whereToBind = accept(ctx.where_to_bind());
        List<Sort> argSorts = accept(ctx.arg_sorts());
        if (whereToBind != null && whereToBind.size() != argSorts.size()) {
            semanticError(ctx, "Where-to-bind list must have same length as argument list");
        }

        Function p;

        assert argSorts != null;
        Name name = new Name(pred_name);
        Boolean[] whereToBind1 =
            whereToBind == null ? null : whereToBind.toArray(new Boolean[0]);
        if (params == null) {
            if (nss.parametricFunctions().lookup(name) != null) {
                semanticError(ctx,
                    "Cannot declare predicate %s: Parametric predicate already exists", name);
            }
            p = new JFunction(name, JavaDLTheory.FORMULA,
                argSorts.toArray(new Sort[0]),
                whereToBind1, false);
        } else {
            if (functions().lookup(name) != null) {
                semanticError(ctx,
                    "Cannot declare parametric predicate %s: Predicate already exists", name);
            }
            var d = new ParametricFunctionDecl(name, ImmutableList.fromList(params),
                ImmutableList.fromList(argSorts),
                JavaDLTheory.FORMULA,
                whereToBind == null ? null : ImmutableList.of(whereToBind1), false, true,
                false);
            nss.parametricFunctions().addSafely(d);
            return null;
        }

        if (lookup(p.name()) == null) {
            functions().add(p);
            docsSpace().setDocumentation(p, doc);
        } else {
            // weigl: agreement on KaKeY meeting: this should be an error.
            semanticError(ctx, "Predicate '" + p.name() + "' is already defined!");
        }
        return null;
    }

    @Override
    public Object visitFunc_decl(JavaKeYParser.Func_declContext ctx) {
        boolean unique = ctx.UNIQUE() != null;
        Sort retSort = accept(ctx.sortId());
        String funcName = accept(ctx.funcpred_name());
        List<GenericParameter> params = ctx.formal_sort_param_decls() == null ? null
                : visitFormal_sort_param_decls(ctx.formal_sort_param_decls());
        List<Boolean[]> whereToBind = accept(ctx.where_to_bind());
        List<Sort> argSorts = accept(ctx.arg_sorts());
        assert argSorts != null;

        if (whereToBind != null && whereToBind.size() != argSorts.size()) {
            semanticError(ctx, "Where-to-bind list must have same length as argument list");
        }

        Function f;
        assert funcName != null;

        Name name = new Name(funcName);
        Boolean[] whereToBind1 =
            whereToBind == null ? null : whereToBind.toArray(new Boolean[0]);
        if (params == null) {
            if (nss.parametricFunctions().lookup(name) != null) {
                semanticError(ctx,
                    "Cannot declare function %s: Parametric function already exists", name);
            }
            f = new JFunction(name, retSort, argSorts.toArray(new Sort[0]),
                whereToBind1, unique);
        } else {
            if (functions().lookup(name) != null) {
                semanticError(ctx,
                    "Cannot declare parametric function %s: Function already exists", name);
            }
            var d = new ParametricFunctionDecl(name, ImmutableList.fromList(params),
                ImmutableList.fromList(argSorts),
                retSort, whereToBind == null ? null : ImmutableList.of(whereToBind1),
                unique, true, false);
            nss.parametricFunctions().add(d);
            return null;
        }

        if (lookup(f.name()) == null) {
            functions().add(f);
        } else {
            // weigl: agreement on KaKeY meeting: this should be an error.
            semanticError(ctx, "Function '" + funcName + "' is already defined!");
        }

        if (ctx.func_decl_syntax() != null) {
            List<Token> tokens = MixFixResolver.extractTokens(ctx.func_decl_syntax());
            tokens.remove(0);
            services.mixFixResolver.addMixFixRule(f, tokens);
        }

        return f;
    }

    @Override
    public Object visitFunc_decls(JavaKeYParser.Func_declsContext ctx) {
        return mapOf(ctx.func_decl());
    }


    @Override
    public Object visitTransform_decl(JavaKeYParser.Transform_declContext ctx) {
        Sort retSort = ctx.FORMULA() != null ? JavaDLTheory.FORMULA : accept(ctx.sortId());
        String trans_name = accept(ctx.funcpred_name());
        List<Sort> argSorts = accept(ctx.arg_sorts_or_formula());
        Transformer t =
            new Transformer(new Name(trans_name), retSort, ImmutableList.fromList(argSorts));
        if (lookup(t.name()) == null) {
            functions().add(t);
        }
        return null;
    }


    @Override
    public Object visitTransform_decls(JavaKeYParser.Transform_declsContext ctx) {
        return mapOf(ctx.transform_decl());
    }


    @Override
    public Object visitPred_decls(JavaKeYParser.Pred_declsContext ctx) {
        return mapOf(ctx.pred_decl());
    }
}
