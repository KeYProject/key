/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.translation;


import java.util.LinkedHashMap;
import java.util.Map;
import java.util.Objects;

import de.uka.ilkd.key.java.EnclosingClasses;
import de.uka.ilkd.key.java.JavaInfo;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.declaration.MemberDeclaration;
import de.uka.ilkd.key.java.ast.declaration.Modifier;
import de.uka.ilkd.key.logic.*;
import de.uka.ilkd.key.logic.op.LocationVariable;
import de.uka.ilkd.key.logic.op.LogicVariable;

import org.key_project.logic.Name;
import org.key_project.logic.Namespace;
import org.key_project.logic.op.ParsableVariable;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;


/**
 * Resolves property calls of any kind. Keeps a list of resolvers doing the actual work, and a stack
 * of namespaces to deal with several levels of local variables (e.g. "self", or iterator variables
 * in forall() or select() subtrees).
 */
@NullMarked
public abstract class SLResolverManager {

    public final SLExceptionFactory excManager;

    private ImmutableList<SLExpressionResolver> resolvers =
        ImmutableList.nil();
    private final @Nullable KeYJavaType specInClass;
    private final @Nullable String sourceName;
    private final @Nullable LocationVariable selfVar;
    private final TermBuilder tb;
    private final EnclosingClasses enclosingClasses;

    private ImmutableList<Namespace<LocationVariable>> localVariablesNamespaces =
        ImmutableList.nil();

    private ImmutableList<Namespace<LogicVariable>> logicVariablesNamespaces =
        ImmutableList.nil();

    private final Map<ParsableVariable, KeYJavaType> kjts = new LinkedHashMap<>();

    // -------------------------------------------------------------------------
    // constructors
    // -------------------------------------------------------------------------

    protected SLResolverManager(SLExceptionFactory excManager,
            @Nullable KeYJavaType specInClass, @Nullable String sourceName,
            @Nullable LocationVariable selfVar, JavaInfo javaInfo) {
        // assert excManager != null;
        this.excManager = excManager;
        this.specInClass = specInClass;
        this.sourceName = sourceName;
        this.selfVar = selfVar;
        this.tb = javaInfo.getServices().getTermBuilder();
        this.enclosingClasses = javaInfo.enclosingClasses();
    }


    /**
     * Returns the source name of the JML text whose names this manager resolves: the URI of its
     * file, or {@code null} if it is unknown.
     */
    public @Nullable String getSourceName() {
        return sourceName;
    }

    // -------------------------------------------------------------------------
    // internal methods
    // -------------------------------------------------------------------------

    protected void addResolver(SLExpressionResolver resolver) {
        assert resolver != null;
        resolvers = resolvers.append(resolver);
    }


    private String getShortName(String name) {
        return name.substring(name.lastIndexOf('.') + 1);
    }


    private boolean isFullyQualified(String name) {
        return name.contains(".");
    }


    /**
     * Tries to resolve a name as a local variable.
     */
    private @Nullable SLExpression resolveLocal(String name) {
        Name n = new Name(name);
        for (Namespace<LogicVariable> ns : logicVariablesNamespaces) {
            var logicVar = ns.lookup(n);
            if (logicVar != null) {
                JTerm varTerm = tb.var(logicVar);
                return new SLExpression(varTerm,
                    Objects.requireNonNull(kjts.get(logicVar), "no type for logic variable"));
            }
        }
        for (Namespace<LocationVariable> ns : localVariablesNamespaces) {
            var localVar = ns.lookup(n);
            if (localVar != null) {
                JTerm varTerm = tb.var(localVar);
                return new SLExpression(varTerm,
                    Objects.requireNonNull(kjts.get(localVar), "no type for local variable"));
            }
        }

        return null;
    }


    /**
     * Resolves a name without receiver. The name denotes a member of the innermost class that
     * has a member of this name (JLS 6.4.1). The candidates are the class of the specification
     * and the classes that lexically enclose it. Each resolver searches all these classes before
     * the next resolver is asked, so a field of an enclosing class takes precedence over a type
     * (JLS 6.5.2).
     */
    private @Nullable SLExpression resolveImplicit(String name, @Nullable SLParameters parameters)
            throws SLTranslationException {
        if (specInClass == null) {
            return null;
        }
        for (SLExpressionResolver resolver : resolvers) {
            final EnclosingClasses.Found<SLExpression> found =
                enclosingClasses.innermost(specInClass,
                    type -> resolver.resolve(implicitReceiver(type), name, parameters));
            if (found != null) {
                return found.member();
            }
        }
        return null;
    }

    /**
     * Returns the receiver of a name without receiver that denotes a member of {@code type}. It
     * is the lexically enclosing instance of the current object with respect to {@code type}
     * (JLS 8.1.3). In a static context it is the class {@code type}, which has static members
     * only.
     *
     * @param type the class of the specification or a class that lexically encloses it
     * @return the receiver
     */
    private SLExpression implicitReceiver(KeYJavaType type) {
        final JTerm instance = selfVar == null ? null
                : enclosingClasses.instance(tb.var(selfVar),
                    java.util.Objects.requireNonNull(specInClass), type);
        return instance == null ? new SLExpression(type) : new SLExpression(instance, type);
    }


    /**
     * Tries to resolve a name as a property call on an explicitly given receiver, by calling the
     * registered resolvers.
     */
    private @Nullable SLExpression resolveExplicit(@Nullable SLExpression receiver, String name,
            @Nullable SLParameters params)
            throws SLTranslationException {
        for (SLExpressionResolver resolver : resolvers) {
            SLExpression result = resolver.resolve(receiver, name, params);
            if (result != null) {
                return result;
            }
        }

        return null;
    }


    /**
     * Helper for resolve().
     */
    private @Nullable SLExpression resolveIt(@Nullable SLExpression receiver, String name,
            @Nullable SLParameters parameters) throws SLTranslationException {
        SLExpression result;

        if (receiver != null) {
            result = resolveExplicit(receiver, name, parameters);
        } else {
            // a call is no local variable (JLS 6.5.7.1)
            result = parameters == null ? resolveLocal(name) : null;
            if (result == null) {
                result = resolveImplicit(name, parameters);
            }
            if (result == null) {
                result = resolveExplicit(null, name, parameters);
            }
        }

        return result;
    }


    // -------------------------------------------------------------------------
    // public interface
    // -------------------------------------------------------------------------

    /**
     * Resolves arbitrary property calls.
     *
     * @param receiver the specified explicit receiver, or null
     * @param name name of the property
     * @param parameters actual parameters of the property call, or null
     * @return corresponding term, type or collection if successful, null otherwise
     */
    public @Nullable SLExpression resolve(@Nullable SLExpression receiver, String name,
            @Nullable SLParameters parameters) throws SLTranslationException {
        String shortName = name;

        if (isFullyQualified(name)) {
            SLExpression result = resolveIt(receiver, name, parameters);
            if (result != null) {
                return result;
            }
            shortName = getShortName(name);
        }

        return resolveIt(receiver, shortName, parameters);
    }


    /**
     * Pushes a new, empty namespace onto the stack.
     */
    public void pushLocalVariablesNamespace() {
        var ns = new Namespace<LocationVariable>();
        localVariablesNamespaces = localVariablesNamespaces.prepend(ns);
        logicVariablesNamespaces = logicVariablesNamespaces.prepend(new Namespace<>());
    }


    /**
     * Puts a local variable into the topmost namespace on the stack
     */
    public void putIntoTopLocalVariablesNamespace(LocationVariable pv, KeYJavaType kjt) {
        localVariablesNamespaces.head().addSafely(pv);
        kjts.put(pv, kjt);
    }

    /**
     * Puts a local variable into the topmost namespace on the stack
     */
    public void putIntoTopLogicVariablesNamespace(LogicVariable pv, KeYJavaType kjt) {
        logicVariablesNamespaces.head().addSafely(pv);
        kjts.put(pv, kjt);
    }


    /**
     * Puts a local variable into the topmost namespace on the stack
     */
    public void putIntoTopLocalVariablesNamespace(LocationVariable pv) {
        putIntoTopLocalVariablesNamespace(pv,
            Objects.requireNonNull(pv.getKeYJavaType(), "no type for local variable"));
    }

    /**
     * Puts a list of local variables into the topmost namespace on the stack.
     */
    public void putIntoTopLocalVariablesNamespace(ImmutableList<LogicVariable> pvs,
            KeYJavaType kjt) {
        for (LogicVariable pv : pvs) {
            putIntoTopLogicVariablesNamespace(pv, kjt);
        }
    }


    /**
     * Puts a list of local variables into the topmost namespace on the stack.
     */
    public void putIntoTopLocalVariablesNamespace(ImmutableList<? extends LocationVariable> pvs) {
        for (var pv : pvs) {
            putIntoTopLocalVariablesNamespace(pv,
                Objects.requireNonNull(pv.getKeYJavaType(), "no type for local variable"));
        }
    }


    /**
     * Throws away the topmost namespace on the stack.
     */
    public void popLocalVariablesNamespace() {
        localVariablesNamespaces = localVariablesNamespaces.tail();
        logicVariablesNamespaces = logicVariablesNamespaces.tail();
    }


    /**
     * Returns a specification-language based visibility level for the passed member that should
     * take precedence over Java's ordinary visibility, or null.
     */
    public @Nullable Modifier getSpecVisibility(MemberDeclaration md) {
        return null;
    }
}
