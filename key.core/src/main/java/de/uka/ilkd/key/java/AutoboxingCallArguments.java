/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java;

import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.abstraction.PrimitiveType;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.expression.PassiveExpression;
import de.uka.ilkd.key.java.ast.expression.operator.New;
import de.uka.ilkd.key.java.ast.reference.ExecutionContext;
import de.uka.ilkd.key.java.ast.reference.MethodReference;
import de.uka.ilkd.key.java.ast.reference.ReferencePrefix;
import de.uka.ilkd.key.java.ast.reference.SuperReference;
import de.uka.ilkd.key.java.ast.reference.ThisReference;
import de.uka.ilkd.key.java.ast.reference.TypeReference;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.logic.sort.ProgramSVSort;

import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.Nullable;

/**
 * Resolves the target of a method or constructor invocation and decides whether its actual
 * arguments require an implicit boxing or unboxing conversion to the formal parameter types.
 */
public final class AutoboxingCallArguments {

    private AutoboxingCallArguments() {
    }

    /**
     * Returns the method or constructor invocation inside a call expression, unwrapping a passive
     * expression if necessary.
     *
     * @param expression the expression to inspect
     * @return the method reference or instance creation, or {@code null} if the expression is
     *         neither
     */
    public static @Nullable Expression unwrapCall(@Nullable Expression expression) {
        Expression current = expression;
        while (current instanceof PassiveExpression passive) {
            ProgramElement child = passive.getChildAt(0);
            if (!(child instanceof Expression expressionChild)) {
                return null;
            }
            current = expressionChild;
        }
        if (current instanceof MethodReference || current instanceof New) {
            return current;
        }
        return null;
    }

    /**
     * Returns the actual argument expressions of a method reference or constructor invocation.
     */
    public static ImmutableList<? extends Expression> arguments(Expression call) {
        if (call instanceof MethodReference methodReference) {
            return methodReference.getArguments();
        }
        if (call instanceof New newExpression) {
            return newExpression.getArguments();
        }
        return ImmutableList.nil();
    }

    /**
     * Resolves the called method or constructor.
     *
     * @param call the method reference or instance creation
     * @param services the services
     * @param ec the execution context of the call
     * @return the called program method, or {@code null} if it cannot be resolved
     */
    public static @Nullable IProgramMethod resolveMethod(Expression call, Services services,
            @Nullable ExecutionContext ec) {
        Expression unwrapped = unwrapCall(call);
        if (unwrapped instanceof MethodReference methodReference) {
            return resolveMethodReference(methodReference, services, ec);
        }
        if (unwrapped instanceof New newExpression) {
            return resolveConstructor(newExpression, services, ec);
        }
        return null;
    }

    /**
     * Returns whether at least one actual argument of the call needs a boxing or unboxing
     * conversion to its formal parameter type. Calls with variadic parameters are not handled.
     *
     * @param call the method reference or instance creation
     * @param services the services
     * @param ec the execution context of the call
     * @return whether argument conversion is needed
     */
    public static boolean needsConversion(Expression call, Services services,
            @Nullable ExecutionContext ec) {
        Expression unwrapped = unwrapCall(call);
        if (unwrapped == null || !hasSimplePrefix(unwrapped, services, ec)) {
            return false;
        }
        if (unwrapped instanceof New newExpression
                && (newExpression.getTypeDeclarationCount() != 0
                        || resolveConstructor(newExpression, services, ec) == null)) {
            return false;
        }
        IProgramMethod method = resolveMethod(unwrapped, services, ec);
        if (method == null || method.isModel()) {
            return false;
        }
        var declaration = method.getMethodDeclaration();
        if (declaration == null || declaration.isVarArgMethod()) {
            return false;
        }
        ImmutableList<? extends Expression> args = arguments(unwrapped);
        int parameterCount = declaration.getParameterDeclarationCount();
        if (args.size() != parameterCount) {
            return false;
        }
        for (int i = 0; i < parameterCount; i++) {
            Expression argument = args.get(i);
            KeYJavaType actualType = expressionType(argument, services, ec);
            if (actualType == null) {
                continue;
            }
            KeYJavaType targetType = method.getParameterType(i);
            if (targetType != null && needsConversion(actualType, targetType, services)) {
                return true;
            }
        }
        return false;
    }

    /**
     * Returns whether an argument of type {@code actualType} needs an implicit boxing or unboxing
     * conversion to {@code targetType} in a method invocation context (JLS 5.3). Constant
     * narrowing before boxing is not part of a method invocation context.
     */
    public static boolean needsConversion(KeYJavaType actualType, KeYJavaType targetType,
            Services services) {
        JavaInfo javaInfo = services.getJavaInfo();
        if (targetType.getJavaType() instanceof PrimitiveType) {
            return AutoboxingTypeUtils.isUnboxingConversion(actualType, targetType, javaInfo);
        }
        if (actualType.getJavaType() instanceof PrimitiveType) {
            return AutoboxingTypeUtils.boxingWrapper(actualType, targetType, javaInfo) != null;
        }
        return false;
    }

    /**
     * Returns whether the call receiver is a simple expression (or a type, {@code this} or
     * {@code super}). Calls with complex receivers are first unfolded by the regular argument
     * evaluation rules, which preserve receiver-before-argument evaluation order.
     */
    public static boolean hasSimplePrefix(Expression call, Services services,
            @Nullable ExecutionContext ec) {
        Expression unwrapped = unwrapCall(call);
        ReferencePrefix prefix;
        if (unwrapped instanceof MethodReference methodReference) {
            prefix = methodReference.getReferencePrefix();
        } else if (unwrapped instanceof New newExpression) {
            prefix = newExpression.getReferencePrefix();
        } else {
            return false;
        }
        if (prefix == null || prefix instanceof ThisReference || prefix instanceof SuperReference
                || prefix instanceof TypeReference) {
            return true;
        }
        return ProgramSVSort.SIMPLEEXPRESSION.canStandFor(prefix, ec, services);
    }

    private static @Nullable IProgramMethod resolveMethodReference(MethodReference mr,
            Services services, @Nullable ExecutionContext ec) {
        ReferencePrefix prefix = mr.getReferencePrefix();
        KeYJavaType prefixType = staticPrefixType(prefix, mr, services, ec);
        if (prefixType == null) {
            return null;
        }
        if (ec != null) {
            IProgramMethod result = mr.method(services, prefixType, ec);
            if (result == null) {
                result = mr.method(services, prefixType,
                    mr.getMethodSignature(services, ec), prefixType);
            }
            return result;
        }
        return mr.method(services, prefixType, mr.getMethodSignature(services, null), prefixType);
    }

    private static @Nullable KeYJavaType staticPrefixType(@Nullable ReferencePrefix prefix,
            MethodReference mr, Services services, @Nullable ExecutionContext ec) {
        if (prefix == null && ec != null) {
            return mr.determineStaticPrefixType(services, ec);
        }
        if (prefix == null) {
            return null;
        }
        if (prefix instanceof ThisReference thisReference) {
            if (thisReference.getReferencePrefix() == null) {
                return ec == null ? null : ec.getTypeReference().getKeYJavaType();
            }
            if (thisReference.getReferencePrefix() instanceof TypeReference typeReference) {
                return typeReference.getKeYJavaType();
            }
            return null;
        }
        if (prefix instanceof SuperReference superReference) {
            return superReference.getKeYJavaType(services, ec);
        }
        if (prefix instanceof TypeReference typeReference) {
            return typeReference.getKeYJavaType();
        }
        if (prefix instanceof Expression expression) {
            try {
                return expression.getKeYJavaType(services, ec);
            } catch (RuntimeException e) {
                return null;
            }
        }
        return null;
    }

    private static @Nullable IProgramMethod resolveConstructor(New newExpression, Services services,
            @Nullable ExecutionContext ec) {
        KeYJavaType type = newExpression.getTypeReference().getKeYJavaType();
        if (type == null) {
            return null;
        }
        ImmutableList<KeYJavaType> signature = ImmutableList.nil();
        for (Expression arg : newExpression.getArguments()) {
            KeYJavaType typeOfArg = expressionType(arg, services, ec);
            if (typeOfArg == null) {
                return null;
            }
            signature = signature.append(typeOfArg);
        }
        return services.getJavaInfo().getConstructor(type, signature,
            services.getJavaInfo().getContainingClass(ec), true);
    }

    private static @Nullable KeYJavaType expressionType(Expression expression,
            Services services, @Nullable ExecutionContext ec) {
        try {
            return expression.getKeYJavaType(services, ec);
        } catch (RuntimeException e) {
            return null;
        }
    }
}
