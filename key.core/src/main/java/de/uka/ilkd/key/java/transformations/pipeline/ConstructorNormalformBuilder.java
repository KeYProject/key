/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
// This file is part of KeY - Integrated Deductive Software Design
//
// Copyright (C) 2001-2011 Universitaet Karlsruhe (TH), Germany
// Universitaet Koblenz-Landau, Germany
// Chalmers University of Technology, Sweden
// Copyright (C) 2011-2014 Karlsruhe Institute of Technology, Germany
// Technical University Darmstadt, Germany
// Chalmers University of Technology, Sweden
//
// The KeY system is protected by the GNU General
// Public License. See LICENSE.TXT for details.
//

package de.uka.ilkd.key.java.transformations.pipeline;

import java.util.ArrayList;
import java.util.List;
import java.util.Optional;
import java.util.stream.Collectors;

import com.github.javaparser.ast.AccessSpecifier;
import com.github.javaparser.ast.Modifier;
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.body.*;
import com.github.javaparser.ast.expr.*;
import com.github.javaparser.ast.stmt.BlockStmt;
import com.github.javaparser.ast.stmt.ExplicitConstructorInvocationStmt;
import com.github.javaparser.ast.stmt.ExpressionStmt;
import com.github.javaparser.ast.stmt.Statement;
import com.github.javaparser.ast.type.ClassOrInterfaceType;
import com.github.javaparser.ast.type.PrimitiveType;
import com.github.javaparser.ast.type.VoidType;
import com.github.javaparser.resolution.declarations.ResolvedReferenceTypeDeclaration;
import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.Nullable;

/**
 * Transforms the constructors of the given class to their
 * normalform. The constructor normalform can then be accessed via a
 * methodcall <code>&lt;init&gt;(cons_args)</code>. The visibility of
 * the normalform is the same as for the original constructor.
 */
public class ConstructorNormalformBuilder extends JavaTransformerAbstract {
    /**
     * creates the constructor normalform builder
     */
    public ConstructorNormalformBuilder(TransformationPipelineServices services) {
        super(services);
    }

    protected Optional<FieldDeclaration> getImplicitEnclosingThis(TypeDeclaration<?> cd) {
        return cd.getFieldByName(PipelineConstants.IMPLICIT_ENCLOSING_THIS);
    }

    private ConstructorDeclaration attachEmptyDefaultConstructor(ClassOrInterfaceDeclaration cd) {
        // attach Java original
        if (!cd.isInterface() && cd.getConstructors().isEmpty()) {
            cd.addConstructor(Modifier.DefaultKeyword.PUBLIC);
        }
        // create empty default constructor template for normalform()
        final ConstructorDeclaration constructor = new ConstructorDeclaration();
        constructor.setModifiers(Modifier.DefaultKeyword.PUBLIC);
        constructor.setBody(new BlockStmt());
        return constructor;
    }

    /**
     * Creates the normalform of the given constructor, that is declared
     * in class cd. For a detailed description of the normalform to be
     * built see the KeY Manual.
     *
     * @param cd
     *        the TypeDeclaration<?> where the cons is declared
     * @param cons
     *        the Constructor to be transformed
     */
    private void normalform(@NonNull ClassOrInterfaceDeclaration cd,
            @NonNull ConstructorDeclaration cons) {
        final var enclosingClass = getEnclosingClass(cd);
        NodeList<Modifier> mods = new NodeList<>();

        MethodDeclaration nf = new MethodDeclaration(
            mods,
            new VoidType(),
            PipelineConstants.CONSTRUCTOR_NORMALFORM_IDENTIFIER);
        final NodeList<Parameter> parameters = new NodeList<>();
        nf.setParameters(parameters);
        final var body = new BlockStmt();
        nf.setBody(body);
        cd.addMember(nf);
        final var etId = "$ENCLOSING_THIS";

        final var outerVars = services.getLocalVarsExternalToAnonClass(cd);

        Parameter implictParameter = null;

        if (enclosingClass.isPresent() && !cd.isStatic()) {
            Optional<FieldDeclaration> et = getImplicitEnclosingThis(cd);
            ClassOrInterfaceDeclaration td = enclosingClass.get();
            if (et.isPresent()) {
                implictParameter = new Parameter(
                    new ClassOrInterfaceType(null, td.getName().getIdentifier()),
                    etId);
                var ca = new AssignExpr(
                    new FieldAccessExpr(new ThisExpr(),
                        et.get().getVariables().get(0).getName().getIdentifier()),
                    implictParameter.getNameAsExpression(), AssignExpr.Operator.ASSIGN);

                body.addStatement(ca);
            }
        }

        // transfer the modification
        mods.addAll(TransformationPipelineServices.cloneList(cons.getModifiers()));

        // transfer the parameters
        parameters.addAll(TransformationPipelineServices.cloneList(cons.getParameters()));

        // transfer constructor body
        BlockStmt origBody = cons.body();
        if (origBody != null) {
            for (Statement statement : origBody.getStatements()) {
                body.addStatement(statement.clone());
            }
        }

        if (outerVars != null && !outerVars.isEmpty()) {
            if (parameters.isEmpty()) {
                attachEmptyDefaultConstructor(cd);
            }

            for (var v : outerVars) {
                parameters.add(new Parameter(services.getType(v.getType()), v.getName()));
            }
        }

        if (implictParameter != null) {
            if (parameters.isEmpty()) {
                attachEmptyDefaultConstructor(cd);
            }
            parameters.add(0, implictParameter);
        }

        if (!cd.resolve().isJavaLangObject()) {
            // remember the original first statement
            Statement originalFirst =
                origBody != null && !origBody.getStatements().isEmpty() ? origBody.getStatement(0)
                        : null;


            final ClassOrInterfaceDeclaration innerSuperclass = innerSuperclass(cd);
            // call default constructor (super.$init())
            if (originalFirst == null || !originalFirst.isExplicitConstructorInvocationStmt()) {
                final NodeList<Expression> superArgs = new NodeList<>();
                if (innerSuperclass != null) {
                    superArgs.add(superEnclosingInstance(cd, innerSuperclass, etId));
                }
                body.addStatement(implictParameter != null ? 1 : 0,
                    new MethodCallExpr(new SuperExpr(), null,
                        PipelineConstants.CONSTRUCTOR_NORMALFORM_IDENTIFIER, superArgs));
                addInitializers(cd, body, implictParameter != null ? 1 : 0);
            } else {
                // the first statement has to be a this or super constructor call
                // this(...) => this.$init(...)
                // or super(...) => super.$init(...)

                // The problem, is that we have to known if there is an implicit
                // outer variable.

                var constructorCall = (ExplicitConstructorInvocationStmt) body
                        .getStatement(implictParameter != null ? 1 : 0);

                if (constructorCall.isThis()) {
                    // On this we now, that we have to sent the implicit outer this.

                    var types =
                        constructorCall
                                .getTypeArguments()
                                .map(TransformationPipelineServices::cloneList)
                                .orElse(new NodeList<>());

                    if (implictParameter != null) {
                        useEnclosingParameter(cd, constructorCall, etId);
                    }
                    final NodeList<Expression> params =
                        TransformationPipelineServices.cloneList(constructorCall.getArguments());
                    if (implictParameter != null)
                        params.add(0, implictParameter.getNameAsExpression());

                    var methodCall = new MethodCallExpr(new ThisExpr(),
                        types,
                        PipelineConstants.CONSTRUCTOR_NORMALFORM_IDENTIFIER,
                        params);
                    body.replace(constructorCall, new ExpressionStmt(methodCall));
                    if (implictParameter != null) {
                        // javac stores the enclosing instance only in the constructor that
                        // calls super(...)
                        body.getStatement(0).remove();
                    }
                } else {
                    final NodeList<Expression> args =
                        TransformationPipelineServices.cloneList(constructorCall.getArguments());
                    int superIndex = implictParameter != null ? 1 : 0;
                    if (innerSuperclass != null && constructorCall.getExpression().isPresent()) {
                        // o.super(...): o is evaluated and checked for null before the arguments
                        // (JLS 8.8.7.1). The read of $created performs the null check.
                        final var superOwner = (TypeDeclaration<?>) innerSuperclass
                                .getParentNode().orElseThrow();
                        final var local = new NameExpr("$superEnclosing");
                        body.addStatement(superIndex++, new ExpressionStmt(
                            new VariableDeclarationExpr(new VariableDeclarator(
                                services.getType(superOwner),
                                local.getNameAsString(),
                                constructorCall.getExpression().get().clone()))));
                        body.addStatement(superIndex++, new ExpressionStmt(
                            new VariableDeclarationExpr(new VariableDeclarator(
                                PrimitiveType.booleanType(), "$superEnclosingChecked",
                                new FieldAccessExpr(local.clone(),
                                    PipelineConstants.IMPLICIT_CREATED)))));
                        args.add(0, local.clone());
                    } else if (innerSuperclass != null) {
                        args.add(0, superEnclosingInstance(cd, innerSuperclass, etId));
                    }
                    var expr = new MethodCallExpr(new SuperExpr(),
                        null,
                        PipelineConstants.CONSTRUCTOR_NORMALFORM_IDENTIFIER,
                        args);
                    body.replace(constructorCall, new ExpressionStmt(expr));
                    addInitializers(cd, body, superIndex);
                }
            }

            if (outerVars != null) {
                for (var outerVar : outerVars) {
                    final var fieldAccessExpr = new FieldAccessExpr(new ThisExpr(),
                        outerVar.getName());
                    var assign = new AssignExpr(fieldAccessExpr, new NameExpr(outerVar.getName()),
                        AssignExpr.Operator.ASSIGN);
                    body.addStatement(1, assign);
                }
            }
        }
    }

    /**
     * adds the object initializers to the constructor body of the given class
     *
     * @param cd the class where the constructor is declared
     * @param body the body of the constructor to which to append the initializers
     * @param offset in case of an inner class the first statement is the initialisation
     *        of the outer this reference not an initializer
     */
    private void addInitializers(@NonNull ClassOrInterfaceDeclaration cd,
            BlockStmt body, int offset) {
        var initializers = services.getInitializers(cd);
        int i = offset + 1; // + 1 as initialisation happens after super(..) call
        for (Statement initializer : initializers) {
            body.addStatement(i++, initializer.clone());
        }
    }


    /**
     * Replaces the references to enclosing instances in the arguments of a call this(...) by
     * expressions on the parameter {@code $ENCLOSING_THIS}. The arguments are evaluated before the
     * delegated constructor stores the field {@code $enclosingThis} (JLS 8.8.7.1). A qualified
     * this {@code T.this}, and a field or method of an enclosing class {@code T} used without
     * qualifier, refer to the instance of {@code T} reached from the parameter. javac compiles
     * these references in the same way.
     *
     * @param cd the class whose constructor is transformed
     * @param call the call this(...)
     * @param etId the name of the parameter for the enclosing instance of {@code cd}
     */
    private void useEnclosingParameter(ClassOrInterfaceDeclaration cd,
            ExplicitConstructorInvocationStmt call, String etId) {
        final var self = cd.resolve();
        final List<Runnable> replacements = new ArrayList<>();
        for (Expression argument : call.getArguments()) {
            for (ThisExpr e : argument.findAll(ThisExpr.class)) {
                if (e.getTypeName().isPresent()) {
                    final var target = e.resolve().asReferenceType();
                    if (!target.getQualifiedName().equals(self.getQualifiedName())) {
                        replacements.add(() -> e.replace(enclosingInstance(cd, target, etId)));
                    }
                }
            }
            for (NameExpr e : argument.findAll(NameExpr.class)) {
                final var declaration = e.resolve();
                if (declaration.isField()
                        && !TransformationPipelineServices.isStatic(declaration.asField())) {
                    final var field = declaration.asField();
                    final var target = memberOwner(cd, field.accessSpecifier(),
                        field.declaringType().asReferenceType());
                    if (target != null) {
                        replacements.add(() -> e.replace(new FieldAccessExpr(
                            enclosingInstance(cd, target, etId), e.getNameAsString())));
                    }
                }
            }
            for (MethodCallExpr e : argument.findAll(MethodCallExpr.class)) {
                if (e.getScope().isEmpty()) {
                    final var method = e.resolve();
                    if (!method.isStatic()) {
                        final var target =
                            memberOwner(cd, method.accessSpecifier(), method.declaringType());
                        if (target != null) {
                            replacements
                                    .add(() -> e.setScope(enclosingInstance(cd, target, etId)));
                        }
                    }
                }
            }
        }
        replacements.forEach(Runnable::run);
    }

    /**
     * Returns the innermost class enclosing {@code cd} that has a member declared in
     * {@code owner} with the given access. Returns null if {@code cd} has the member itself.
     */
    private static @Nullable ResolvedReferenceTypeDeclaration memberOwner(
            ClassOrInterfaceDeclaration cd, AccessSpecifier access,
            ResolvedReferenceTypeDeclaration owner) {
        TypeDeclaration<?> current = cd;
        while (true) {
            final var type = current.resolve();
            if (TransformationPipelineServices.isMember(type, access, owner)) {
                return current == cd ? null : type;
            }
            if (!current.isNestedType()) {
                return null;
            }
            current = (TypeDeclaration<?>) current.getParentNode().orElseThrow();
        }
    }

    /**
     * Returns the expression for the instance of the enclosing class {@code target} reached from
     * the parameter for the enclosing instance of {@code cd}: {@code $ENCLOSING_THIS} for the
     * directly enclosing class, {@code $ENCLOSING_THIS.$enclosingThis} for the next one, and so
     * on.
     */
    private static Expression enclosingInstance(ClassOrInterfaceDeclaration cd,
            ResolvedReferenceTypeDeclaration target, String etId) {
        Expression result = new NameExpr(etId);
        var current = (TypeDeclaration<?>) cd.getParentNode().orElseThrow();
        while (!current.resolve().getQualifiedName().equals(target.getQualifiedName())) {
            result = new FieldAccessExpr(result, PipelineConstants.IMPLICIT_ENCLOSING_THIS);
            current = (TypeDeclaration<?>) current.getParentNode().orElseThrow();
        }
        return result;
    }

    /**
     * Returns the declaration of the superclass of a class if the superclass is an inner class.
     * An inner class is a nested class that is neither declared static nor a member of an
     * interface.
     *
     * @param cd a class
     * @return the declaration of the superclass, or null if it is no inner class
     */
    private @Nullable ClassOrInterfaceDeclaration innerSuperclass(ClassOrInterfaceDeclaration cd) {
        if (cd.getExtendedTypes().isEmpty()) {
            return null;
        }
        final var superType = cd.getExtendedTypes(0).resolve();
        if (!superType.isReferenceType()) {
            return null;
        }
        final var declaration = superType.asReferenceType().getTypeDeclaration()
                .flatMap(d -> d.toAst()).orElse(null);
        if (!(declaration instanceof ClassOrInterfaceDeclaration s) || s.isInterface()
                || !s.isNestedType() || s.isStatic()) {
            return null;
        }
        final var parent = s.getParentNode().orElseThrow();
        if (parent instanceof ClassOrInterfaceDeclaration p && p.isInterface()
                || parent instanceof AnnotationDeclaration) {
            return null;
        }
        return s;
    }

    /**
     * Returns the enclosing instance that a call super(...) without qualifier passes to the
     * constructor of an inner superclass (JLS 8.8.7.1). It is the n-th lexically enclosing
     * instance of the created object. The n-th lexically enclosing class of {@code cd} is the
     * innermost one that is a subclass of the class declaring the superclass. The expression is
     * {@code $ENCLOSING_THIS} for n = 1, {@code $ENCLOSING_THIS.$enclosingThis} for n = 2, and so
     * on.
     *
     * @param cd the class whose constructor is transformed
     * @param superclass the declaration of the inner superclass
     * @param etId the name of the parameter for the enclosing instance of {@code cd}
     * @return the expression for the enclosing instance
     */
    private Expression superEnclosingInstance(ClassOrInterfaceDeclaration cd,
            ClassOrInterfaceDeclaration superclass, String etId) {
        final var owner =
            ((TypeDeclaration<?>) superclass.getParentNode().orElseThrow()).resolve();
        Expression result = new NameExpr(etId);
        TypeDeclaration<?> current = cd;
        while (current.isNestedType() && !current.isStatic()) {
            final var enclosing = (TypeDeclaration<?>) current.getParentNode().orElseThrow();
            if (enclosing.resolve().canBeAssignedTo(owner)) {
                return result;
            }
            result = new FieldAccessExpr(result, PipelineConstants.IMPLICIT_ENCLOSING_THIS);
            current = enclosing;
        }
        throw reportError(cd, "No enclosing instance of type %s is in scope for the superclass "
            + "constructor call of %s", owner.getQualifiedName(), cd.getNameAsString());
    }

    private Optional<ClassOrInterfaceDeclaration> getEnclosingClass(
            ClassOrInterfaceDeclaration cd) {
        if (cd.isNestedType()) {
            return cd.getParentNode().map(ClassOrInterfaceDeclaration.class::cast);
        }
        return Optional.empty();
    }

    @Nullable
    private ConstructorDeclaration attachConstructorDecl(TypeDeclaration<?> td) {
        if (td.getParentNode().get() instanceof ObjectCreationExpr) {
            var n = (ObjectCreationExpr) td.getParentNode().get();
            final var args = n.getArguments();
            if (args == null || args.size() == 0)
                return null;

            var type = n.getType().resolve();
            ConstructorDeclaration constructorDecl =
                (ConstructorDeclaration) n.resolve().toAst().get();
            constructorDecl = constructorDecl.clone();

            final NodeList<Expression> cargs =
                new NodeList<>(args.stream().map(Expression::clone).collect(Collectors.toList()));
            var sr = new MethodCallExpr(null, new NodeList<>(), new SimpleName("super"), cargs);
            constructorDecl.setBody(new BlockStmt(new NodeList<>(new ExpressionStmt(sr))));
            td.addMember(constructorDecl);
            return constructorDecl;
        }
        return null;
    }

    /**
     * entry method for the constructor normalform builder
     *
     * @param td
     *        the TypeDeclaration
     */
    public void apply(TypeDeclaration<?> td) {
        if (td instanceof ClassOrInterfaceDeclaration) {
            var cd = (ClassOrInterfaceDeclaration) td;
            if (cd.isInterface()) {
                return;
            }
            var constructors = new ArrayList<>(td.getConstructors());
            ConstructorDeclaration anonConstr = null;
            if (cd.getName() == null) {
                anonConstr = attachConstructorDecl(td);
            }
            if (anonConstr != null)
                constructors.add(anonConstr);

            if (constructors.isEmpty()) {
                final ConstructorDeclaration defaultConstructor = attachEmptyDefaultConstructor(cd);
                constructors.add(defaultConstructor);
            }

            for (ConstructorDeclaration constructor : constructors) {
                normalform(cd, constructor);
            }
        }
    }
}
