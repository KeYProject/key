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
import java.util.Optional;
import java.util.stream.Collectors;

import com.github.javaparser.ast.Modifier;
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.body.*;
import com.github.javaparser.ast.expr.*;
import com.github.javaparser.ast.stmt.BlockStmt;
import com.github.javaparser.ast.stmt.ExplicitConstructorInvocationStmt;
import com.github.javaparser.ast.stmt.ExpressionStmt;
import com.github.javaparser.ast.stmt.Statement;
import com.github.javaparser.ast.type.ClassOrInterfaceType;
import com.github.javaparser.ast.type.VoidType;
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


            // call default constructor (super.$init())
            if (originalFirst == null || !originalFirst.isExplicitConstructorInvocationStmt()) {
                body.addStatement(implictParameter != null ? 1 : 0,
                    new MethodCallExpr(new SuperExpr(),
                        PipelineConstants.CONSTRUCTOR_NORMALFORM_IDENTIFIER));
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
                    NodeList<Expression> args = constructorCall.getArguments();
                    /*
                     * if (constructorCall.getExpression().isPresent()) {
                     * if (args == null) args = new NodeList<>();
                     * args.add((constructorCall.getExpression().get()));
                     * } else if (!cd.resolve().getAllAncestors().isEmpty()) {
                     * if (args == null) args = new NodeList<>();
                     * args.add(new NameExpr(etId));
                     * }
                     */
                    // TODO weigl: detect whether super is also an inner class. This class has to be
                    // an inner class
                    // of the same outer class (JLS). If so, add $ENCLOSING_THIS to the parameters
                    // else not!

                    // var container = type.containerType();//?
                    var expr = new MethodCallExpr(new SuperExpr(),
                        null,
                        PipelineConstants.CONSTRUCTOR_NORMALFORM_IDENTIFIER,
                        args);
                    body.replace(constructorCall, new ExpressionStmt(expr));
                    addInitializers(cd, body, implictParameter != null ? 1 : 0);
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
