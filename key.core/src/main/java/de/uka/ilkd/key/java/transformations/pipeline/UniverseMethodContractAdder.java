/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.transformations.pipeline;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Set;

import de.uka.ilkd.key.java.loader.JmlDataKeys;
import de.uka.ilkd.key.speclang.njml.JmlFacade;

import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.body.ConstructorDeclaration;
import com.github.javaparser.ast.body.MethodDeclaration;
import com.github.javaparser.ast.body.Parameter;
import com.github.javaparser.ast.expr.AnnotationExpr;
import com.github.javaparser.ast.jml.NodeWithContracts;
import com.github.javaparser.ast.jml.body.JmlMethodDeclaration;
import com.github.javaparser.ast.jml.clauses.JmlClause;
import com.github.javaparser.ast.jml.clauses.JmlContract;
import com.github.javaparser.ast.type.Type;
import org.jspecify.annotations.NonNull;

/**
 * This transformation reads the ownership annotations on methods,
 * method arguments and return types and adds clauses to the
 * method contract that correspond to them.
 *
 * @author Daniel Grévent
 */
public class UniverseMethodContractAdder extends JavaTransformerAbstract {
    public final static String[] OWNERSHIP = new String[] { "Rep", "Peer", "Dom" };
    public final static String[] REPONLY = new String[] { "RepOnly" };

    public UniverseMethodContractAdder(@NonNull TransformationPipelineServices services) {
        super(services);
    }

    @Override
    public void apply(CompilationUnit cu) {
        cu.walk(it -> {
            if (!(it instanceof MethodDeclaration ||
                    it instanceof ConstructorDeclaration))
                return;

            Type returnT = null;
            boolean isRepOnly = false;
            NodeList<Parameter> params = null;

            if (it instanceof MethodDeclaration meth) {
                returnT = meth.getType();
                if (returnT.isVoidType())
                    returnT = null;

                isRepOnly = filterAnnots(meth.getAnnotations(), REPONLY) != null;
                params = meth.getParameters();
            }

            if (it instanceof ConstructorDeclaration cons) {
                isRepOnly = filterAnnots(cons.getAnnotations(), REPONLY) != null;
                params = cons.getParameters();
            }

            AnnotationExpr returnAnnot = returnT != null
                    ? filterAnnots(returnT.getAnnotations(), OWNERSHIP)
                    : null;

            for (JmlContract contract : contractsOf(it)) {
                if (isRepOnly) {
                    // for RepOnly methods we know that they can only access the `repfp`
                    // of the corresponding object. Therefore the complement of the `repfp`
                    // can never be assigned. It is therefore added as `assignable_free`.
                    // The semantics of assignable_free are described further here:
                    // https://github.com/KeYProject/key/pull/3188.
                    contract.getClauses().add(JmlFacade.parseClause(
                        "assignable_free \\set_minus(\\dl_allLocs(), \\dl_repfp(this));")
                            .clone());
                }

                if (returnAnnot != null) {
                    contract.getClauses().add(
                        getOwnershipClause("ensures_free", "\\result", returnAnnot));
                }

                for (Parameter param : params) {
                    AnnotationExpr annot = filterAnnots(param.type().annotations(), OWNERSHIP);
                    if (annot == null)
                        continue;

                    contract.getClauses().add(getOwnershipClause("requires_free",
                        param.getNameAsString(), annot));
                }
            }
        });
    }

    private static List<JmlContract> contractsOf(Node method) {
        Set<JmlContract> result = new LinkedHashSet<>();
        if (method instanceof NodeWithContracts<?> carrier) {
            result.addAll(carrier.getContracts());
        }
        if (method.containsData(JmlDataKeys.KEY_JML_WRAPPER)) {
            Object wrapper = method.getData(JmlDataKeys.KEY_JML_WRAPPER);
            if (wrapper instanceof JmlMethodDeclaration jmlMethod) {
                jmlMethod.getContract().ifPresent(result::add);
            }
        }
        return new ArrayList<>(result);
    }

    private static JmlClause getOwnershipClause(String clauseKind, String varName,
            AnnotationExpr annot) {
        String fstring = switch (annot.getNameAsString()) {
            case "Rep" -> "%1$s != null ==> this == \\dl_owner(%1$s)";
            case "Peer" -> "%1$s != null ==> \\dl_owner(this) == \\dl_owner(%1$s)";
            case "Dom" -> "%1$s != null ==> \\dl_dominates(this, %1$s)";
            default -> null;
        };

        assert fstring != null : "only the annotations Rep, Peer or Dom have an ownership context!";
        String expr = String.format(fstring, varName);
        return JmlFacade.parseClause(clauseKind + " (" + expr + ");");
    }

    private static AnnotationExpr filterAnnots(NodeList<AnnotationExpr> annots, String[] allowed) {
        if (annots == null)
            return null;

        return annots.stream()
                .filter(annot -> Arrays.stream(allowed)
                        .anyMatch(val -> annot.getName().toString().equals(val)))
                .findFirst()
                .orElse(null);
    }
}
