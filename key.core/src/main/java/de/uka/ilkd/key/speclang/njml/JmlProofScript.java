/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.njml;

import java.util.ArrayList;
import java.util.List;

import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.reference.TypeRef;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.op.LocationVariable;

import org.key_project.util.collection.ImmutableList;

import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.expr.Expression;
import com.github.javaparser.ast.jml.proof.JmlProofArg;
import com.github.javaparser.ast.jml.proof.JmlProofCaseStmt;
import com.github.javaparser.ast.jml.proof.JmlProofCmdStmt;
import com.github.javaparser.ast.jml.proof.JmlProofObtainStmt;
import com.github.javaparser.ast.jml.proof.JmlProofStmt;
import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.Nullable;

/**
 * An assertion proof script attached to a JML assert statement.
 */
public final class JmlProofScript {
    private final NodeList<JmlProofStmt> statements;
    private @Nullable ImmutableList<LocationVariable> obtainedProgramVars;
    private @Nullable ImmutableList<Expression> collectedTerms;

    /**
     * Creates a proof script for the given statements.
     *
     * @param statements the proof statements
     */
    public JmlProofScript(NodeList<JmlProofStmt> statements) {
        this.statements = statements;
    }

    /**
     * Returns a proof script for the given statements, or {@code null} if there are none.
     *
     * @param statements the proof statements
     * @return the proof script or {@code null}
     */
    public static @Nullable JmlProofScript fromScript(@Nullable NodeList<JmlProofStmt> statements) {
        if (statements == null || statements.isEmpty()) {
            return null;
        }
        return new JmlProofScript(statements);
    }

    /**
     * Returns the proof statements.
     *
     * @return the statements
     */
    public NodeList<JmlProofStmt> getStatements() {
        return statements;
    }

    private void collectObtained(JmlIO io, JmlProofStmt stmt, List<LocationVariable> collected) {
        if (stmt instanceof JmlProofObtainStmt obtain) {
            KeYJavaType type = io.translateType(new JmlAst(obtain.getType()));
            ProgramElementName name = new ProgramElementName(obtain.getVar().getIdentifier());
            collected.add(new LocationVariable(name, new TypeRef(type), true));
            for (JmlProofStmt suffix : obtain.getSuffix()) {
                collectObtained(io, suffix, collected);
            }
        } else if (stmt instanceof JmlProofCmdStmt cmd) {
            for (JmlProofStmt suffix : cmd.getSuffix()) {
                collectObtained(io, suffix, collected);
            }
        } else if (stmt instanceof JmlProofCaseStmt proofCase) {
            for (JmlProofStmt child : proofCase.getCommands()) {
                collectObtained(io, child, collected);
            }
        }
    }

    /**
     * Returns the local variables obtained by this proof script.
     *
     * @param io the JML translator
     * @return the obtained variables
     */
    public ImmutableList<LocationVariable> getObtainedProgramVars(JmlIO io) {
        if (obtainedProgramVars == null) {
            ImmutableList<LocationVariable> result = ImmutableList.of();
            List<LocationVariable> collected = new ArrayList<>();
            for (JmlProofStmt stmt : statements) {
                collectObtained(io, stmt, collected);
            }
            for (LocationVariable v : collected) {
                result = result.prepend(v);
            }
            obtainedProgramVars = result;
        }
        return obtainedProgramVars;
    }

    /**
     * Collects all expressions occurring in this proof script.
     *
     * @return the expressions
     */
    public @NonNull ImmutableList<Expression> collectTerms() {
        if (collectedTerms == null) {
            ImmutableList<Expression> result = ImmutableList.of();
            for (JmlProofStmt stmt : statements) {
                result = collectTermsInto(stmt, result);
            }
            collectedTerms = result;
        }
        return collectedTerms;
    }

    private ImmutableList<Expression> collectTermsInto(JmlProofStmt stmt,
            ImmutableList<Expression> acc) {
        if (stmt instanceof JmlProofObtainStmt obtain) {
            if (obtain.getValue().isPresent()) {
                acc = acc.append(obtain.getValue().get());
            }
            for (JmlProofStmt suffix : obtain.getSuffix()) {
                acc = collectTermsInto(suffix, acc);
            }
        } else if (stmt instanceof JmlProofCmdStmt cmd) {
            for (JmlProofArg arg : cmd.getArgs()) {
                acc = acc.append(arg.getExpr());
            }
            for (JmlProofStmt suffix : cmd.getSuffix()) {
                acc = collectTermsInto(suffix, acc);
            }
        } else if (stmt instanceof JmlProofCaseStmt proofCase) {
            for (JmlProofStmt child : proofCase.getCommands()) {
                acc = collectTermsInto(child, acc);
            }
        }
        return acc;
    }
}
