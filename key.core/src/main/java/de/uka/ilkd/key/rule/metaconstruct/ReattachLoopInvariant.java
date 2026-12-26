/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.metaconstruct;

import java.util.Objects;

import de.uka.ilkd.key.java.JavaTools;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.Statement;
import de.uka.ilkd.key.java.ast.StatementBlock;
import de.uka.ilkd.key.java.ast.statement.LoopStatement;
import de.uka.ilkd.key.java.ast.statement.While;
import de.uka.ilkd.key.logic.JavaBlock;
import de.uka.ilkd.key.rule.inst.ContextStatementBlockInstantiation;
import de.uka.ilkd.key.rule.inst.SVInstantiations;
import de.uka.ilkd.key.speclang.LoopSpecification;

import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;

/**
 * Construct for re-attaching a loop invariant that otherwise would get lost after a transformation,
 * for instance, the loop scope-based unwinding rule. Copied from the 2015 TimSort tweaks branch (by
 * DS), original work by Richard. Changed extraction of active statement to also work with labeled
 * loops.
 *
 * @author Richard Bubel
 */
@TransformerMeta(name = "#reattachLoopInvariant")
@NullMarked
public class ReattachLoopInvariant extends ProgramTransformer {
    public ReattachLoopInvariant(LoopStatement ls) {
        super("#reattachLoopInvariant", ls);
    }

    @Override
    public ProgramElement[] transform(ProgramElement pe, Services services,
            SVInstantiations svInst) {
        final ContextStatementBlockInstantiation contextInstantiation =
            Objects.requireNonNull(svInst.getContextInstantiation(),
                "no context instantiation");
        final ProgramElement context = contextInstantiation.program();

        if (context != null) {
            final Statement activeStmt =
                (Statement) JavaTools.getActiveStatement(JavaBlock.createJavaBlock(
                    (StatementBlock) svInst.getContextInstantiation().program()));
            assert activeStmt instanceof LoopStatement;

            final LoopStatement loop = (LoopStatement) activeStmt;

            LoopSpecification li = services.getSpecificationRepository().getLoopSpec(loop);

            if (li != null) {
                li = li.setLoop((While) pe);
                services.getSpecificationRepository().addLoopInvariant(li);
            }
        }

        return new ProgramElement[] { pe };
    }

    @Override
    public ImmutableList<ProgramElement> getArguments() {
        return ImmutableList.of(body());
    }
}
