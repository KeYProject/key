/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.jml;

import java.nio.file.Path;
import java.util.Iterator;

import de.uka.ilkd.key.control.DefaultUserInterfaceControl;
import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.java.JavaTools;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.statement.JmlAssert;
import de.uka.ilkd.key.ldt.HeapLDT;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.logic.op.UpdateApplication;
import de.uka.ilkd.key.proof.Node;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.init.ContractPO;
import de.uka.ilkd.key.proof.mgt.SpecificationRepository.JmlStatementSpec;
import de.uka.ilkd.key.rule.JmlAssertBuiltInRuleApp;
import de.uka.ilkd.key.speclang.Contract;
import de.uka.ilkd.key.util.ProofStarter;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Reproducer for issue #3799: in a constructor, a JML assertion that reads a final field must be
 * translated to a heap select. The final field is not yet frozen while the constructor runs, so
 * encoding the read as {@code final(self, A::o)} talks about a different value than the one
 * assigned in the constructor.
 */
class Issue3799Test {

    @Test
    void finalFieldReadInConstructorAssertUsesHeapSelect() throws Exception {
        Path problem = Path.of(
            Issue3799Test.class.getResource("/testcase/issues/3799/problem.key").toURI());
        try (KeYEnvironment<DefaultUserInterfaceControl> env =
            KeYEnvironment.load(problem, null, null, null)) {
            KeYJavaType type = env.getJavaInfo().getTypeByClassName("A");
            Contract constructorContract = env.getSpecificationRepository().getAllContracts()
                    .stream()
                    .filter(c -> c.getTarget() instanceof IProgramMethod pm
                            && pm.isConstructor() && pm.getContainerType().equals(type))
                    .findFirst().orElseThrow(
                        () -> new AssertionError("no constructor contract for A"));
            ContractPO po = constructorContract.createProofObl(env.getInitConfig());
            Proof proof = env.createProof(po);

            ProofStarter starter = new ProofStarter(false);
            starter.setMaxRuleApplications(10000);
            starter.init(proof);
            starter.start();

            JmlAssert assertion = null;
            for (Iterator<Node> it = proof.root().subtreeIterator(); it.hasNext();) {
                Node node = it.next();
                if (node.getAppliedRuleApp() instanceof JmlAssertBuiltInRuleApp app) {
                    JTerm formula = (JTerm) app.posInOccurrence().subTerm();
                    JTerm target = formula.op() instanceof UpdateApplication
                            ? UpdateApplication.getTarget(formula)
                            : formula;
                    assertion = (JmlAssert) JavaTools.getActiveStatement(target.javaBlock());
                }
            }
            assertNotNull(assertion, "automatic proving should reach the JML assert");

            JmlStatementSpec spec =
                env.getSpecificationRepository().getStatementSpec(assertion);
            assertNotNull(spec, "the JML assert should have been translated");
            JTerm condition = spec.term(JmlAssert.INDEX_CONDITION);

            HeapLDT heapLdt = env.getServices().getTypeConverter().getHeapLDT();
            assertFalse(containsOperator(condition, heapLdt, true),
                "the final field read in the constructor must not use the final operator, but got: "
                    + condition);
            assertTrue(containsOperator(condition, heapLdt, false),
                "expected a heap select for the final field read, but got: " + condition);
        }
    }

    private static boolean containsOperator(JTerm term, HeapLDT heapLdt, boolean finalOp) {
        boolean matches = finalOp ? heapLdt.isFinalOp(term.op()) : heapLdt.isSelectOp(term.op());
        if (matches) {
            return true;
        }
        for (JTerm sub : term.subs()) {
            if (containsOperator(sub, heapLdt, finalOp)) {
                return true;
            }
        }
        return false;
    }
}
