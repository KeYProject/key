/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.informationflow.po.snippet;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Objects;

import de.uka.ilkd.key.control.DefaultUserInterfaceControl;
import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.informationflow.ProofObligationVars;
import de.uka.ilkd.key.informationflow.proof.init.StateVars;
import de.uka.ilkd.key.informationflow.rule.tacletbuilder.InfFlowBlockContractTacletBuilder;
import de.uka.ilkd.key.java.JavaInfo;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.StatementBlock;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.reference.ExecutionContext;
import de.uka.ilkd.key.java.ast.statement.LoopStatement;
import de.uka.ilkd.key.java.visitor.JavaASTCollector;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.logic.op.LocationVariable;
import de.uka.ilkd.key.speclang.BlockContract;
import de.uka.ilkd.key.speclang.LoopSpecification;

import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableSet;

import org.jspecify.annotations.Nullable;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.fail;

/**
 * Regression tests for frame-less information-flow proof obligations. Extraction of the
 * execution context yields {@code null} for frame-less modalities; snippet construction must
 * accept that instead of failing with a null-pointer exception.
 */
@SuppressWarnings("initialization.field.uninitialized")
class InfFlowNullContextTest {

    private static final String SOURCE = """
            package p;

            public class A {
                public int low;

                //@ determines low \\by \\itself;
                public void block() {
                    //@ normal_behavior
                    //@ assignable low;
                    //@ determines low \\by \\itself;
                    { low++; }
                }

                //@ determines low \\by \\itself;
                public void loop() {
                    int i = 0;
                    //@ loop_invariant i >= 0;
                    //@ assignable low, i;
                    //@ determines low, i \\by \\itself;
                    //@ decreases 10 - i;
                    while (i < 10) {
                        low++;
                        i++;
                    }
                }
            }
            """;

    @TempDir
    Path folder;

    @Test
    void blockExecutionSnippetAcceptsNullExecutionContext() throws Exception {
        try (FtFixture fixture = FtFixture.create(folder)) {
            BlockContract contract = fixture.blockContract();
            BasicSnippetData data = new BasicSnippetData(contract, fixture.nullContext(),
                fixture.services());

            JTerm term = snippetFactory(data, fixture.services())
                    .create(BasicPOSnippetFactory.Snippet.BLOCK_EXEC);

            assertNotNull(term, "the block execution snippet must build a proof-obligation term");
        }
    }

    @Test
    void loopExecutionSnippetAcceptsNullExecutionContext() throws Exception {
        try (FtFixture fixture = FtFixture.create(folder)) {
            LoopSpecification invariant = fixture.loopInvariant();
            Services services = fixture.services();
            JTerm guardTerm = fixture.guardTerm();
            BasicSnippetData data =
                new BasicSnippetData(invariant, fixture.nullContext(), guardTerm, services);

            JTerm term = snippetFactory(data, services)
                    .create(BasicPOSnippetFactory.Snippet.LOOP_EXEC);

            assertNotNull(term, "the loop execution snippet must build a proof-obligation term");
        }
    }

    @Test
    void blockContractTacletBuilderAcceptsNullExecutionContext() throws Exception {
        try (FtFixture fixture = FtFixture.create(folder)) {
            BlockContract contract = fixture.blockContract();
            Services services = fixture.services();
            BasicSnippetData data =
                new BasicSnippetData(contract, fixture.nullContext(), services);
            InfFlowBlockContractTacletBuilder builder =
                new InfFlowBlockContractTacletBuilder(services);
            builder.setContract(contract);
            builder.setExecutionContext(fixture.nullContext());
            builder.setContextUpdate();
            builder.setProofObligationVars(proofObligationVars(data, services));

            JTerm term = builder.buildContractApplPredTerm();

            assertNotNull(term,
                "the block contract taclet builder must accept a null execution context");
        }
    }

    private static ProofObligationVars proofObligationVars(BasicSnippetData data,
            Services services) {
        StateVars pre = data.origVars;
        StateVars post = new StateVars(pre, "_Post", services);
        return new ProofObligationVars(pre, post, services);
    }

    private static BasicPOSnippetFactory snippetFactory(BasicSnippetData data, Services services) {
        return POSnippetFactory.getBasicFactory(data, proofObligationVars(data, services));
    }

    private static final class FtFixture implements AutoCloseable {
        private final KeYEnvironment<DefaultUserInterfaceControl> environment;
        private final Services services;
        private final IProgramMethod blockMethod;
        private final IProgramMethod loopMethod;

        private FtFixture(KeYEnvironment<DefaultUserInterfaceControl> environment,
                Services services, IProgramMethod blockMethod, IProgramMethod loopMethod) {
            this.environment = environment;
            this.services = services;
            this.blockMethod = blockMethod;
            this.loopMethod = loopMethod;
        }

        static FtFixture create(Path folder) throws Exception {
            Files.createDirectories(folder.resolve("src/p"));
            Files.writeString(folder.resolve("src/p/A.java"), SOURCE);
            Files.writeString(folder.resolve("problem.key"),
                "\\profile \"java-infflow\";\n\\javaSource \"src\";\n\\problem { true }\n");
            KeYEnvironment<DefaultUserInterfaceControl> env =
                KeYEnvironment.load(folder.resolve("problem.key"), null, null, null);
            try {
                Services services = env.getServices();
                JavaInfo javaInfo = services.getJavaInfo();
                KeYJavaType type = Objects.requireNonNull(javaInfo.getKeYJavaType("p.A"),
                    "class p.A");
                IProgramMethod block = Objects.requireNonNull(
                    javaInfo.getProgramMethod(type, "block", ImmutableList.nil(), type),
                    "method block");
                IProgramMethod loop = Objects.requireNonNull(
                    javaInfo.getProgramMethod(type, "loop", ImmutableList.nil(), type),
                    "method loop");
                return new FtFixture(env, services, block, loop);
            } catch (RuntimeException e) {
                env.dispose();
                throw e;
            }
        }

        Services services() {
            return services;
        }

        /**
         * Returns an absent execution context, matching the extraction result for frame-less
         * modalities.
         */
        @Nullable
        ExecutionContext nullContext() {
            return null;
        }

        BlockContract blockContract() {
            StatementBlock body = Objects.requireNonNull(blockMethod.getBody(), "block body");
            JavaASTCollector collector = new JavaASTCollector(body, StatementBlock.class);
            collector.start();
            for (ProgramElement element : collector.getNodes()) {
                ImmutableSet<BlockContract> contracts = services.getSpecificationRepository()
                        .getBlockContracts((StatementBlock) element);
                if (!contracts.isEmpty()) {
                    return contracts.iterator().next();
                }
            }
            return fail("no block contract found in p.A::block");
        }

        LoopSpecification loopInvariant() {
            StatementBlock body = Objects.requireNonNull(loopMethod.getBody(), "loop body");
            JavaASTCollector collector = new JavaASTCollector(body, LoopStatement.class);
            collector.start();
            for (ProgramElement element : collector.getNodes()) {
                LoopSpecification invariant = services.getSpecificationRepository()
                        .getLoopSpec((LoopStatement) element);
                if (invariant != null) {
                    return invariant;
                }
            }
            return fail("no loop invariant found in p.A::loop");
        }

        JTerm guardTerm() {
            JavaInfo javaInfo = services.getJavaInfo();
            KeYJavaType booleanType = Objects.requireNonNull(
                javaInfo.getPrimitiveKeYJavaType("boolean"), "boolean type");
            LocationVariable guard = new LocationVariable(new ProgramElementName("guard"),
                javaInfo.createTypeReference(booleanType));
            services.getNamespaces().programVariables().addSafely(guard);
            return services.getTermBuilder().var(guard);
        }

        @Override
        public void close() {
            environment.dispose();
        }
    }
}
