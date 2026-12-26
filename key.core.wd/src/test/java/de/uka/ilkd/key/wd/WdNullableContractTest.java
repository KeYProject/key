/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.wd;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.LinkedHashMap;
import java.util.Map;
import java.util.Objects;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.declaration.ModifierKind;
import de.uka.ilkd.key.java.ast.reference.TypeRef;
import de.uka.ilkd.key.ldt.HeapLDT;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.logic.op.LocationVariable;
import de.uka.ilkd.key.speclang.ClassInvariant;
import de.uka.ilkd.key.speclang.ClassInvariantImpl;
import de.uka.ilkd.key.speclang.Contract;
import de.uka.ilkd.key.speclang.DependencyContract;
import de.uka.ilkd.key.speclang.DependencyContractImpl;
import de.uka.ilkd.key.speclang.FunctionalOperationContract;
import de.uka.ilkd.key.wd.po.WellDefinednessPO;

import org.key_project.util.collection.ImmutableList;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import static org.assertj.core.api.Assertions.assertThat;
import static org.assertj.core.api.Assertions.assertThatCode;

/**
 * Regression tests for nullable well-definedness contracts: a contract without a measured-by
 * clause, combining checks where the other check has no axiom, and class invariant inheritance
 * when a subtype already has a static well-definedness check.
 */
class WdNullableContractTest {

    @Test
    void wellDefinednessPoWithoutMeasuredByReturnsNull(@TempDir Path dir) throws Exception {
        Path file = dir.resolve("NoMeasuredBy.java");
        Files.writeString(file, """
                public class NoMeasuredBy {
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {}
                }
                """);

        try (KeYEnvironment<?> env = KeYEnvironment.load(file)) {
            Services services = env.getServices();
            Contract contract = env.getProofContracts().stream()
                    .filter(FunctionalOperationContract.class::isInstance)
                    .filter(c -> {
                        if (!(c.getTarget() instanceof IProgramMethod pm)) {
                            return false;
                        }
                        var declaration = pm.getMethodDeclaration();
                        return declaration != null && declaration.getName().equals("m");
                    })
                    .findFirst()
                    .orElseThrow(() -> new AssertionError("no method contract for m"));
            MethodWellDefinedness wdContract =
                new MethodWellDefinedness((FunctionalOperationContract) contract, services);
            WellDefinednessPO po = new WellDefinednessPO(env.getInitConfig(), wdContract);
            po.readProblem();

            assertThat(po.getMbyAtPre()).isNull();
        }
    }

    @Test
    void combineWithAbsentAxiomIsNoOp(@TempDir Path dir) throws Exception {
        Path file = dir.resolve("DependencyTarget.java");
        Files.writeString(file, """
                public class DependencyTarget {
                    public int value() {
                        return 0;
                    }
                }
                """);

        try (KeYEnvironment<?> env = KeYEnvironment.load(file)) {
            Services services = env.getServices();
            KeYJavaType kjt = Objects.requireNonNull(
                env.getJavaInfo().getTypeByClassName("DependencyTarget"),
                "no type DependencyTarget");
            IProgramMethod method = env.getJavaInfo().getAllProgramMethods(kjt).stream()
                    .filter(pm -> {
                        var declaration = pm.getMethodDeclaration();
                        return declaration != null && declaration.getName().equals("value");
                    })
                    .findFirst()
                    .orElseThrow(() -> new AssertionError("no method value"));
            HeapLDT heapLDT = Objects.requireNonNull(
                services.getTypeConverter().getHeapLDT(), "no heap LDT");
            LocationVariable heap = heapLDT.getHeap();
            Map<LocationVariable, JTerm> pres = new LinkedHashMap<>();
            pres.put(heap, services.getTermBuilder().tt());
            Map<LocationVariable, JTerm> deps = new LinkedHashMap<>();
            deps.put(heap, services.getTermBuilder().allLocs());
            LocationVariable self =
                services.getTermBuilder().selfVar(new TypeRef(kjt), true);
            DependencyContract contract = new DependencyContractImpl("JML model field", null,
                kjt, method, kjt, pres, null, deps, self, ImmutableList.nil(), null,
                services.getTermBuilder().tt(), 1);

            MethodWellDefinedness oldCheck = new MethodWellDefinedness(contract, services);
            MethodWellDefinedness newCheck = new MethodWellDefinedness(contract, services);
            assertThat(oldCheck.getGlobalDefs()).isNotNull();
            assertThat(oldCheck.getAxiom()).isNull();

            MethodWellDefinedness combined = newCheck.combine(oldCheck, services);

            assertThat(combined.getAxiom()).isNull();
        }
    }

    @Test
    void inheritedInstanceInvariantSkipsStaticSubtypeCheck(@TempDir Path dir) throws Exception {
        Files.writeString(dir.resolve("BaseInvariant.java"), """
                public class BaseInvariant {
                    public int x;
                }
                """);
        Files.writeString(dir.resolve("SubInvariant.java"), """
                public class SubInvariant extends BaseInvariant {
                }
                """);

        try (KeYEnvironment<?> env =
            KeYEnvironment.load(WdProfile.INSTANCE, dir, null, null, null, false)) {
            Services services = env.getServices();
            KeYJavaType base = Objects.requireNonNull(
                env.getJavaInfo().getTypeByClassName("BaseInvariant"),
                "no type BaseInvariant");
            KeYJavaType sub = Objects.requireNonNull(
                env.getJavaInfo().getTypeByClassName("SubInvariant"),
                "no type SubInvariant");
            JTerm trueTerm = services.getTermBuilder().tt();
            SpecificationRepositoryWD repository =
                (SpecificationRepositoryWD) env.getSpecificationRepository();

            ClassInvariant staticSubInvariant = new ClassInvariantImpl("staticSubInvariant",
                "staticSubInvariant", sub, ModifierKind.PUBLIC, trueTerm, null);
            repository.addClassInvariant(staticSubInvariant);

            LocationVariable baseSelf =
                services.getTermBuilder().selfVar(new TypeRef(base), true);
            ClassInvariant baseInstanceInvariant = new ClassInvariantImpl("baseInstanceInvariant",
                "baseInstanceInvariant", base, ModifierKind.PUBLIC, trueTerm, baseSelf);

            assertThatCode(() -> repository.addClassInvariant(baseInstanceInvariant))
                    .doesNotThrowAnyException();
        }
    }
}
