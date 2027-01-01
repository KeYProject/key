/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.wd;

import java.util.Objects;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.op.IObserverFunction;
import de.uka.ilkd.key.logic.op.ProgramVariable;
import de.uka.ilkd.key.speclang.*;

import org.key_project.util.collection.*;

import org.jspecify.annotations.NullMarked;

/**
 * Profile hooks for well-definedness checks. The checks are contracts attached to the same Java
 * AST declarations as the contracts they are derived from; this class only creates, combines and
 * filters them.
 */
@NullMarked
public final class WellDefinednessContractSupport {

    private WellDefinednessContractSupport() {
    }

    private static void attachWdCheck(Services services, WellDefinednessCheck check) {
        if (!WellDefinednessCheck.isOn(services)) {
            return;
        }
        services.getJavaInfo().attachContractDirect(check, check.getKJT(), check.getTarget());
    }

    /**
     * Called after a contract has been attached to its Java AST declaration. Creates and attaches
     * the well-definedness checks derived from the contract.
     */
    public static void contractRegistered(Services services, Contract contract,
            Pair<KeYJavaType, IObserverFunction> targetPair) {
        if (!WellDefinednessCheck.isOn(services) && contract instanceof WellDefinednessCheck) {
            return;
        }

        final KeYJavaType targetKJT = targetPair.first;
        final IObserverFunction targetMethod = targetPair.second;

        if (contract instanceof FunctionalOperationContract) {
            final MethodWellDefinedness mwd =
                new MethodWellDefinedness((FunctionalOperationContract) contract, services);
            attachWdCheck(services, mwd);
        } else if (contract instanceof DependencyContract
                && contract.getOrigVars().atPres.isEmpty()
                && Objects.equals(targetMethod.getContainerType(),
                    services.getJavaInfo().getJavaLangObject())) {
            final JTerm deps =
                contract.getAccessible(services.getTypeConverter().getHeapLDT().getHeap());
            final JTerm mby = contract.getMby();
            final String invName = "JML model class invariant in " + targetKJT.getName();
            final ClassInvariant inv = new ClassInvariantImpl(invName, invName, targetKJT,
                contract.getVisibility(), services.getTermBuilder().tt(),
                contract.getOrigVars().self);
            ClassWellDefinedness cwd =
                new ClassWellDefinedness(inv, targetMethod, deps, mby, services);
            final ImmutableSet<ClassWellDefinedness> cwds = getWdClassChecks(services, targetKJT);
            if (!cwds.isEmpty()) {
                assert cwds.size() == 1;
                final ClassWellDefinedness oldCwd = cwds.iterator().next();
                services.getJavaInfo().detachContractDirect(oldCwd);
                oldCwd.addInv(cwd.getInvariant().getInv(oldCwd.getOrigVars().self, services));
                cwd = oldCwd.combine(cwd, services);
            }
            attachWdCheck(services, cwd);
        } else if (contract instanceof DependencyContract
                && contract.getOrigVars().atPres.isEmpty()) {
            MethodWellDefinedness mwd =
                new MethodWellDefinedness((DependencyContract) contract, services);
            final ImmutableSet<MethodWellDefinedness> mwds =
                getWdMethodChecks(services, targetKJT, targetMethod);
            if (!mwds.isEmpty()) {
                assert mwds.size() == 1;
                final MethodWellDefinedness oldMwd = mwds.iterator().next();
                services.getJavaInfo().detachContractDirect(oldMwd);
                mwd = mwd.combine(oldMwd, services);
            }
            attachWdCheck(services, mwd);
        }
    }

    /**
     * Called after a contract has been removed from its Java AST declaration. Removes the
     * well-definedness checks derived from it.
     */
    public static void contractUnregistered(Services services, Contract contract) {
        if (contract instanceof FunctionalOperationContract) {
            final ImmutableSet<WellDefinednessCheck> wdcs =
                getWdChecks(services, contract.getKJT(), contract.getTarget());
            for (WellDefinednessCheck wdc : wdcs) {
                if (wdc instanceof MethodWellDefinedness mwd
                        && mwd.getMethodContract().equals(contract)) {
                    services.getJavaInfo().detachContractDirect(wdc);
                }
            }
        }
        if (contract instanceof WellDefinednessCheck) {
            services.getJavaInfo().detachContractDirect(contract);
        }
    }

    private static ImmutableSet<WellDefinednessCheck> getWdChecks(Services services,
            KeYJavaType kjt, IObserverFunction target) {
        ImmutableSet<WellDefinednessCheck> result = DefaultImmutableSet.nil();
        for (Contract contract : services.getJavaInfo().getContracts(kjt, target)) {
            if (contract instanceof WellDefinednessCheck check) {
                result = result.add(check);
            }
        }
        return result;
    }

    /**
     * Returns all attached well-definedness checks for the passed kjt.
     */
    private static ImmutableSet<WellDefinednessCheck> getWdChecks(Services services,
            KeYJavaType kjt) {
        ImmutableSet<WellDefinednessCheck> result = DefaultImmutableSet.nil();
        for (Contract contract : services.getJavaInfo().getAllContracts()) {
            if (contract instanceof WellDefinednessCheck check
                    && check.getKJT().equals(kjt)) {
                result = result.add(check);
            }
        }
        return result;
    }

    /**
     * Returns all attached well-definedness checks.
     */
    public static ImmutableSet<WellDefinednessCheck> getAllWdChecks(Services services) {
        ImmutableSet<WellDefinednessCheck> result = DefaultImmutableSet.nil();
        for (Contract contract : services.getJavaInfo().getAllContracts()) {
            if (contract instanceof WellDefinednessCheck check) {
                result = result.add(check);
            }
        }
        return result;
    }

    /**
     * Returns all attached well-definedness checks for method contracts.
     */
    private static ImmutableSet<MethodWellDefinedness> getAllWdMethodChecks(Services services) {
        ImmutableSet<MethodWellDefinedness> result = DefaultImmutableSet.nil();
        for (WellDefinednessCheck check : getAllWdChecks(services)) {
            if (check instanceof MethodWellDefinedness methodCheck) {
                result = result.add(methodCheck);
            }
        }
        return result;
    }

    /**
     * Returns all attached well-definedness method checks for the passed kjt.
     */
    private static ImmutableSet<MethodWellDefinedness> getWdMethodChecks(Services services,
            KeYJavaType kjt) {
        ImmutableSet<MethodWellDefinedness> result = DefaultImmutableSet.nil();
        for (MethodWellDefinedness check : getAllWdMethodChecks(services)) {
            if (check.getKJT().equals(kjt)) {
                result = result.add(check);
            }
        }
        return result;
    }

    /**
     * Returns all attached well-definedness method checks for the passed target and kjt.
     */
    private static ImmutableSet<MethodWellDefinedness> getWdMethodChecks(Services services,
            KeYJavaType kjt, IObserverFunction target) {
        ImmutableSet<MethodWellDefinedness> result = DefaultImmutableSet.nil();
        for (MethodWellDefinedness check : getAllWdMethodChecks(services)) {
            if (check.getKJT().equals(kjt) && check.getTarget().equals(target)) {
                result = result.add(check);
            }
        }
        return result;
    }

    /**
     * Returns all attached well-definedness class checks for the passed kjt.
     */
    public static ImmutableSet<ClassWellDefinedness> getWdClassChecks(Services services,
            KeYJavaType kjt) {
        ImmutableSet<ClassWellDefinedness> result = DefaultImmutableSet.nil();
        for (WellDefinednessCheck check : getWdChecks(services, kjt)) {
            if (check instanceof ClassWellDefinedness classCheck) {
                result = result.add(classCheck);
            }
        }
        return result;
    }

    /**
     * Attaches a well-definedness check for a JML statement.
     */
    public static void addWdStatement(Services services, WellDefinednessCheck check) {
        attachWdCheck(services, check);
    }

    /**
     * Attaches a well-definedness check created by {@link ClassAxiomComputerWD}.
     */
    public static void registerContractForClassAxioms(Services services, Contract contract) {
        if (!WellDefinednessCheck.isOn(services) && contract instanceof WellDefinednessCheck) {
            return;
        }
        services.getJavaInfo().attachContractDirect(contract, contract.getKJT(),
            contract.getTarget());
    }

    /**
     * Removes a well-definedness check created by {@link ClassAxiomComputerWD}.
     */
    public static void unregisterContractForClassAxioms(Services services, Contract contract) {
        services.getJavaInfo().detachContractDirect(contract);
    }

    /**
     * Well-definedness post-processing for a type: represent terms belong to model fields, so the
     * well-definedness check considers both of them together.
     *
     * @param kjt The relevant KeYJavaType
     */
    public static void processJavaType(Services services, KeYJavaType kjt) {
        ImmutableSet<ClassAxiom> axs =
            services.getClassAxiomComputer().getClassAxiomsForType(kjt);
        if (axs == null) {
            return;
        }
        ImmutableSet<RepresentsAxiom> reps = DefaultImmutableSet.nil();
        for (ClassAxiom ax : axs) {
            if (ax instanceof RepresentsAxiom rep) {
                reps = reps.add(rep);
            }
        }
        final ProgramVariable heap = services.getTypeConverter().getHeapLDT().getHeap();
        for (RepresentsAxiom rep : reps) {
            boolean dep = false;
            for (MethodWellDefinedness ch : getWdMethodChecks(services, kjt)) {
                if (ch.modelField() && ch.getTarget().equals(rep.getTarget())) {
                    dep = true;
                    services.getJavaInfo().detachContractDirect(ch);
                    JTerm represents = rep.getAxiom(heap, ch.getOrigVars().self, services);
                    WellDefinednessCheck newCh = ch.addRepresents(represents);
                    attachWdCheck(services, newCh);
                }
            }
            if (!dep) {
                MethodWellDefinedness mwd = new MethodWellDefinedness(rep, services);
                attachWdCheck(services, mwd);
            }
        }
    }
}
