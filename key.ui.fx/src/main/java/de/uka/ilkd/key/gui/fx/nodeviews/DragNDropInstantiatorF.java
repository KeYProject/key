/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.fx.nodeviews;

import javafx.scene.Node;
import javafx.scene.control.ContextMenu;
import javafx.scene.control.MenuItem;

import de.uka.ilkd.key.control.ProofControl;
import de.uka.ilkd.key.core.fx.KeYMediatorF;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.pp.PosInSequent;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.rule.FindTaclet;
import de.uka.ilkd.key.rule.NoPosTacletApp;
import de.uka.ilkd.key.rule.PosTacletApp;
import de.uka.ilkd.key.rule.Taclet;
import de.uka.ilkd.key.rule.TacletApp;
import de.uka.ilkd.key.settings.ProofIndependentSettings;

import org.key_project.logic.PosInTerm;
import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.prover.rules.instantiation.AssumesFormulaInstSeq;
import org.key_project.prover.rules.instantiation.AssumesFormulaInstantiation;
import org.key_project.prover.rules.instantiation.IllegalInstantiationException;
import org.key_project.prover.rules.tacletbuilder.TacletGoalTemplate;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.sequent.Sequent;
import org.key_project.util.collection.ImmutableList;

/**
 * JavaFX port of the Swing {@code DragNDropInstantiator}: interprets a drag from one sequent
 * position onto another as a taclet instantiation (find/assumes direction handling, unique
 * application or selection menu).
 */
final class DragNDropInstantiatorF {

    private DragNDropInstantiatorF() {
    }

    static void applyDragAndDrop(PosInSequent sourcePos, PosInSequent targetPos,
            KeYMediatorF mediator, ProofControl proofControl, Goal goal, Node anchor,
            double screenX, double screenY, Runnable afterApply) {
        if (sourcePos == null || targetPos == null || sourcePos.isSequent()
                || mediator == null || proofControl == null || goal == null) {
            return;
        }
        Services services = mediator.getServices();
        ImmutableList<PosTacletApp> applicableApps =
            getAllApplicableApps(sourcePos, targetPos, services, goal, proofControl);
        if (applicableApps.isEmpty() && !targetPos.isSequent()
                && targetPos.getPosInOccurrence().posInTerm() != PosInTerm.getTopLevel()) {
            applicableApps = getAllApplicableApps(sourcePos,
                PosInSequent.createCfmaPos(targetPos.getPosInOccurrence().up()), services, goal,
                proofControl);
        }
        boolean equalTargetPosition = sourcePos.getPosInOccurrence() != null
                && sourcePos.getPosInOccurrence().equals(targetPos.getPosInOccurrence());
        if (!equalTargetPosition && applicableApps.size() == 1) {
            execute(applicableApps.head(), proofControl, goal, afterApply);
        } else if (!applicableApps.isEmpty()) {
            ContextMenu menu = new ContextMenu();
            for (PosTacletApp app : applicableApps) {
                String label = app.taclet().name() + (app.complete() ? "" : " (incomplete)");
                MenuItem item = new MenuItem(label);
                item.setOnAction(e -> execute(app, proofControl, goal, afterApply));
                menu.getItems().add(item);
            }
            menu.show(anchor, screenX, screenY);
        }
    }

    private static void execute(PosTacletApp app, ProofControl proofControl, Goal goal,
            Runnable afterApply) {
        if (app == null) {
            return;
        }
        proofControl.applyInteractive(app, goal);
        if (afterApply != null) {
            afterApply.run();
        }
    }

    private static ImmutableList<PosTacletApp> getAllApplicableApps(PosInSequent sourcePos,
            PosInSequent targetPos, Services services, Goal goal, ProofControl proofControl) {
        Sequent sequent = goal.sequent();
        ImmutableList<PosTacletApp> applicableApps = ImmutableList.nil();
        if (targetPos.isSequent()) {
            applicableApps = applicableApps.prepend(completeIfInstantiations(
                getApplicableTaclets(sourcePos,
                    CategoryFilter.TACLET_WITH_NO_ASSUMES_FIND_AND_ADDRULE, services, goal,
                    proofControl),
                sequent, targetPos.getPosInOccurrence(), services));
        } else if (ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings()
                .isDndDirectionSensitive()) {
            applicableApps = applicableApps.prepend(
                getDirectionDependentApps(sourcePos, targetPos, services, sequent, goal,
                    proofControl));
        } else {
            applicableApps = applicableApps.prepend(
                getDirectionDependentApps(sourcePos, targetPos, services, sequent, goal,
                    proofControl));
            applicableApps = applicableApps.prepend(
                getDirectionDependentApps(targetPos, sourcePos, services, sequent, goal,
                    proofControl));
        }
        return applicableApps;
    }

    private static ImmutableList<PosTacletApp> getDirectionDependentApps(PosInSequent sourcePos,
            PosInSequent targetPos, Services services, Sequent sequent, Goal goal,
            ProofControl proofControl) {
        ImmutableList<PosTacletApp> apps = ImmutableList.nil();
        apps = apps.prepend(completeIfInstantiations(
            getApplicableTaclets(sourcePos,
                CategoryFilter.TACLET_WITH_ASSUMES_FIND_AND_NO_REPLACEWITH, services, goal,
                proofControl),
            sequent, targetPos.getPosInOccurrence(), services));
        apps = apps.prepend(completeIfInstantiations(
            getApplicableTaclets(targetPos,
                CategoryFilter.TACLET_WITH_ASSUMES_FIND_AND_REPLACEWITH, services, goal,
                proofControl),
            sequent, sourcePos.getPosInOccurrence(), services));
        apps = apps.prepend(completeInstantiations(
            getApplicableTaclets(sourcePos, CategoryFilter.TACLET_WITH_NO_ASSUMES, services, goal,
                proofControl),
            targetPos.getPosInOccurrence(), services));
        return apps;
    }

    private static ImmutableList<PosTacletApp> getApplicableTaclets(PosInSequent findPos,
            CategoryFilter filter, Services services, Goal goal, ProofControl proofControl) {
        if (findPos == null || findPos.isSequent()) {
            return ImmutableList.nil();
        }
        ImmutableList<TacletApp> allTacletsAtFindPosition = ImmutableList.nil();
        for (TacletApp app : proofControl.getFindTaclet(goal, findPos.getPosInOccurrence())) {
            if (filter.satisfiesFilterCondition(app.taclet())) {
                allTacletsAtFindPosition = allTacletsAtFindPosition.prepend(app);
            }
        }
        return addPositionInformation(allTacletsAtFindPosition, findPos.getPosInOccurrence(),
            services);
    }

    private static ImmutableList<PosTacletApp> addPositionInformation(
            ImmutableList<TacletApp> tacletApps, PosInOccurrence findPos, Services services) {
        ImmutableList<PosTacletApp> applicableApps = ImmutableList.nil();
        for (TacletApp tacletApp : tacletApps) {
            TacletApp app = tacletApp;
            if (app instanceof NoPosTacletApp) {
                app = PosTacletApp.createPosTacletApp((FindTaclet) app.taclet(),
                    app.matchConditions(), findPos, services);
            }
            applicableApps = applicableApps.prepend((PosTacletApp) app);
        }
        return applicableApps;
    }

    private static ImmutableList<PosTacletApp> completeIfInstantiations(
            ImmutableList<PosTacletApp> apps, Sequent seq, PosInOccurrence assumesPIO,
            Services services) {
        ImmutableList<PosTacletApp> result = ImmutableList.nil();
        final ImmutableList<AssumesFormulaInstantiation> assumesFormulaInstantiations;
        if (assumesPIO == null || !assumesPIO.isTopLevel()) {
            assumesFormulaInstantiations = null;
        } else {
            final AssumesFormulaInstSeq assumesInstantiationInSeq =
                new AssumesFormulaInstSeq(seq, assumesPIO.isInAntec(),
                    assumesPIO.sequentFormula());
            assumesFormulaInstantiations = ImmutableList.<AssumesFormulaInstantiation>nil()
                    .prepend(assumesInstantiationInSeq);
        }
        for (PosTacletApp app1 : apps) {
            PosTacletApp app = app1;
            final Sequent assumesSequent = app.taclet().assumesSequent();
            if (assumesSequent != null && !assumesSequent.isEmpty()) {
                if (assumesSequent.size() != 1) {
                    app = null;
                } else if (assumesFormulaInstantiations == null) {
                    return ImmutableList.nil();
                } else if (((AssumesFormulaInstSeq) assumesFormulaInstantiations.head())
                        .inAntecedent() == assumesSequent.succedent().isEmpty()) {
                    app = (PosTacletApp) app
                            .setIfFormulaInstantiations(assumesFormulaInstantiations, services);
                }
            }
            if (app != null && app.complete()) {
                result = result.prepend(app);
            }
        }
        return result;
    }

    private static ImmutableList<PosTacletApp> completeInstantiations(
            ImmutableList<PosTacletApp> apps, PosInOccurrence missingSVPIO, Services services) {
        ImmutableList<PosTacletApp> result = ImmutableList.nil();
        if (missingSVPIO == null) {
            return ImmutableList.nil();
        }
        for (PosTacletApp app1 : apps) {
            PosTacletApp app = app1;
            final SchemaVariable missingSV;
            final Sequent assumesSequent = app.taclet().assumesSequent();
            if ((assumesSequent != null && !assumesSequent.isEmpty())
                    || app.uninstantiatedVars().size() != 1) {
                continue;
            }
            missingSV = app.uninstantiatedVars().iterator().next();
            if (app.isInstantiationRequired(missingSV)) {
                try {
                    app = (PosTacletApp) app.addCheckedInstantiation(missingSV,
                        (JTerm) missingSVPIO.subTerm(), services, true);
                } catch (IllegalInstantiationException ie) {
                    app = null;
                }
                if (app != null && app.complete()) {
                    result = result.prepend(app);
                }
            }
        }
        return result;
    }

    private interface CategoryFilter {
        boolean satisfiesFilterCondition(Taclet taclet);

        CategoryFilter TACLET_WITH_ASSUMES_FIND_AND_REPLACEWITH =
            taclet -> taclet.assumesSequent() != null
                    && !taclet.assumesSequent().isEmpty() && taclet instanceof FindTaclet
                    && taclet.hasReplaceWith();
        CategoryFilter TACLET_WITH_ASSUMES_FIND_AND_NO_REPLACEWITH =
            taclet -> taclet.assumesSequent() != null
                    && !taclet.assumesSequent().isEmpty() && taclet instanceof FindTaclet
                    && !taclet.hasReplaceWith();
        CategoryFilter TACLET_WITH_NO_ASSUMES_FIND_AND_ADDRULE =
            taclet -> (taclet.assumesSequent() == null
                    || taclet.assumesSequent().isEmpty()) && taclet instanceof FindTaclet
                    && goalTemplatesContainAddrules(taclet.goalTemplates());
        CategoryFilter TACLET_WITH_NO_ASSUMES = taclet -> {
            Sequent ifSequent = taclet.assumesSequent();
            return (ifSequent == null || ifSequent.isEmpty()) && taclet instanceof FindTaclet;
        };

        static boolean goalTemplatesContainAddrules(
                ImmutableList<TacletGoalTemplate> goalDescriptions) {
            for (TacletGoalTemplate tgt : goalDescriptions) {
                if (!tgt.rules().isEmpty()) {
                    return true;
                }
            }
            return false;
        }
    }
}
