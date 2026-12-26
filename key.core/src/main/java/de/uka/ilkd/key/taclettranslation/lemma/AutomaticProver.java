/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.taclettranslation.lemma;

import java.util.LinkedList;
import java.util.Objects;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.locks.Condition;
import java.util.concurrent.locks.ReentrantLock;

import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Proof;

import org.key_project.prover.rules.RuleApp;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * A very simple type of prover, but it is sufficient for the automatic lemmata handling: Normally
 * there is a mechanism for choosing the next goal in a cyclic way if for the currently chosen goal
 * no rules are left that could be applied. This is not done within this automatic prover, because
 * it is not necessary: Either the proof can be closed or not.
 */
@NullMarked
public class AutomaticProver {

    private final ReentrantLock lock = new ReentrantLock();
    private final Condition sleepCondition = lock.newCondition();
    private final ReentrantLock awaitShutdown = new ReentrantLock();

    /**
     * Starts the prover with the following parameters.
     *
     * @param proof
     * @param maxNumberOfRules
     * @param timeout
     * @throws InterruptedException If the prover is interrupted by the user, this exception is
     *         thrown
     */
    public void start(Proof proof, int maxNumberOfRules, long timeout) throws InterruptedException {
        Worker worker = new Worker(proof, maxNumberOfRules);
        lock.lock();
        try { // start the prover and wait until the prover has finished its job.
            Thread thread = new Thread(worker, "Prover");
            thread.start();
            if (timeout < 0) {
                sleepCondition.await();
            } else {
                sleepCondition.await(timeout, TimeUnit.MILLISECONDS);
                thread.interrupt();
            }
        } catch (InterruptedException e) {
            // Interruption is okay
        } finally {
            lock.unlock();
            awaitShutdown.lock();
            try {
                final var exception = worker.getException();
                if (exception != null) {
                    if (exception instanceof InterruptedException interruptedException) {
                        throw interruptedException;
                    }
                    throw new RuntimeException(exception);
                }
            } finally {
                awaitShutdown.unlock();
            }
        }
    }


    /**
     * The core of the automatic prover runs in an own thread.
     */
    private class Worker implements Runnable {
        private final Proof proof;
        private final int maxNumberOfRules;
        private @Nullable Throwable exception;

        public Worker(Proof proof, int maxNumberOfRules) {
            super();
            this.proof = proof;
            this.maxNumberOfRules = maxNumberOfRules;
        }

        private LinkedList<Goal> copyGoals(ImmutableList<Goal> goals) {
            LinkedList<Goal> result = new LinkedList<>();
            for (Goal goal : goals) {
                result.add(goal);
            }
            return result;
        }

        public @Nullable Throwable getException() {
            return exception;
        }

        public void run() {
            awaitShutdown.lock();
            try {
                LinkedList<Goal> openGoals = copyGoals(proof.openGoals());
                int ruleCounter = 0;
                while (!openGoals.isEmpty() && ruleCounter < maxNumberOfRules) {
                    Goal goal = openGoals.getFirst();
                    RuleApp app = getNextApp(goal);
                    if (app == null) {
                        openGoals.removeFirst();
                    } else {
                        ImmutableList<Goal> goals = Objects.requireNonNull(goal.apply(app));
                        for (Goal res : goals) {
                            if (!res.equals(goal)) {
                                openGoals.add(res);
                            }
                        }
                        ruleCounter++;
                        if (goal.node().isClosed()) {
                            openGoals.removeFirst();
                        }
                    }
                }
            } catch (Throwable e) {
                exception = e;
            } finally {
                lock.lock();
                try {
                    sleepCondition.signalAll();
                } finally {
                    lock.unlock();
                    awaitShutdown.unlock();
                }
            }
        }

        private @Nullable RuleApp getNextApp(Goal goal) {
            var ruleAppManager = Objects.requireNonNull(goal.getRuleAppManager());
            RuleApp app = ruleAppManager.next();
            if (app == null) {
                goal.ruleAppIndex().scanBuiltInRules(goal);
                app = ruleAppManager.next();
            }
            return app;
        }

    }

}
