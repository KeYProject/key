/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Objects;

import de.uka.ilkd.key.java.ServiceCaches;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.proof.PrefixTermTacletAppIndexCacheImpl.CacheKey;
import de.uka.ilkd.key.rule.NoPosTacletApp;
import de.uka.ilkd.key.rule.Taclet;
import de.uka.ilkd.key.rule.TacletForTests;
import de.uka.ilkd.key.util.HelperClassForTests;

import org.key_project.logic.PosInTerm;
import org.key_project.prover.proof.rulefilter.SetRuleFilter;
import org.key_project.prover.proof.rulefilter.TacletFilter;
import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.sequent.SequentFormula;
import org.key_project.prover.strategy.NewRuleListener;
import org.key_project.util.ConcurrentLruCache;
import org.key_project.util.collection.ImmutableList;

import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;


// JUnit initializes these fields per test (@BeforeEach); the Initialization Checker
// cannot see that lifecycle.
@SuppressWarnings("initialization.field.uninitialized")
public class TestTermTacletAppIndex {

    NoPosTacletApp ruleRewriteNonH1H2;
    NoPosTacletApp ruleNoFindNonH1H2H3;
    NoPosTacletApp ruleAntecH1;
    NoPosTacletApp ruleSucc;
    NoPosTacletApp ruleMisMatch;
    NoPosTacletApp notfreeconflict;
    NoPosTacletApp remove_f;
    NoPosTacletApp remove_ff;
    NoPosTacletApp remove_zero;

    private Taclet taclet(String name) {
        return TacletForTests.getTaclet(name).taclet();
    }

    @BeforeEach
    public void setUp() {
        Path tacletFile = HelperClassForTests.TESTCASE_DIRECTORY.resolve(
            "../de/uka/ilkd/key/proof/ruleForTestTacletIndex.taclet");
        assertTrue(Files.exists(tacletFile), "File '" + tacletFile + "' does not exist.");
        TacletForTests.parse(tacletFile);

        ruleRewriteNonH1H2 =
            NoPosTacletApp.createNoPosTacletApp(taclet("rewrite_noninteractive_h1_h2"));
        ruleNoFindNonH1H2H3 =
            NoPosTacletApp.createNoPosTacletApp(taclet("nofind_noninteractive_h1_h2_h3"));
        ruleAntecH1 = NoPosTacletApp.createNoPosTacletApp(taclet("rule_antec_h1"));
        ruleSucc = NoPosTacletApp.createNoPosTacletApp(taclet("rule_succ"));
        ruleMisMatch = NoPosTacletApp.createNoPosTacletApp(taclet("antec_mismatch"));
        notfreeconflict = NoPosTacletApp.createNoPosTacletApp(taclet("not_free_conflict"));
        remove_f = NoPosTacletApp.createNoPosTacletApp(taclet("remove_f"));
        remove_ff = NoPosTacletApp.createNoPosTacletApp(taclet("remove_ff"));
        remove_zero = NoPosTacletApp.createNoPosTacletApp(taclet("remove_zero"));
    }

    @AfterEach
    @SuppressWarnings({ "NullAway", "assignment.type.incompatible" }) // deliberate null reset after
                                                                      // each test
    public void tearDown() {
        ruleRewriteNonH1H2 = null;
        ruleNoFindNonH1H2H3 = null;
        ruleAntecH1 = null;
        ruleSucc = null;
        ruleMisMatch = null;
        notfreeconflict = null;
        remove_f = null;
        remove_ff = null;
        remove_zero = null;
        realCache = null;
        noCache = null;
    }

    private final Map<CacheKey, TermTacletAppIndex> termTacletAppIndexCache =
        new ConcurrentLruCache<>(ServiceCaches.MAX_TERM_TACLET_APP_INDEX_ENTRIES);

    private TermTacletAppIndexCacheSet realCache =
        new TermTacletAppIndexCacheSet(termTacletAppIndexCache);

    private TermTacletAppIndexCacheSet noCache =
        new TermTacletAppIndexCacheSet(termTacletAppIndexCache) {
            @Override
            public ITermTacletAppIndexCache getAntecCache() {
                return getNoCache();
            }

            @Override
            public ITermTacletAppIndexCache getSuccCache() {
                return getNoCache();
            }
        };


    @Test
    public void testIndex0() {
        doTestIndex0(noCache);
    }

    @Test
    public void testIndex0WithCache() {
        for (int i = 0; i != 3; ++i) {
            doTestIndex0(realCache);
        }
    }

    private void doTestIndex0(TermTacletAppIndexCacheSet cache) {
        Services serv = TacletForTests.services();

        TacletIndex ruleIdx = TacletIndexKit.getKit().createTacletIndex();
        ruleIdx.add(remove_f);
        ruleIdx.add(remove_zero);

        JTerm term = TacletForTests.parseTerm("f(f(f(zero)))=one");
        SequentFormula cfma = new SequentFormula(term);

        PosInOccurrence pio =
            new PosInOccurrence(cfma, PosInTerm.getTopLevel(), false);

        TermTacletAppIndex termIdx = TermTacletAppIndex.create(pio, serv, ruleIdx,
            NullNewRuleListener.INSTANCE, TacletFilter.TRUE, cache);

        checkTermIndex(pio, termIdx);

        // this should not alter the index, as the formula actually
        // did not change
        termIdx = termIdx.update(pio.down(0), serv, ruleIdx, NullNewRuleListener.INSTANCE, cache);

        checkTermIndex(pio, termIdx);

        // now a real change
        JTerm term2 = TacletForTests.parseTerm("f(f(zero))=one");
        SequentFormula cfma2 = new SequentFormula(term2);
        PosInOccurrence pio2 =
            new PosInOccurrence(cfma2, PosInTerm.getTopLevel(), false);

        termIdx = termIdx.update(pio2.down(0).down(0).down(0), serv, ruleIdx,
            NullNewRuleListener.INSTANCE, cache);
        checkTermIndex2(pio2, termIdx);

        // add a new taclet to the index
        ruleIdx.add(remove_ff);
        SetRuleFilter filter = new SetRuleFilter();
        filter.addRuleToSet(Objects
                .requireNonNull(ruleIdx.lookup(remove_ff.taclet().name()),
                    "the taclet must be in the index")
                .rule());
        termIdx = termIdx.addTaclets(filter, pio2, serv, ruleIdx, NullNewRuleListener.INSTANCE);
        checkTermIndex3(pio2, termIdx);
    }

    private void checkAtPos(PosInOccurrence pio,
            TermTacletAppIndex termIdx,
            ImmutableList<Taclet> list) {
        checkTacletList(termIdx.getTacletAppAt(pio, TacletFilter.TRUE), list);
    }

    private PosInOccurrence down(
            PosInOccurrence pio, int i) {
        return pio.down(i);
    }

    private void checkTermIndex(PosInOccurrence pio,
            TermTacletAppIndex termIdx) {
        ImmutableList<Taclet> listA = ImmutableList.nil();
        ImmutableList<Taclet> listB = listA.prepend(remove_f.taclet());
        ImmutableList<Taclet> listC = listA.prepend(remove_zero.taclet());

        checkAtPos(pio, termIdx, listA);
        checkAtPos(down(pio, 0), termIdx, listB);
        checkAtPos(down(down(pio, 0), 0), termIdx, listB);
        checkAtPos(down(down(down(pio, 0), 0), 0), termIdx, listB);
        checkAtPos(down(down(down(down(pio, 0), 0), 0), 0), termIdx, listC);
        checkAtPos(down(pio, 1), termIdx, listA);
    }

    private void checkTermIndex2(PosInOccurrence pio,
            TermTacletAppIndex termIdx) {
        ImmutableList<Taclet> listA = ImmutableList.nil();
        ImmutableList<Taclet> listB = listA.prepend(remove_f.taclet());
        ImmutableList<Taclet> listC = listA.prepend(remove_zero.taclet());

        checkAtPos(pio, termIdx, listA);
        checkAtPos(down(pio, 0), termIdx, listB);
        checkAtPos(down(down(pio, 0), 0), termIdx, listB);
        checkAtPos(down(down(down(pio, 0), 0), 0), termIdx, listC);
        checkAtPos(down(pio, 1), termIdx, listA);
    }

    private void checkTermIndex3(PosInOccurrence pio,
            TermTacletAppIndex termIdx) {
        ImmutableList<Taclet> listA = ImmutableList.nil();
        ImmutableList<Taclet> listB = listA.prepend(remove_f.taclet());
        ImmutableList<Taclet> listC = listA.prepend(remove_zero.taclet());
        ImmutableList<Taclet> listD = listB.prepend(remove_ff.taclet());

        checkAtPos(pio, termIdx, listA);
        checkAtPos(down(pio, 0), termIdx, listD);
        checkAtPos(down(down(pio, 0), 0), termIdx, listB);
        checkAtPos(down(down(down(pio, 0), 0), 0), termIdx, listC);
        checkAtPos(down(pio, 1), termIdx, listA);
    }


    private void checkTacletList(ImmutableList<NoPosTacletApp> p_toCheck,
            ImmutableList<Taclet> p_template) {
        assertEquals(p_toCheck.size(), p_template.size());
        for (NoPosTacletApp aP_toCheck : p_toCheck) {
            assertTrue(p_template.contains(aP_toCheck.taclet()));
        }
    }

    // ----------------------------------------------------------------------------------------------
    // Single-taclet re-index via a one-taclet "mini index" (TacletAppIndex.updateIndices) must
    // produce exactly the same apps -- same order, same listener firing -- as the SetRuleFilter
    // path that scans the full operator buckets. These tests pin that equivalence.
    // ----------------------------------------------------------------------------------------------

    /** Records, in order, the apps reported to a {@link NewRuleListener}. */
    private static final class RecordingListener implements NewRuleListener {
        final List<String> fired = new ArrayList<>();

        @Override
        public void ruleAdded(RuleApp rule, PosInOccurrence pos) {
            fired.add(rule.rule().name() + "@" + pos);
        }

        @Override
        public void rulesAdded(ImmutableList<? extends RuleApp> rules, PosInOccurrence pos) {
            for (RuleApp r : rules) {
                ruleAdded(r, pos);
            }
        }
    }

    /** Normal unit test: the documented {@code checkTermIndex3} result, via the mini-index path. */
    @Test
    public void testReindexViaMiniIndex() {
        Services serv = TacletForTests.services();

        TacletIndex ruleIdx = TacletIndexKit.getKit().createTacletIndex();
        ruleIdx.add(remove_f);
        ruleIdx.add(remove_zero);

        JTerm term = TacletForTests.parseTerm("f(f(zero))=one");
        SequentFormula cfma = new SequentFormula(term);
        PosInOccurrence pio = new PosInOccurrence(cfma, PosInTerm.getTopLevel(), false);

        TermTacletAppIndex termIdx = TermTacletAppIndex.create(pio, serv, ruleIdx,
            NullNewRuleListener.INSTANCE, TacletFilter.TRUE, noCache);

        TacletIndex mini = new SingleThreadedTacletIndex();
        mini.add(remove_ff);
        termIdx =
            termIdx.addTaclets(TacletFilter.TRUE, pio, serv, mini, NullNewRuleListener.INSTANCE);

        checkTermIndex3(pio, termIdx);
    }

    /** Differential test: mini-index path == SetRuleFilter path, across taclets and both sides. */
    @Test
    public void testMiniIndexEquivalentToFilterPath() {
        Services serv = TacletForTests.services();
        NoPosTacletApp[] toAdd = { remove_f, remove_ff, remove_zero, ruleRewriteNonH1H2,
            ruleAntecH1, ruleSucc, ruleMisMatch, notfreeconflict };

        for (String termStr : new String[] { "f(f(f(zero)))=one", "f(zero)=one" }) {
            SequentFormula cfma = new SequentFormula(TacletForTests.parseTerm(termStr));
            for (boolean antec : new boolean[] { true, false }) {
                PosInOccurrence pio = new PosInOccurrence(cfma, PosInTerm.getTopLevel(), antec);
                for (NoPosTacletApp t : toAdd) {
                    assertMiniIndexMatchesFilter(serv, pio, t);
                }
            }
        }
    }

    private void assertMiniIndexMatchesFilter(Services serv, PosInOccurrence pio,
            NoPosTacletApp toAdd) {
        final String msg = toAdd.taclet().name() + (pio.isInAntec() ? " (antec)" : " (succ)");

        TacletIndex fullIdx = TacletIndexKit.getKit().createTacletIndex();
        TermTacletAppIndex base = TermTacletAppIndex.create(pio, serv, fullIdx,
            NullNewRuleListener.INSTANCE, TacletFilter.TRUE, noCache);

        // OLD: SetRuleFilter selecting toAdd out of the full index
        fullIdx.add(toAdd);
        SetRuleFilter filter = new SetRuleFilter();
        filter.addRuleToSet(toAdd.taclet());
        RecordingListener recOld = new RecordingListener();
        TermTacletAppIndex idxOld = base.addTaclets(filter, pio, serv, fullIdx, recOld);

        // NEW: one-taclet mini-index + accept-all filter
        TacletIndex mini = new SingleThreadedTacletIndex();
        mini.add(toAdd);
        RecordingListener recNew = new RecordingListener();
        TermTacletAppIndex idxNew = base.addTaclets(TacletFilter.TRUE, pio, serv, mini, recNew);

        assertEquals(recOld.fired, recNew.fired, "fired apps differ: " + msg);
        assertSameAppsEverywhere(pio, idxOld, idxNew, msg);
    }

    private void assertSameAppsEverywhere(PosInOccurrence pos, TermTacletAppIndex a,
            TermTacletAppIndex b, String msg) {
        assertEquals(appNames(a.getTacletAppAt(pos, TacletFilter.TRUE)),
            appNames(b.getTacletAppAt(pos, TacletFilter.TRUE)),
            "apps differ at " + pos + ": " + msg);
        final JTerm t = (JTerm) pos.subTerm();
        for (int i = 0; i < t.arity(); i++) {
            assertSameAppsEverywhere(pos.down(i), a, b, msg);
        }
    }

    private static List<String> appNames(ImmutableList<NoPosTacletApp> apps) {
        List<String> res = new ArrayList<>();
        for (NoPosTacletApp a : apps) {
            res.add(a.taclet().name().toString());
        }
        return res;
    }

}
