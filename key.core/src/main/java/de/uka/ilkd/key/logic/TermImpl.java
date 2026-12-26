/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.logic;

import java.util.concurrent.atomic.AtomicInteger;

import de.uka.ilkd.key.java.ast.PositionInfo;
import de.uka.ilkd.key.logic.equality.RenamingTermProperty;
import de.uka.ilkd.key.logic.label.TermLabel;
import de.uka.ilkd.key.logic.op.*;
import de.uka.ilkd.key.logic.sort.ParametricSortInstance;

import org.key_project.logic.Name;
import org.key_project.logic.Property;
import org.key_project.logic.Visitor;
import org.key_project.logic.op.Operator;
import org.key_project.logic.op.QuantifiableVariable;
import org.key_project.logic.sort.Sort;
import org.key_project.util.Strings;
import org.key_project.util.collection.DefaultImmutableSet;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableListArray;
import org.key_project.util.collection.ImmutableSet;

import org.checkerframework.checker.nullness.qual.MonotonicNonNull;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;


/**
 * The currently only class implementing the Term interface. TermFactory should be the only class
 * dealing directly with the TermImpl class.
 */
@NullMarked
class TermImpl implements JTerm {

    /**
     * A static empty list of terms used for memory reasons.
     */
    private static final ImmutableListArray<JTerm> EMPTY_TERM_LIST =
        ImmutableList.asArray();

    /**
     * A static empty list of quantifiable variables used for memory reasons.
     */
    private static final ImmutableListArray<QuantifiableVariable> EMPTY_VAR_LIST =
        ImmutableList.asArray();

    /**
     * A static empty list of term labels used for memory reasons.
     */
    private static final ImmutableListArray<TermLabel> EMPTY_LABEL_LIST =
        ImmutableList.asArray();

    private static final AtomicInteger serialNumberCounter = new AtomicInteger();
    private final int serialNumber = serialNumberCounter.incrementAndGet();

    // content
    private final Operator op;
    private final ImmutableListArray<JTerm> subs;
    private final ImmutableListArray<QuantifiableVariable> boundVars;

    // caches

    /**
     * The three-valued cached markers of this term, packed two bits each into one int:
     * {@code 00} = not yet computed, {@code 01} = false, {@code 10} = true. The markers are
     * <ul>
     * <li>rigidness ({@link #isRigid()});
     * <li>whether the term or one of its children has a modality as operator, that is, carries a
     * program ({@link #containsJavaBlockRecursive()}). A program with no statements counts as
     * well: the modality is still there, and its {@link JavaBlock} still carries meta information
     * such as {@link PositionInfo}s. Terms with this marker can't be cached because two of them
     * may differ only in that meta information;
     * <li>whether the term or one of its children has a {@link Transformer} operator
     * ({@link #containsTransformerRecursive()}).
     * </ul>
     * One int instead of three fields keeps the term object small. Writes of an int are atomic;
     * two threads caching different markers at once can lose one of the two updates, which only
     * means that marker is recomputed on its next query (every marker is a pure function of the
     * term, so any computed value is the correct one).
     */
    private int flags;

    private static final int FLAGS_RIGID_SHIFT = 0;
    private static final int FLAGS_JAVABLOCK_SHIFT = 2;
    private static final int FLAGS_TRANSFORMER_SHIFT = 4;
    private static final int FLAG_MASK = 3;
    private static final int FLAG_FALSE = 1;
    private static final int FLAG_TRUE = 2;

    private int depth = -1;
    private @Nullable ImmutableSet<QuantifiableVariable> freeVars = null;
    /**
     * Cached {@link #hashCode()} value.
     */
    private int hashcode = -1;

    private @MonotonicNonNull Sort sort;

    /**
     * Cached renaming-invariant hashCode ({@link RenamingTermProperty#hashCodeModThisProperty}),
     * used to fast-reject unequal pairs in equality modulo renaming. {@code -1} = not yet
     * computed.
     */
    private int hashcodeModRenaming = -1;

    /**
     * Cached {@link #nameHash()} value. {@code -1} = not yet computed.
     */
    private int nameHash = -1;

    /**
     * Cached {@link #labelAgnosticHash()} value. {@code -1} = not yet computed.
     */
    private int labelAgnosticHash = -1;

    // -------------------------------------------------------------------------
    // constructors
    // -------------------------------------------------------------------------

    /**
     * Constructs a term for the given operator, with the given sub terms, bounded variables and (if
     * applicable) the code block on this term.
     *
     * @param op the operator of the term, e.g., some arithmetic operation
     * @param subs the sub terms of the constructed term (whose type is constrained by the used
     *        operator)
     * @param boundVars the bounded variables (if applicable), e.g., for quantifiers
     */
    public TermImpl(Operator op, ImmutableList<JTerm> subs,
            @Nullable ImmutableList<QuantifiableVariable> boundVars) {
        assert op != null;
        assert subs != null;
        this.op = op;
        this.subs = ImmutableList.asArray(subs.isEmpty() ? EMPTY_TERM_LIST : subs);
        this.boundVars = ImmutableList.asArray(boundVars == null ? EMPTY_VAR_LIST : boundVars);
    }

    private ImmutableSet<QuantifiableVariable> determineFreeVars() {
        ImmutableSet<QuantifiableVariable> localFreeVars =
            DefaultImmutableSet.nil();

        if (op instanceof QuantifiableVariable) {
            localFreeVars = localFreeVars.add((QuantifiableVariable) op);
        }
        for (int i = 0, ar = arity(); i < ar; i++) {
            ImmutableSet<QuantifiableVariable> subFreeVars = sub(i).freeVars();
            for (int j = 0, sz = varsBoundHere(i).size(); j < sz; j++) {
                subFreeVars = subFreeVars.remove(varsBoundHere(i).get(j));
            }
            localFreeVars = localFreeVars.union(subFreeVars);
        }
        return localFreeVars;
    }


    // -------------------------------------------------------------------------
    // public interface
    // -------------------------------------------------------------------------

    /**
     * Checks whether the Term is valid on the top level. If this is the case this method returns
     * the Term unmodified. Otherwise, a TermCreationException is thrown.
     */
    public JTerm checked() {
        op.validTopLevelException(this);
        return this;
        /*
         * if (op.validTopLevel(this)) { return this; } else { throw new TermCreationException(op,
         * this); }
         */
    }

    @Override
    public Operator op() {
        return op;
    }


    @Override
    public <T> T op(Class<T> opClass) throws IllegalArgumentException {
        if (!opClass.isInstance(op)) {
            throw new IllegalArgumentException("Operator does not match the expected type:\n"
                + "Operator type was: " + op.getClass() + "\n" + "Expected type was: " + opClass);
        }
        return opClass.cast(op);
    }


    @Override
    public ImmutableList<JTerm> subs() {
        return subs;
    }


    @Override
    public JTerm sub(int nr) {
        return subs.get(nr);
    }


    @Override
    public ImmutableList<QuantifiableVariable> boundVars() {
        return boundVars;
    }


    @Override
    public ImmutableList<QuantifiableVariable> varsBoundHere(int n) {
        return op.bindVarsAt(n) ? boundVars : EMPTY_VAR_LIST;
    }


    @Override
    public JavaBlock javaBlock() {
        if (op instanceof JModality mod) {
            return mod.programBlock();
        } else {
            return JavaBlock.EMPTY_JAVABLOCK;
        }
    }


    @Override
    public int arity() {
        return op.arity();
    }


    @Override
    public Sort sort() {
        if (sort == null) {
            Sort[] sorts = new Sort[subs.size()];
            for (int i = 0; i < sorts.length; i++) {
                sorts[i] = subs.get(i).sort();
            }
            sort = op.sort(sorts);
        }
        return sort;
    }


    @Override
    public int nameHash() {
        if (nameHash == -1) {
            computeHashes();
        }
        return nameHash;
    }

    @Override
    public int labelAgnosticHash() {
        if (labelAgnosticHash == -1) {
            computeHashes();
        }
        return labelAgnosticHash;
    }

    /**
     * Computes the three hashcode caches of {@link #hashCode()}, {@link #nameHash()} and
     * {@link #labelAgnosticHash()}.
     */
    private void computeHashes() {
        // Iterate the subterm array, not arity(): the term factory probes hashCode() before it
        // validates that the operator's arity matches the subterm count, so the two can differ.
        final int n = subs.size();
        for (int i = 0; i < n; i++) {
            if (subs.get(i) instanceof TermImpl t
                    && (t.hashcode == -1 || t.nameHash == -1 || t.labelAgnosticHash == -1)) {
                t.computeHashes();
            }
        }
        if (hashcode == -1) {
            this.hashcode = computeHashCode();
        }
        if (nameHash == -1) {
            int h = 5;
            h = h * 31 + computeOperatorNameHash(op);
            h = h * 31 + arity();
            for (int i = 0; i < n; i++) {
                h = h * 31 + subs.get(i).nameHash();
            }
            if (h == -1) {
                h = 0;
            }
            nameHash = h;
        }
        if (labelAgnosticHash == -1) {
            // like the base computeHashCode() (op, bound vars, program, subterms) but recursing
            // through labelAgnosticHash and never adding this term's labels, so it is a full,
            // program-aware structural hash that ignores only term labels. It is computed here
            // instead of through computeHashCode() because the LabeledTermImpl override of that
            // method folds the labels in, which would make this hash label-sensitive.
            // This hash can disappear and be replaced with the normal hashcode once PR 3884 is
            // merged and the normal hashcode becomes label agnostic
            int h = 5;
            h = h * 17 + op.hashCode();
            h = h * 17 + boundVars().hashCode();
            h = h * 17 + javaBlock().hashCode();
            for (int i = 0; i < n; i++) {
                h = h * 17 + subs.get(i).labelAgnosticHash();
            }
            if (h == -1) {
                h = 0;
            }
            labelAgnosticHash = h;
        }
    }

    private int computeOperatorNameHash(Operator op) {
        if (op instanceof ParametricFunctionInstance pfi) {
            // using just pfi's name would introduce a dependency on its
            // concrete syntax impacting robustness
            int h = 7;
            h = h * 31 + pfi.getBase().name().toString().hashCode();
            for (final GenericArgument arg : pfi.getArgs()) {
                h = h * 31 + computeSortNameHash(arg.sort());
            }
            return h;
        } else {
            return op.name().toString().hashCode();
        }
    }

    private int computeSortNameHash(Sort sort) {
        if (sort instanceof ParametricSortInstance psi) {
            // using just psi's name would introduce a dependency on its
            // concrete syntax impacting robustness
            int h = 11;
            h = h * 31 + psi.getBase().name().toString().hashCode();
            for (final GenericArgument arg : psi.getArgs()) {
                h = h * 31 + computeSortNameHash(arg.sort());
            }
            return h;
        } else {
            return sort.name().toString().hashCode();
        }
    }

    @Override
    public int depth() {
        if (depth == -1) {
            int localDepth = -1;
            for (int i = 0, n = arity(); i < n; i++) {
                final int subTermDepth = sub(i).depth();
                if (subTermDepth > localDepth) {
                    localDepth = subTermDepth;
                }
            }
            ++localDepth;
            depth = localDepth;
        }
        return depth;
    }


    /** Reads the two-bit marker at {@code shift}: 0 = not yet computed, else FLAG_FALSE/TRUE. */
    private int flag(int shift) {
        return (flags >> shift) & FLAG_MASK;
    }

    /** Caches the two-bit marker at {@code shift}. */
    private void setFlag(int shift, boolean value) {
        flags |= (value ? FLAG_TRUE : FLAG_FALSE) << shift;
    }

    @Override
    public boolean isRigid() {
        int rigid = flag(FLAGS_RIGID_SHIFT);
        if (rigid == 0) {
            boolean localIsRigid;
            if (!op.isRigid()) {
                localIsRigid = false;
            } else {
                localIsRigid = true;
                for (int i = 0, n = arity(); i < n; i++) {
                    if (!sub(i).isRigid()) {
                        localIsRigid = false;
                        break;
                    }
                }
            }
            setFlag(FLAGS_RIGID_SHIFT, localIsRigid);
            return localIsRigid;
        }

        return rigid == FLAG_TRUE;
    }


    @Override
    public ImmutableSet<QuantifiableVariable> freeVars() {
        if (freeVars == null) {
            freeVars = determineFreeVars();
        }
        return freeVars;
    }

    @Override
    @SuppressWarnings({ "rawtypes", "unchecked" })
    // the visitor's type parameter T cannot be bound to the concrete term type here (the tree
    // nodes are TermImpl, never statically the visitor's T), so the generic Visitor is used raw
    // (see Term.execPostOrder)
    public void execPostOrder(Visitor visitor) {
        visitor.subtreeEntered(this);
        if (visitor.visitSubtree(this)) {
            for (int i = 0, ar = arity(); i < ar; i++) {
                sub(i).execPostOrder(visitor);
            }
        }
        visitor.visit(this);
        visitor.subtreeLeft(this);
    }


    @Override
    @SuppressWarnings({ "rawtypes", "unchecked" })
    // see execPostOrder: the Visitor type parameter cannot be stated for the same reason
    public void execPreOrder(Visitor visitor) {
        visitor.subtreeEntered(this);
        visitor.visit(this);
        if (visitor.visitSubtree(this)) {
            for (int i = 0, ar = arity(); i < ar; i++) {
                sub(i).execPreOrder(visitor);
            }
        }
        visitor.subtreeLeft(this);
    }

    /**
     * true iff <code>o</code> is syntactically equal to this term
     */
    @Override
    public boolean equals(@Nullable Object o) {
        if (o == this) {
            return true;
        }

        if (o == null || o.getClass() != getClass() || hashCode() != o.hashCode()) {
            return false;
        }

        final TermImpl t = (TermImpl) o;

        return op.equals(t.op) && t.hasLabels() == hasLabels() && subs.equals(t.subs)
                && boundVars.equals(t.boundVars)
                // TODO (DD): below is no longer necessary
                && javaBlock().equals(t.javaBlock());
    }

    @Override
    public final int hashCode() {
        if (hashcode == -1) {
            computeHashes();
        }
        return hashcode;
    }

    /**
     * Performs the actual computation of the hashcode and can be overwritten by subclasses if
     * necessary
     */
    protected int computeHashCode() {
        int hashcode = 5;
        hashcode = hashcode * 17 + op().hashCode();
        hashcode = hashcode * 17 + subs().hashCode();
        hashcode = hashcode * 17 + boundVars().hashCode();
        hashcode = hashcode * 17 + javaBlock().hashCode();

        if (hashcode == -1) {
            hashcode = 0;
        }
        return hashcode;
    }

    @Override
    @SuppressWarnings({ "varargs", "unchecked" }) // the V... parameter is unused and never
    // dereferenced, so no heap pollution can occur from the parameterized vararg
    public <V> boolean equalsModProperty(Object o, Property<? super JTerm> property, V... v) {
        if (!(o instanceof JTerm other)) {
            return false;
        }
        return property.equalsModThisProperty(this, other);
    }

    @Override
    public int hashCodeModProperty(Property<? super JTerm> property) {
        return property.hashCodeModThisProperty(this);
    }


    /**
     * returns a linearized textual representation of this term
     */
    @Override
    public String toString() {
        StringBuilder sb = new StringBuilder();
        if (!javaBlock().isEmpty()) {
            var op = (JModality) op();
            if (op.kind() == JModality.JavaModalityKind.DIA) {
                sb.append("\\<").append(javaBlock()).append("\\> ");
            } else if (op.kind() == JModality.JavaModalityKind.BOX) {
                sb.append("\\[").append(javaBlock()).append("\\] ");
            } else {
                sb.append(op()).append("|{").append(javaBlock()).append("}| ");
            }
            sb.append("(").append(sub(0)).append(")");
            return sb.toString();
        } else {
            sb.append(op().name());
            if (!boundVars.isEmpty()) {
                sb.append(Strings.formatAsList(boundVars(), "{", ",", "}"));
            }
            if (arity() == 0) {
                return sb.toString();
            }
            sb.append(Strings.formatAsList(subs(), "(", ",", ")"));
        }

        return sb.toString();
    }


    @Override
    public int serialNumber() {
        return serialNumber;
    }

    @Override
    public boolean hasLabels() {
        return false;
    }

    @Override
    public boolean containsLabel(TermLabel label) {
        return false;
    }

    @Override
    public @Nullable TermLabel getLabel(Name termLabelName) {
        return null;
    }

    @Override
    public ImmutableList<TermLabel> getLabels() {
        return EMPTY_LABEL_LIST;
    }

    /**
     * {@inheritDoc}
     */
    @Override
    public boolean containsJavaBlockRecursive() {
        int marker = flag(FLAGS_JAVABLOCK_SHIFT);
        if (marker == 0) {
            boolean result = false;
            if (op instanceof JModality) {
                // a modality with an empty program still counts: the program is part of the
                // term, and its JavaBlock still carries position information
                result = true;
            } else {
                for (int i = 0, arity = subs.size(); i < arity; i++) {
                    if (subs.get(i).containsJavaBlockRecursive()) {
                        result = true;
                        break;
                    }
                }
            }
            setFlag(FLAGS_JAVABLOCK_SHIFT, result);
            return result;
        }
        return marker == FLAG_TRUE;
    }

    /**
     * Renaming-invariant hashCode, computed lazily on first use and cached. Used by
     * {@link RenamingTermProperty} to fast-reject pairs that cannot be equal modulo renaming.
     */
    public int hashCodeModRenaming() {
        if (hashcodeModRenaming == -1) {
            final int h = RenamingTermProperty.RENAMING_TERM_PROPERTY
                    .hashCodeModThisProperty(this);
            hashcodeModRenaming = h == -1 ? 0 : h;
        }
        return hashcodeModRenaming;
    }

    @Override
    public boolean containsTransformerRecursive() {
        int marker = flag(FLAGS_TRANSFORMER_SHIFT);
        if (marker == 0) {
            boolean result = false;
            if (op instanceof Transformer) {
                result = true;
            } else {
                for (int i = 0, arity = subs.size(); i < arity; i++) {
                    if (subs.get(i).containsTransformerRecursive()) {
                        result = true;
                        break;
                    }
                }
            }
            setFlag(FLAGS_TRANSFORMER_SHIFT, result);
            return result;
        }
        return marker == FLAG_TRUE;
    }


}
