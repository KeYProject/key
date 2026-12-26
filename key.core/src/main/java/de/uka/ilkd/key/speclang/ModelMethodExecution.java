/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang;

import java.util.function.Predicate;
import java.util.function.UnaryOperator;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.declaration.ModifierKind;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.op.IObserverFunction;
import de.uka.ilkd.key.rule.Taclet;

import org.key_project.logic.sort.Sort;
import org.key_project.util.collection.DefaultImmutableSet;
import org.key_project.util.collection.ImmutableSet;
import org.key_project.util.collection.Pair;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

@NullMarked
// EISOP: this legacy code path carries null in slots declared non-null
@SuppressWarnings("override.return.invalid")
public final class ModelMethodExecution extends ClassAxiom {

    private final String name;
    private final IObserverFunction target;
    private final KeYJavaType kjt;
    private final @Nullable ModifierKind visibility;

    public ModelMethodExecution(String name, IObserverFunction target, KeYJavaType kjt,
            @Nullable ModifierKind visibility) {
        this(name, null, target, kjt, visibility);
    }

    public ModelMethodExecution(String name, @Nullable String displayName, IObserverFunction target,
            KeYJavaType kjt, @Nullable ModifierKind visibility) {

        assert name != null;
        assert kjt != null;
        assert target != null;
        this.name = name;
        this.target = target;
        this.kjt = kjt;
        this.visibility = visibility;
        this.displayName = displayName;
    }

    @Override
    public ModelMethodExecution map(UnaryOperator<JTerm> op, Services services) {
        return this;
    }

    @Override
    public boolean equals(@Nullable Object o) {
        if (o == null || this.getClass() != o.getClass()) {
            return false;
        }
        final ModelMethodExecution other = (ModelMethodExecution) o;

        if (!name.equals(other.name)) {
            return false;
        }
        if (!target.equals(other.target)) {
            return false;
        }
        return kjt.equals(other.kjt);
    }

    @Override
    public int hashCode() {
        return 17 * (name.hashCode() + 17 * target.hashCode());
    }

    @Override
    @SuppressWarnings("NullAway") // getTaclets is not implemented for model methods yet and
                                  // deliberately returns null (superclass declares @NonNull)
    public @Nullable ImmutableSet<Taclet> getTaclets(
            ImmutableSet<Pair<Sort, IObserverFunction>> toLimit,
            Services services) {

        // Name tacletName = MiscTools.toValidTacletName(name);
        // TacletGenerator TG = TacletGenerator.getInstance();
        return null;
        // return TG.generateModelMethodExecutionTaclets(tacletName,
        // kjt,
        // target,
        // services);
    }

    @Override
    public ImmutableSet<Pair<Sort, IObserverFunction>> getUsedObservers(Services services,
            Predicate<JTerm> isCollected) {
        return DefaultImmutableSet.nil();
    }

    @Override
    public String getName() {
        return name;
    }

    @Override
    public IObserverFunction getTarget() {
        return target;
    }

    @Override
    public KeYJavaType getKJT() {
        return kjt;
    }

    @Override
    public @Nullable ModifierKind getVisibility() {
        return visibility;
    }

}
