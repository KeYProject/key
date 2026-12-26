/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.logic.label;

import java.util.List;

import de.uka.ilkd.key.logic.TermServices;

import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.Nullable;

/**
 * A factory for creating singleton {@link TermLabel}.
 *
 * <p>
 * The resulting factory does not accept arguments for the builder methods and always returns a
 * fixed term level value.
 *
 * @param <T> the type of the wrapped term label can be narrowed.
 */
public final class SingletonLabelFactory<T extends TermLabel> implements TermLabelFactory<T> {

    /**
     * The label around which the factory is built.
     */
    private final @NonNull T singletonLabel;

    /**
     * Instantiates a new singleton label factory for a label.
     *
     * @param singletonLabel the label to be wrapped, not <code>null</code>.
     */
    public SingletonLabelFactory(@NonNull T singletonLabel) {
        assert singletonLabel != null;
        this.singletonLabel = singletonLabel;
    }

    @Override
    public @Nullable String getDocumentation() {
        return singletonLabel.getDocumentation();
    }

    /**
     * {@inheritDoc}
     *
     * <p>
     * This implementation does not accept arguments and returns the stored label
     */
    @Override
    public @NonNull T parseInstance(List<String> arguments, TermServices services)
            throws TermLabelException {
        if (arguments.isEmpty()) {
            return singletonLabel;
        } else {
            throw new TermLabelException(
                "Label " + singletonLabel.name() + " does not expect arguments.");
        }
    }
}
