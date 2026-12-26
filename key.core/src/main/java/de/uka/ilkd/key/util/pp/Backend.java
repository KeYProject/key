/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.util.pp;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * The backend for a {@link Layouter}. An object satisfying this interface can act as a receiver for
 * the layed out text produced by a {@link Layouter}. A <code>Backend</code> must also provide the
 * maximum line width available through the {@link #lineWidth()} method.
 *
 * <P>
 * There is currently no provision to handle proportional fonts, and there might never be.
 *
 * @author Martin Giese
 * @see Layouter
 *
 */

@NullMarked
/**
 * @param <M> the type of marks; may be {@code null} (e.g. {@code Void} for unmarked backends)
 */
public interface Backend<M extends @Nullable Object> {
    /**
     * Append a String <code>s</code> to the output. <code>s</code> contains no newlines.
     */
    void print(String s);

    /** Start a new line. */
    void newLine();

    /** Closes this backend */
    void close();

    /** Flushes any buffered output */
    void flush();

    /** Gets called to record a <code>mark()</code> call in the input. */
    void mark(@Nullable M o);

    /** Returns the available space per line */
    int lineWidth();
}
