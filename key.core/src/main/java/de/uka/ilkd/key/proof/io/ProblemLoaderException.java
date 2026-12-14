/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.io;

import java.util.List;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

@NullMarked
public final class ProblemLoaderException extends Exception {

    private static final long serialVersionUID = 5683051720482052601L;
    /**
     * The loader that produced this exception, or {@code null} for an exception that is not tied to
     * a loader (e.g. a standalone test exception).
     */
    private final @Nullable AbstractProblemLoader origin;

    /**
     * Several sub-problems bundled into this single exception (e.g. all rule applications that
     * could
     * not be replayed). Empty for an ordinary single-cause exception. Lets the message extraction
     * ({@link de.uka.ilkd.key.util.ExceptionTools#getMessages}) surface every problem instead of
     * only the first.
     */
    private final List<Throwable> subExceptions;

    public ProblemLoaderException(@Nullable AbstractProblemLoader origin, String msg,
            Throwable cause) {
        super(msg, cause);
        this.origin = origin;
        this.subExceptions = List.of();
    }

    public ProblemLoaderException(@Nullable AbstractProblemLoader origin, String msg) {
        super(msg);
        this.origin = origin;
        this.subExceptions = List.of();
    }

    /**
     * Bundles several problems into one exception. The summary {@code msg} describes them; the
     * first
     * sub-exception is kept as the {@link #getCause() cause}, and the full list is available via
     * {@link #getSubExceptions()}.
     *
     * @param origin the loader that produced the problems, or {@code null} if unknown
     * @param msg a summary message
     * @param subExceptions the individual problems (must not be empty)
     */
    public ProblemLoaderException(@Nullable AbstractProblemLoader origin, String msg,
            List<Throwable> subExceptions) {
        super(msg, subExceptions.isEmpty() ? null : subExceptions.get(0));
        this.origin = origin;
        this.subExceptions = List.copyOf(subExceptions);
    }

    public @Nullable AbstractProblemLoader getOrigin() {
        return origin;
    }

    /**
     * @return the bundled sub-problems, or an empty list for an ordinary single-cause exception
     */
    public List<Throwable> getSubExceptions() {
        return subExceptions;
    }

    @Override
    public String toString() {
        StringBuffer sb = new StringBuffer();
        if (getMessage() != null) {
            sb = sb.append(getMessage());
        }
        sb = sb.append(" (");
        if (origin == null) {
            sb = sb.append("unknown origin");
        } else {
            sb = sb.append("file: ").append(origin.getFile());
        }
        if (getCause() != null) {
            sb = sb.append("; caused by: ");
            sb = sb.append(getCause());
        }
        sb = sb.append(')');
        return sb.toString();
    }
}
