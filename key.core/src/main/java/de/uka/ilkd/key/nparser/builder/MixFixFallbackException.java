/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.nparser.builder;

/**
 * Signals that a mixfix syntax tree node is not translated directly and the caller should fall back
 * to the ANTLR-based expression builder for the whole expression.
 */
public final class MixFixFallbackException extends RuntimeException {
    public MixFixFallbackException(String message) {
        super(message);
    }
}
