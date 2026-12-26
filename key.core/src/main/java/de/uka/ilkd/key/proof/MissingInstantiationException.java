/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof;


import org.key_project.util.parsing.Position;

import org.jspecify.annotations.NullMarked;

@NullMarked
public class MissingInstantiationException extends SVInstantiationExceptionWithPosition {

    /**
     *
     */
    private static final long serialVersionUID = 6424217152885699595L;
    private final String toInstantiate;

    public MissingInstantiationException(String toInstantiate, Position position,
            boolean inIfSequent) {
        super("Missing Instantantiation", position, inIfSequent);
        this.toInstantiate = toInstantiate;
    }

    @Override
    public String getMessage() {
        String errmsg = super.getMessage();
        errmsg += "\n Instantiation missing for " + toInstantiate;
        return errmsg;
    }

    /**
     * Returns a string representation of this exception.
     */
    @Override
    public String toString() {
        return getMessage();
    }
}
