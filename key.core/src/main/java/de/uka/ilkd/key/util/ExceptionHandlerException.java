/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.util;


/** This Exception is only thrown by the ExceptionHandler */
@Deprecated()
public class ExceptionHandlerException extends RuntimeException {
    public ExceptionHandlerException() {
        super("An Exception occurred");
    }

    public ExceptionHandlerException(String msg) {
        super(msg);
    }

    public ExceptionHandlerException(Throwable ex) {
        super(ex);
    }

    @Override
    public String getMessage() {
        return toString();
    }

    @Override
    public String toString() {
        return "" + super.getMessage();
    }
}
