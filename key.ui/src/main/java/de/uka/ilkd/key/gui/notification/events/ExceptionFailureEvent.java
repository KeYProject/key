/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.notification.events;

import de.uka.ilkd.key.gui.notification.NotificationEventID;

import org.jspecify.annotations.Nullable;

// GeneralFailureEvent is deprecated (successor: IssueDialog), but the notification-event pipeline
// (NotificationManager/tasks) still dispatches these events; switching would change behavior.
@SuppressWarnings("deprecation")
public class ExceptionFailureEvent extends GeneralFailureEvent {

    private final Throwable error;

    public ExceptionFailureEvent(String string, Throwable throwable) {
        super(NotificationEventID.EXCEPTION_CAUSED_FAILURE);
        this.error = throwable;
    }

    public Throwable getException() {
        return error;
    }

}
