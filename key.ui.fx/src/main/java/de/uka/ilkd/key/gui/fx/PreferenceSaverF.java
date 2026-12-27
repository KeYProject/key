/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.fx;

import java.util.ArrayList;
import java.util.List;
import java.util.prefs.BackingStoreException;
import java.util.prefs.Preferences;
import javafx.geometry.Rectangle2D;
import javafx.stage.Screen;
import javafx.stage.Stage;

import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * JavaFX counterpart of the Swing {@code de.uka.ilkd.key.util.PreferenceSaver} window saver:
 * persists the main window bounds and rejects stored bounds that are not reachable on any screen
 * (fixes the Windows minimized-window bug at {@code 6df2b2fc8d}).
 */
final class PreferenceSaverF {

    private static final Logger LOGGER = LoggerFactory.getLogger(PreferenceSaverF.class);

    /** Minimum size of a window whose bounds are considered usable. */
    static final double MIN_WINDOW_SIZE = 100;

    /** The window may extend slightly above the screen top edge. */
    static final double TOP_EDGE_OUTSIDE = 50;

    private final Preferences prefs;

    PreferenceSaverF(Preferences prefs) {
        this.prefs = prefs;
    }

    static List<Rectangle2D> screenBounds() {
        List<Rectangle2D> result = new ArrayList<>();
        try {
            for (Screen screen : Screen.getScreens()) {
                result.add(screen.getBounds());
            }
        } catch (RuntimeException e) {
            LOGGER.debug("Screen bounds unavailable", e);
        }
        return result;
    }

    static boolean isReachable(Rectangle2D bounds, List<Rectangle2D> screens) {
        if (bounds.getWidth() < MIN_WINDOW_SIZE || bounds.getHeight() < MIN_WINDOW_SIZE) {
            return false;
        }
        if (screens.isEmpty()) {
            return true;
        }
        for (Rectangle2D screen : screens) {
            double x1 = Math.max(bounds.getMinX(), screen.getMinX());
            double y1 = Math.max(bounds.getMinY(), screen.getMinY());
            double x2 = Math.min(bounds.getMaxX(), screen.getMaxX());
            double y2 = Math.min(bounds.getMaxY(), screen.getMaxY());
            double visibleWidth = Math.max(0, x2 - x1);
            double visibleHeight = Math.max(0, y2 - y1);
            boolean topOnScreen = bounds.getMinY() >= screen.getMinY() - TOP_EDGE_OUTSIDE
                    && bounds.getMinY() <= screen.getMinY() + screen.getHeight() - MIN_WINDOW_SIZE;
            if (visibleWidth >= MIN_WINDOW_SIZE && visibleHeight >= MIN_WINDOW_SIZE
                    && topOnScreen) {
                return true;
            }
        }
        return false;
    }

    /** Loads saved bounds for the named stage, if present and reachable. */
    void load(Stage stage, String name) {
        if (prefs.get(name + ".x", null) == null) {
            return;
        }
        Rectangle2D bounds = new Rectangle2D(
            prefs.getDouble(name + ".x", 0),
            prefs.getDouble(name + ".y", 0),
            prefs.getDouble(name + ".width", 0),
            prefs.getDouble(name + ".height", 0));
        if (isReachable(bounds, screenBounds())) {
            stage.setX(bounds.getMinX());
            stage.setY(bounds.getMinY());
            stage.setWidth(bounds.getWidth());
            stage.setHeight(bounds.getHeight());
        }
    }

    /** Saves the bounds of the named stage unless it is minimized or unreachable. */
    void save(Stage stage, String name) {
        if (stage.isIconified()) {
            return;
        }
        Rectangle2D bounds = new Rectangle2D(stage.getX(), stage.getY(), stage.getWidth(),
            stage.getHeight());
        if (!isReachable(bounds, screenBounds())) {
            return;
        }
        prefs.putDouble(name + ".x", bounds.getMinX());
        prefs.putDouble(name + ".y", bounds.getMinY());
        prefs.putDouble(name + ".width", bounds.getWidth());
        prefs.putDouble(name + ".height", bounds.getHeight());
    }

    void flush() {
        try {
            prefs.flush();
        } catch (BackingStoreException e) {
            LOGGER.warn("Failed to save preferences", e);
        }
    }
}
