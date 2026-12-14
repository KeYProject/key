/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.extension.impl;

import java.awt.*;
import java.util.*;
import java.util.List;
import java.util.function.ToIntFunction;
import java.util.regex.Pattern;
import java.util.stream.Collectors;
import java.util.stream.Stream;
import javax.swing.*;

import de.uka.ilkd.key.core.KeYMediator;
import de.uka.ilkd.key.gui.MainWindow;
import de.uka.ilkd.key.gui.actions.KeyAction;
import de.uka.ilkd.key.gui.extension.api.ContextMenuKind;
import de.uka.ilkd.key.gui.extension.api.KeYGuiExtension;
import de.uka.ilkd.key.gui.extension.api.KeYGuiExtension.LoadOptionPanel;
import de.uka.ilkd.key.gui.extension.api.KeYGuiExtension.OptionPanel;
import de.uka.ilkd.key.gui.extension.api.TabPanel;
import de.uka.ilkd.key.pp.PosInSequent;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.init.Profile;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Facade for retrieving the GUI extensions.
 *
 * @author Alexander Weigl
 * @version 1 (07.02.19)
 */
@NullMarked
public final class KeYGuiExtensionFacade {
    private static final Set<String> forbiddenPlugins = new HashSet<>();
    private static List<Extension<?>> extensions = new LinkedList<>();
    // private static Map<Class<?>, List<Object>> extensionCache = new HashMap<>();

    // region panel extension
    public static Stream<TabPanel> getAllPanels(MainWindow window) {
        return getLeftPanel().stream()
                .flatMap(it -> it.getPanels(window, window.getMediator()).stream());
    }

    public static List<KeYGuiExtension.LeftPanel> getLeftPanel() {
        return getExtensionInstances(KeYGuiExtension.LeftPanel.class);
    }
    // endregion

    // region main menu extension

    /**
     * Retrieves all known implementation of the {@link KeYGuiExtension.MainMenu}
     *
     * @return a list
     */
    public static List<KeYGuiExtension.MainMenu> getMainMenuExtensions() {
        return getExtensionInstances(KeYGuiExtension.MainMenu.class);
    }

    public static Stream<Action> getMainMenuActions(MainWindow mainWindow) {
        ToIntFunction<Action> func = (Action a) -> {
            Integer i = (Integer) a.getValue(KeyAction.PRIORITY);
            if (i == null) {
                return 0;
            } else {
                return i;
            }
        };

        return getMainMenuExtensions().stream()
                .flatMap(it -> it.getMainMenuActions(mainWindow).stream())
                .sorted(Comparator.comparingInt(func));
    }

    /**
     * Adds all registered and activated {@link KeYGuiExtension.MainMenu} to the given menuBar.
     */
    public static void addExtensionsToMainMenu(MainWindow mainWindow, JMenuBar menuBar) {
        JMenu menu = new JMenu("Extensions");
        getMainMenuActions(mainWindow).forEach(it -> sortActionIntoMenu(it, menuBar, menu));

        if (menu.getMenuComponents().length > 0) {
            menuBar.add(menu);
        }

    }

    // region Menu Helper

    private static Iterator<String> getMenuPath(Action act) {
        Object path = act.getValue(KeyAction.PATH);
        String spath;
        if (path == null) {
            spath = "";
        } else {
            spath = path.toString();
        }
        return Pattern.compile(Pattern.quote(".")).splitAsStream(spath).iterator();
    }

    private static void sortActionIntoMenu(Action act, JMenu menu) {
        Iterator<String> mpath = getMenuPath(act);
        JMenu a = findMenu(menu, mpath);

        if (Boolean.TRUE.equals(act.getValue(KeyAction.CHECKBOX))) {
            a.add(new JCheckBoxMenuItem(act));
        } else {
            a.add(act);
        }
    }

    private static void sortActionIntoMenu(Action act, JPopupMenu menu) {
        Iterator<String> mpath = getMenuPath(act);
        JMenu a = findMenu(menu, mpath);

        if (Boolean.TRUE.equals(act.getValue(KeyAction.CHECKBOX))) {
            if (a == null) {
                menu.add(new JCheckBoxMenuItem(act));
            } else {
                a.add(new JCheckBoxMenuItem(act));
            }
        } else {
            if (a == null) {
                menu.add(act);
            } else {
                a.add(act);
            }
        }
    }

    private static void sortActionIntoMenu(Action act, JMenuBar menuBar, JMenu defaultMenu) {
        Iterator<String> mpath = getMenuPath(act);
        JMenu a = findMenu(menuBar, mpath, defaultMenu);

        if (Boolean.TRUE.equals(act.getValue(KeyAction.CHECKBOX))) {
            a.add(new JCheckBoxMenuItem(act));
        } else {
            a.add(act);
        }
    }

    private static JMenu findMenu(JMenuBar menuBar, Iterator<String> mpath, JMenu defaultMenu) {
        if (mpath.hasNext()) {
            String cur = mpath.next();
            for (int i = 0; i < menuBar.getMenuCount(); i++) {
                JMenu menu = menuBar.getMenu(i);
                if (Objects.equals(menu.getText(), cur)) {
                    return findMenu(menu, mpath);
                }
            }
            JMenu menu = new JMenu(cur);
            menu.setName(cur);
            menuBar.add(menu);
            return findMenu(menu, mpath);
        }
        return defaultMenu;
    }

    private static @Nullable JMenu findMenu(JPopupMenu menu, Iterator<String> mpath) {
        if (mpath.hasNext()) {
            String cur = mpath.next();
            Component[] children = menu.getComponents();
            for (Component child : children) {
                if (Objects.equals(child.getName(), cur)) {
                    JMenu sub = (JMenu) child;
                    return findMenu(sub, mpath);
                }
            }
            JMenu m = new JMenu(cur);
            m.setName(cur);
            menu.add(m);
            return findMenu(m, mpath);
        } else {
            return null;
        }
    }

    private static JMenu findMenu(JMenu menu, Iterator<String> mpath) {
        if (mpath.hasNext()) {
            String cur = mpath.next();
            Component[] children = menu.getMenuComponents();
            for (Component child : children) {
                if (Objects.equals(child.getName(), cur)) {
                    JMenu sub = (JMenu) child;
                    return findMenu(sub, mpath);
                }
            }
            JMenu m = new JMenu(cur);
            m.setName(cur);
            menu.add(m);
            return findMenu(m, mpath);
        } else {
            return menu;
        }
    }
    // endregion

    /**
     * Retrieves all known implementation of the {@link KeYGuiExtension.Toolbar}
     *
     * @return a list
     */
    public static List<KeYGuiExtension.Toolbar> getToolbarExtensions() {
        return getExtensionInstances(KeYGuiExtension.Toolbar.class);
    }
    // endregion

    /**
     * Creates all toolbars for the known extension.
     *
     * @param mainWindow non-null
     * @return
     */
    public static List<JToolBar> createToolbars(MainWindow mainWindow) {
        return getToolbarExtensions().stream().map(it -> it.getToolbar(mainWindow))
                .peek(x -> x.setFloatable(false))
                .collect(Collectors.toList());
    }

    /**
     * Retrieves all known implementation of the {@link KeYGuiExtension.MainMenu}
     *
     * @return a list
     */
    public static List<KeYGuiExtension.ContextMenu> getContextMenuExtensions() {
        return getExtensionInstances(KeYGuiExtension.ContextMenu.class);
    }

    /**
     * Create a context menu with extension-provided actions for the specified kind and underlying
     * object.
     * <p>
     * If the underlying object is a proof, this will also include the usual actions.
     * </p>
     *
     * @param kind what kind of object the context menu is built on
     * @param underlyingObject the object the context menu is built on
     * @param mediator the KeY mediator
     * @return populated context menu
     */
    public static <T> JPopupMenu createContextMenu(ContextMenuKind<T> kind, T underlyingObject,
            KeYMediator mediator) {
        JPopupMenu menu = new JPopupMenu();
        if (underlyingObject instanceof Proof proof) {
            for (Component comp : MainWindow.getInstance().createProofMenu(proof)
                    .getMenuComponents()) {
                menu.add(comp);
            }
        }
        List<Action> content = getContextMenuItems(kind, underlyingObject, mediator);
        content.forEach(it -> sortActionIntoMenu(it, menu));
        return menu;
    }

    public static <T> void addContextMenuItems(ContextMenuKind<T> kind, JPopupMenu menu,
            T underlyingObject, KeYMediator mediator) {
        getContextMenuItems(kind, underlyingObject, mediator)
                .forEach(it -> sortActionIntoMenu(it, menu));
    }

    public static <T> List<Action> getContextMenuItems(ContextMenuKind<T> kind,
            @Nullable T underlyingObject, KeYMediator mediator) {
        if (underlyingObject == null) {
            // the registered context menu extensions all act on the requested object; a
            // position-less request (e.g. no mouse position over the sequent) has no content
            return Collections.emptyList();
        }
        return getContextMenuExtensions().stream()
                .flatMap(it -> it.<T>getContextActions(mediator, kind, underlyingObject).stream())
                .collect(Collectors.toList());
    }

    public static <T> JMenu createTermMenu(ContextMenuKind<T> kind, T underlyingObject,
            KeYMediator mediator) {
        JMenu menu = new JMenu("Extensions");
        getContextMenuItems(kind, underlyingObject, mediator)
                .forEach(it -> sortActionIntoMenu(it, menu));
        return menu;
    }

    /**
     * Loads all registered extensions into the extension list.
     *
     * <p>
     * The diamond constructor call {@code new Extension<>(...)} on a
     * {@code Class<? extends KeYGuiExtension>} identifier crashes this EISOP fork's capture
     * conversion (BugInCF, reportable only as a top-level error), so the wildcard is erased by
     * {@link #providerClass(ServiceLoader.Provider)} before the extension handle is built.
     */
    private static void loadExtensions() {
        extensions = ServiceLoader.load(KeYGuiExtension.class).stream()
                .map(KeYGuiExtensionFacade::providerClass)
                .filter(KeYGuiExtensionFacade::isNotForbidden)
                .distinct().map(KeYGuiExtensionFacade::toExtension).sorted()
                .collect(Collectors.toList());
    }

    /**
     * Returns the concrete class of the given service provider.
     *
     * <p>
     * The wildcard is erased to keep the stream element type free of wildcard captures;
     * constructing {@code Extension} from a captured {@code Class<? extends KeYGuiExtension>}
     * crashes the capture conversion of this EISOP fork (BugInCF, reportable only as a top-level
     * error), while method references on non-wildcard types are inferred soundly. The conversion
     * is unchecked because the provider is loaded for the {@code KeYGuiExtension} service type.
     */
    @SuppressWarnings("unchecked")
    private static Class<KeYGuiExtension> providerClass(
            ServiceLoader.Provider<KeYGuiExtension> provider) {
        return (Class<KeYGuiExtension>) provider.type();
    }

    /**
     * Wraps the given extension class into an extension handle.
     *
     * @param clazz the extension class
     * @return the extension handle
     */
    private static Extension<KeYGuiExtension> toExtension(Class<KeYGuiExtension> clazz) {
        return new Extension<>(clazz);
    }

    /**
     * @param clazz the interface class
     * @param <T> the interface of the service
     * @return a list of all found and enabled service implementations
     */
    @SuppressWarnings("unchecked")
    private static <T> Stream<Extension<T>> getExtensionsStream(Class<T> clazz) {
        return getExtensions().stream().filter(it -> !it.isDisabled())
                .filter(it -> clazz.isAssignableFrom(it.getType())).map(it -> (Extension<T>) it);
    }

    private static <T> List<T> getExtensionInstances(Class<T> c) {
        List<T> result = new ArrayList<>();
        for (Extension<T> extension : getExtensionsStream(c).collect(Collectors.toList())) {
            @Nullable
            T instance = extension.getInstance();
            if (instance == null) {
                // a failing reflection-based instantiation contributes no instance
                continue;
            }
            result.add(instance);
        }
        return result;
    }

    /**
     * Determines if a given plugin is completely disabled.
     * <p>
     * A plugin can either disabled by adding its fqn to the {@see #forbiddenPlugins} list or
     * setting <code>-P[fqn]=false</code> add the command line.
     *
     * @param a an instance of a plugin, non-null
     * @return
     */
    private static <T> boolean isNotForbidden(Class<T> a) {
        if (forbiddenPlugins.contains(a.getName())) {
            return false;
        }
        String sys = System.getProperty(a.getName());
        return !"false".equalsIgnoreCase(sys);
    }
    // endregion

    public static List<Extension<?>> getExtensions() {
        if (extensions.isEmpty()) {
            loadExtensions();
        }
        return extensions;
    }

    public static List<JComponent> getStatusLineComponents() {
        return getStatusLineExtensions().stream()
                .flatMap(it -> it.getStatusLineComponents().stream()).collect(Collectors.toList());

    }

    public static List<KeYGuiExtension.StatusLine> getStatusLineExtensions() {
        return getExtensionInstances(KeYGuiExtension.StatusLine.class);
    }

    public static Collection<KeYGuiExtension.Settings> getSettingsProvider() {
        return getExtensionInstances(KeYGuiExtension.Settings.class);
    }

    public static List<KeYGuiExtension.Startup> getStartupExtensions() {
        return getExtensionInstances(KeYGuiExtension.Startup.class);
    }

    // region keyboard shortcuts
    public static List<KeYGuiExtension.KeyboardShortcuts> getKeyboardShortcutsExtensions() {
        return getExtensionInstances(KeYGuiExtension.KeyboardShortcuts.class);
    }

    /**
     * Returns the keyboard shortcut actions contributed for the given component.
     *
     * @param mediator the mediator, or {@code null} when the requesting component was constructed
     *        before a mediator was available
     * @param componentId the id of the component requesting the shortcuts
     * @param component the component requesting the shortcuts
     * @return the shortcut actions sorted by priority
     */
    public static Stream<Action> getKeyboardShortcuts(@Nullable KeYMediator mediator,
            String componentId, JComponent component) {
        return getKeyboardShortcutsExtensions().stream()
                .flatMap(it -> it.getShortcuts(mediator, componentId, component).stream())
                .sorted(new ActionPriorityComparator());
    }

    /**
     * @param mediator the mediator, or {@code null} when the requesting component was constructed
     *        before a mediator was available
     * @param component
     * @param componentId
     *
     *        <p>
     *        The keyboard values are taken from the {@link Action} value table, whose values the
     *        checker models as {@code @UnknownInitialization} although they are fully initialized
     *        when the action is installed; the swing model's non-null parameters are satisfied
     *        with the values read from the table, suppressed with a scoped key.
     */
    @SuppressWarnings("nullness:argument.type.incompatible")
    public static void installKeyboardShortcuts(@Nullable KeYMediator mediator,
            JComponent component, String componentId) {
        Stream<Action> provider = getKeyboardShortcuts(mediator, componentId, component);
        provider.forEach(it -> {
            int condition = it.getValue(KeyAction.SHORTCUT_FOCUSED_CONDITION) != null
                    ? (int) it.getValue(KeyAction.SHORTCUT_FOCUSED_CONDITION)
                    : JComponent.WHEN_ANCESTOR_OF_FOCUSED_COMPONENT;

            KeyStroke ks = (KeyStroke) (it.getValue(KeyAction.LOCAL_ACCELERATOR) != null
                    ? it.getValue(KeyAction.LOCAL_ACCELERATOR)
                    : it.getValue(Action.ACCELERATOR_KEY));

            component.registerKeyboardAction(it, ks, condition);
        });
    }
    // endregion

    // region Term tool tip

    /**
     * Retrieves all known implementations of the {@link KeYGuiExtension.Tooltip}.
     *
     * @return all known implementations of the {@link KeYGuiExtension.Tooltip}.
     */
    public static List<KeYGuiExtension.Tooltip> getTooltipExtensions() {
        return getExtensionInstances(KeYGuiExtension.Tooltip.class);
    }

    /**
     *
     * @param window the main window.
     * @param pos the position the user selected.
     * @return every term info string from every loaded extension.
     */
    public static List<String> getTooltipStrings(MainWindow window, PosInSequent pos) {
        return getTooltipExtensions().stream()
                .flatMap(it -> it.getTooltipStrings(window, pos).stream())
                .collect(Collectors.toList());
    }
    // endregion

    public static Stream<String> getTermInfoStrings(MainWindow mainWindow, PosInSequent mousePos) {
        return getExtensionInstances(KeYGuiExtension.TermInfo.class).stream()
                .flatMap(it -> it.getTermInfoStrings(mainWindow, mousePos).stream());
    }

    /**
     * Helper methods that finds matches {@link Profile} and {@link OptionPanel} together.
     * This information are provided by {@link LoadOptionPanel} interface.
     */
    public static Map<Profile, OptionPanel> createAdditionalOptionPanels() {
        List<LoadOptionPanel> items = getExtensionInstances(LoadOptionPanel.class);
        HashMap<Profile, OptionPanel> map = HashMap.newHashMap(4);
        for (LoadOptionPanel item : items) {
            map.put(item.getProfile(), item.get());
        }
        return map;
    }

    /**
     * Disables the clazz from further loading.
     * <p>
     * If this extension is already loaded, it will be removed from the list of extensions. This
     * does not include a removal from the GUI in all cases.
     *
     * @param clazz a fqdn of a class
     */
    public void forbidClass(String clazz) {
        forbiddenPlugins.add(clazz);
        extensions = extensions.stream().filter(it -> !it.getType().getName().equals(clazz))
                .collect(Collectors.toList());
    }

    /**
     * removes a class from the forbidden list.
     * <p>
     * Without a plugin lifecycle this is very useless.
     * </p>
     *
     * @param clazz
     */
    public void allowClass(String clazz) {
        forbiddenPlugins.remove(clazz);
    }

    private static class ActionPriorityComparator implements Comparator<Action> {
        @Override
        public int compare(Action o1, Action o2) {
            int a = getPriority(o1);
            int b = getPriority(o2);
            return a - b;
        }

        private int getPriority(Action action) {
            if (action.getValue(KeyAction.PRIORITY) != null) {
                return (int) action.getValue(KeyAction.PRIORITY);
            }
            return 0;
        }
    }
}
