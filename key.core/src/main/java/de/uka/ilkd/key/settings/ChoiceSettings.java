/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.settings;

import java.util.*;
import java.util.stream.Collectors;

import org.key_project.logic.Choice;
import org.key_project.logic.Name;
import org.key_project.logic.Namespace;
import org.key_project.util.collection.DefaultImmutableSet;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableSet;

import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 *
 */
@NullMarked
public class ChoiceSettings extends AbstractSettings {
    public static final String CATEGORY = "Choice";
    private static final String KEY_DEFAULT_CHOICES = "DefaultChoices";

    private static final String PROP_CHOICE_DEFAULT = "category2Default";
    private static final String PROP_CHOICE_CATEGORIES = "category2Choices";


    /**
     * maps categories to a set of Strings(representing the choices which are options for this
     * category).
     */
    private Map<String, Set<String>> category2Choices = new TreeMap<>();
    private Map<String, String> category2Default = new TreeMap<>();


    public ChoiceSettings() {
    }


    public ChoiceSettings(Map<String, String> category2Default) {
        this.category2Default = new HashMap<>(category2Default);
    }


    public void setDefaultChoices(Map<String, String> category2Default) {
        var old = this.category2Default;
        this.category2Default = new HashMap<>(category2Default);
        firePropertyChange(PROP_CHOICE_DEFAULT, old, this.category2Default);
    }


    /**
     * returns a copy of the HashMap that maps categories to
     * their choices.
     */
    public Map<String, Set<String>> getChoices() {
        return Collections.unmodifiableMap(category2Choices);
    }

    /**
     * Returns an immutable view of the current mapping between category and default choices.
     * <p>
     * The method name is somewhat misleading.
     */
    public @NonNull Map<String, String> getDefaultChoices() {
        return Collections.unmodifiableMap(category2Default);
    }

    /**
     * returns the current selected choices as an immutable set
     */
    public @NonNull ImmutableSet<Choice> getDefaultChoicesAsSet() {
        return choiceMap2choiceSet(category2Default);
    }

    private static ImmutableSet<Choice> choiceMap2choiceSet(Map<String, String> ccc) {
        ImmutableList<Choice> choices = ImmutableList.nil();
        for (final Map.Entry<String, String> entry : ccc.entrySet()) {
            choices = choices.prepend(new Choice(new Name(entry.getValue()), entry.getKey()));
        }
        return DefaultImmutableSet.fromImmutableList(choices);
    }


    public Map<String, Set<String>> getCategory2Choices() {
        return category2Choices;
    }

    public void setChoiceCategories(Map<String, Set<String>> c2C) {
        var old = category2Choices;
        this.category2Choices = new TreeMap<>(c2C);
        firePropertyChange(PROP_CHOICE_CATEGORIES, old, category2Choices);
    }

    /**
     * updates <code>category2Choices</code> if new entries are found in <code>choiceNS</code> or if
     * entries of <code>category2Choices</code> are no longer present in <code>choiceNS</code>
     *
     * @param choiceNS the choices declared by the loaded problem file
     * @param defaults the default choice of each category
     * @param remove remove entries not present in <code>choiceNS</code>
     */
    public void updateChoices(Namespace<Choice> choiceNS, Map<String, Choice> defaults,
            boolean remove) {
        // Translate the given namespace into a map of 'string -> list[string]'
        HashMap<String, Set<String>> c2C = new LinkedHashMap<>();
        for (Choice c : choiceNS.allElements()) {
            Set<String> soc = c2C.computeIfAbsent(c.category(), k -> new LinkedHashSet<>());
            soc.add(c.name().toString());
        }

        // if there differences in the stored defaults, changed it accordingly
        if (!c2C.equals(category2Choices)) {
            var tmp = new HashMap<>(category2Choices);
            if (!remove) {
                tmp.putAll(c2C);
                setChoiceCategories(tmp);
            } else {
                setChoiceCategories(c2C);
            }
        }

        // ensure that default values are set if a key is present
        var defaultTmp = new HashMap<>(category2Default);
        for (var pair : category2Default.entrySet()) {
            var s = pair.getKey();
            var v = pair.getValue();
            if (category2Choices.containsKey(s)) {
                if (!category2Choices.get(s).contains(v)) {
                    defaultTmp.put(s, category2Choices.get(s).iterator().next());
                }
            } else {
                defaultTmp.remove(s);
            }
        }

        for (var category : category2Choices.keySet()) {
            if (!defaultTmp.containsKey(category)) {
                var declared = defaults.get(category);
                if (declared != null) {
                    defaultTmp.put(category, declared.name().toString());
                }
            }
        }

        setDefaultChoices(defaultTmp);
    }

    /**
     * gets a Properties object and has to perform the necessary steps in order to change this
     * object in a way that it represents the stored settings
     */
    // Legacy Properties-based Settings API: kept for loading .key/.props settings sections.
    public void readSettings(Properties props) {
        String choiceSequence = props.getProperty("[" + CATEGORY + "]" + KEY_DEFAULT_CHOICES);
        // set choices
        if (choiceSequence != null) {
            StringTokenizer st = new StringTokenizer(choiceSequence, ",");
            while (st.hasMoreTokens()) {
                StringTokenizer st2 = new StringTokenizer(st.nextToken().trim(), "-");
                String category = st2.nextToken().trim();
                String def = st2.nextToken().trim();
                category2Default.put(category, def);

            }
        }
    }


    /**
     * implements the method required by the Settings interface. The settings are written to the
     * given Properties object. Only entries of
     * the form &lt; key &gt; = &lt; value &gt; (,&lt;
     * value &gt;)* are allowed.
     * <p>
     * * @param props the Properties object where to write the
     * settings as (key, value) pair
     */
    // Legacy Properties-based Settings API: kept for loading .key/.props settings sections.
    @Override
    public void writeSettings(Properties props) {
        var choiceSequence = category2Default.entrySet().stream()
                .map(entry -> entry.getKey() + "-" + entry.getValue())
                .collect(Collectors.joining(" , "));
        props.setProperty("[" + CATEGORY + "]" + KEY_DEFAULT_CHOICES, choiceSequence);
    }

    @Override
    public void readSettings(Configuration props) {
        var category = props.getSection(CATEGORY);
        if (category == null)
            return;
        for (Map.Entry<String, Object> entry : category.getEntries()) {
            assert entry.getValue() instanceof String;
            category2Default.put(entry.getKey(), entry.getValue().toString());
        }
    }

    @Override
    public void writeSettings(Configuration props) {
        var category = props.getOrCreateSection(CATEGORY);
        category2Default.forEach(category::set);
    }


    public ChoiceSettings updateWith(Iterable<Choice> sc) {
        for (final Choice c : sc) {
            category2Default.put(c.category(), c.name().toString());
        }
        return this;
    }

    @Override
    public boolean equals(@Nullable Object o) {
        if (this == o) {
            return true;
        }
        if (o == null || getClass() != o.getClass()) {
            return false;
        }

        ChoiceSettings that = (ChoiceSettings) o;

        if (!Objects.equals(category2Default, that.category2Default)) {
            return false;
        }
        return Objects.equals(category2Choices, that.category2Choices);
    }

    @Override
    public int hashCode() {
        int result = category2Default != null ? category2Default.hashCode() : 0;
        result = 31 * result + (category2Choices != null ? category2Choices.hashCode() : 0);
        return result;
    }
}
