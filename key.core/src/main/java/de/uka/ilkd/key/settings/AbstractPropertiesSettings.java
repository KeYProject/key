/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.settings;


import java.util.*;
import java.util.function.Function;
import java.util.stream.Collectors;

import org.checkerframework.checker.initialization.qual.UnderInitialization;
import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * A base class for own settings based on properties.
 *
 * @author weigl
 */
@NullMarked
public abstract class AbstractPropertiesSettings extends AbstractSettings {

    private static final String SET_DELIMITER = ",";
    private static final Function<String, Integer> parseInt = Integer::parseInt;
    private static final Function<String, Float> parseFloat = Float::parseFloat;
    private static final Function<String, Boolean> parseBoolean = Boolean::parseBoolean;
    private static final Function<String, Double> parseDouble = Double::parseDouble;

    /**
     * Properties stored in this settings object.
     * Updated by each {@link PropertyEntry} when a new non-null value is set.
     */
    protected Map<String, Object> properties = new TreeMap<>();

    /**
     * category of this settings w/o brackets, e.g, "View" for "[View]".
     * This will prefix to every property entry.
     */
    protected final String category;


    /**
     * Collection of listeners to notify when a setting changes its value.
     */
    protected final List<PropertyEntry<?>> propertyEntries = new LinkedList<>();

    protected AbstractPropertiesSettings(String category) {
        this.category = category;
    }

    private static Set<String> parseStringSet(String o) {
        Set<String> set = new TreeSet<>();
        for (String entry : o.split(SET_DELIMITER)) {
            if (!entry.isEmpty()) {
                set.add(entry.trim());
            }
        }
        return set;
    }

    private static String stringSetToString(Set<String> set) {
        return String.join(SET_DELIMITER, set);
    }

    /**
     * Translation of a string to a list of strings by using {@link #SET_DELIMITER}.
     *
     * @param str a nonnull, emptible string
     * @return a possible empty, list of strings
     * @see #stringListToString(List)
     */
    private static @NonNull List<String> parseStringList(@NonNull String str) {
        // escape special chars (in particular the comma)
        return Arrays.stream(str.split(SET_DELIMITER)).map(SettingsConverter::decodeString)
                .collect(Collectors.toCollection(ArrayList::new));
    }

    /**
     * @param seq a string list
     * @return the strings concatenated with {@link #SET_DELIMITER}
     */
    private static @NonNull String stringListToString(@NonNull List<String> seq) {
        // escape special chars (in particular the comma)
        return seq.stream().map(SettingsConverter::encodeString)
                .collect(Collectors.joining(SET_DELIMITER));
    }

    public boolean isInitialized() {
        return properties != null;
    }

    // Legacy Properties-based Settings API: kept for loading .key/.props settings sections.
    @Override
    public void readSettings(Properties props) {
        propertyEntries.forEach(it -> {
            String value = props.getProperty(it.getKey());
            if (value != null) {
                it.parseFrom(value);
            }
        });
    }

    // Legacy Properties-based Settings API: kept for loading .key/.props settings sections.
    @Override
    public void writeSettings(Properties props) {
        for (PropertyEntry<?> entry : propertyEntries) {
            props.setProperty("[" + category + "]" + entry.getKey(), entry.value());
        }
    }


    @Override
    public void readSettings(Configuration props) {
        var cat = props.getSection(category);
        if (cat == null)
            return;
        propertyEntries.forEach(it -> {
            final Object stored = cat.get(it.getKey());
            if (stored == null) {
                // a property without a stored value keeps its default
                return;
            }
            final var value = it.fromObject(stored);
            if (value != null) {
                properties.put(it.getKey(), value);
            }
        });
    }

    @Override
    public void writeSettings(Configuration props) {
        var cat = props.getOrCreateSection(category);
        propertyEntries.forEach(it -> {
            cat.set(it.getKey(), it.get());
        });
    }

    protected PropertyEntry<Double> createDoubleProperty(
            @UnderInitialization AbstractPropertiesSettings this, String key, double defValue) {
        PropertyEntry<Double> pe = new DefaultPropertyEntry<>(key, defValue, parseDouble,
            (it) -> ((Number) it).doubleValue());
        propertyEntries.add(pe);
        return pe;
    }

    protected PropertyEntry<Integer> createIntegerProperty(
            @UnderInitialization AbstractPropertiesSettings this, String key, int defValue) {
        // A stored numeric value may deserialize as Integer or Long depending on its magnitude and
        // the settings format, so accept any Number rather than assuming a particular boxed type.
        PropertyEntry<Integer> pe = new DefaultPropertyEntry<>(key, defValue, parseInt,
            (it) -> Math.toIntExact(((Number) it).longValue()));
        propertyEntries.add(pe);
        return pe;
    }

    protected PropertyEntry<Float> createFloatProperty(
            @UnderInitialization AbstractPropertiesSettings this, String key, float defValue) {
        PropertyEntry<Float> pe = new DefaultPropertyEntry<>(key, defValue, parseFloat,
            (it) -> ((Number) it).floatValue());
        propertyEntries.add(pe);
        return pe;
    }

    protected PropertyEntry<String> createStringProperty(
            @UnderInitialization AbstractPropertiesSettings this, String key, String defValue) {
        PropertyEntry<String> pe =
            new DefaultPropertyEntry<>(key, defValue, id -> id, Object::toString);
        propertyEntries.add(pe);
        return pe;
    }

    protected PropertyEntry<Boolean> createBooleanProperty(
            @UnderInitialization AbstractPropertiesSettings this, String key, boolean defValue) {
        PropertyEntry<Boolean> pe =
            new DefaultPropertyEntry<>(key, defValue, parseBoolean, (it) -> (Boolean) it);
        propertyEntries.add(pe);
        return pe;
    }

    @SuppressWarnings("unchecked") // the converter receives a raw Object from the Properties
    // storage; its runtime type is a Collection<String> as produced by parseStringSet
    protected PropertyEntry<Set<String>> createStringSetProperty(
            @UnderInitialization AbstractPropertiesSettings this, String key, String defValue) {
        PropertyEntry<Set<String>> pe = new DefaultPropertyEntry<>(key, parseStringSet(defValue),
            AbstractPropertiesSettings::parseStringSet,
            AbstractPropertiesSettings::stringSetToString,
            (it) -> new LinkedHashSet<>((Collection<String>) it));
        propertyEntries.add(pe);
        return pe;
    }

    /**
     * Creates a string list property.
     *
     * @param key the key value of this property inside {@link Properties} instance
     * @param defValue a default value
     * @return returns a {@link PropertyEntry}
     */
    @SuppressWarnings("unchecked") // the converter receives a raw Object from the Properties
    // storage; its runtime type is a List<String> as produced by parseStringList
    protected PropertyEntry<List<String>> createStringListProperty(
            @UnderInitialization AbstractPropertiesSettings this, @NonNull String key,
            @Nullable String defValue) {
        PropertyEntry<List<String>> pe = new DefaultPropertyEntry<>(key,
            parseStringList(Objects.requireNonNull(defValue,
                "string list property requires a default value")),
            AbstractPropertiesSettings::parseStringList,
            AbstractPropertiesSettings::stringListToString, it -> (List<String>) it);
        propertyEntries.add(pe);
        return pe;
    }


    public interface PropertyEntry<T> {
        String getKey();

        void parseFrom(String value);

        void set(T value);

        T get();

        default void update() {
            set(get());
        }

        String value();

        T fromObject(@Nullable Object o);
    }


    class DefaultPropertyEntry<T> implements PropertyEntry<T> {
        private final String key;
        private final T defaultValue;
        private final Function<String, T> convert;
        private final Function<T, String> toString;

        private final Function<Object, T> fromObject;

        private DefaultPropertyEntry(String key, T defaultValue, Function<String, T> convert,
                Function<Object, T> fromObject) {
            this(key, defaultValue, convert, Objects::toString, fromObject);
        }

        private DefaultPropertyEntry(String key, T defaultValue, Function<String, T> convert,
                Function<T, String> toString, Function<Object, T> fromObject) {
            this.key = key;
            this.defaultValue = defaultValue;
            this.convert = convert;
            this.toString = toString;
            this.fromObject = fromObject;
        }

        @Override
        public String getKey() {
            return key;
        }

        @Override
        public void parseFrom(String value) {
            set(convert.apply(value));
        }

        @Override
        public void set(T value) {
            T old = get();
            // only store non-null values
            if (value != null) {
                properties.put(key, value);
                firePropertyChange(key, old, value);
            }
        }

        @Override
        @SuppressWarnings("unchecked") // the value was put with type T via set(); Properties
        // exposes it back as Object
        public T get() {
            var v = properties.getOrDefault(key, defaultValue);
            if (v == null) {
                return defaultValue;
            } else {
                return (T) v;
            }
        }

        @Override
        public String value() {
            var v = get();
            if (v == null) {
                return toString.apply(defaultValue);
            } else {
                return toString.apply(v);
            }
        }

        /**
         * Delegates to the property-specific conversion function injected by the {@code
         * create*Property} factories. The null semantics live in that function: null passes
         * through for {@code String}/{@code Boolean}/{@code List} properties (the caller ignores
         * the {@code null} result) but crashes for numeric/collection ones. This matches main's
         * behavior exactly; no single annotation can express it uniformly (widening the function
         * type to {@code Function<@Nullable Object, T>} is rejected against the lambdas that cast
         * the argument, and guarding the null would turn main's null-tolerant pass-through into a
         * fatal error).
         */
        @Override
        @SuppressWarnings({ "NullAway", "argument.type.incompatible" })
        public T fromObject(@Nullable Object o) {
            return fromObject.apply(o);
        }
    }
}
