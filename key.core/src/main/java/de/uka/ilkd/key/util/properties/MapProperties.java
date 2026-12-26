/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.util.properties;

import java.util.IdentityHashMap;

import org.key_project.util.Properties;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

@NullMarked
public class MapProperties extends AbstractProperties {

    private final IdentityHashMap<Object, Object> map;

    public MapProperties() {
        map = new IdentityHashMap<>();
    }

    public MapProperties(int expectedSize) {
        map = new IdentityHashMap<>(expectedSize);
    }

    @SuppressWarnings("unchecked")
    public MapProperties(MapProperties original) {
        map = (IdentityHashMap<Object, Object>) original.map.clone();
    }

    /*
     * (non-Javadoc)
     *
     * @see jatc.util.Properties#put(jatc.util.MapProperties.Property, T)
     */
    @Override
    // key.util's Properties declares a nullable value although Property's type variable is
    // non-null bounded, which EISOP cannot reconcile
    @SuppressWarnings({ "type.argument.type.incompatible", "type.arguments.not.inferred",
        "argument.type.incompatible" })
    public <T> void put(Property<T> property, @Nullable T value) {
        T oldValue = get(property);
        // double check typing
        property.getType().cast(value);
        map.put(property, value);
        firePropertyChange(property, oldValue, value);
    }

    /*
     * (non-Javadoc)
     *
     * @see jatc.util.Properties#get(jatc.util.MapProperties.Property)
     */
    @Override
    public <T> @Nullable T get(Property<T> property) {
        return property.getType().cast(map.get(property));
    }

    @Override
    public String toString() {
        return map.toString();
    }

    /*
     * (non-Javadoc)
     *
     * @see jatc.util.Properties#remove(jatc.util.MapProperties.Property)
     */
    @Override
    public <T> void remove(Property<T> property) {
        map.remove(property);
    }


    @Override
    public Properties clone() {
        return new MapProperties(this);
    }


    @Override
    public int size() {
        return map.size();
    }
}
