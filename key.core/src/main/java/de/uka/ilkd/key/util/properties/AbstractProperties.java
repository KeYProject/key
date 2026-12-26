/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.util.properties;


import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.Map;
import java.util.Set;

import org.key_project.util.Properties;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

@NullMarked
public abstract class AbstractProperties implements Properties {

    private final Map<Property<?>, Set<PropertyListener>> listenerMap =
        new IdentityHashMap<>();

    private final Set<PropertyListener> globalListeners =
        new HashSet<>();

    @Override
    public void addPropertyListener(@Nullable Property<?> property, PropertyListener listener) {
        if (property == null) {
            globalListeners.add(listener);
        } else {
            Set<PropertyListener> list =
                listenerMap.computeIfAbsent(property, k -> new HashSet<>());
            list.add(listener);
        }
    }

    @Override
    public void removePropertyListener(@Nullable Property<?> property, PropertyListener listener) {
        if (property == null) {
            globalListeners.remove(listener);
        } else {
            Set<PropertyListener> list = listenerMap.get(property);
            if (list != null) {
                list.remove(listener);
            }
        }
    }

    @Override
    public void removePropertyListener(PropertyListener listener) {
        globalListeners.remove(listener);
        for (Set<PropertyListener> list : listenerMap.values()) {
            list.remove(listener);
        }
    }

    // key.util's Properties declares the listener with a nullable value although Property's type
    // variable is non-null bounded, which EISOP cannot reconcile
    @SuppressWarnings({ "type.argument.type.incompatible", "type.arguments.not.inferred" })
    protected <T> void firePropertyChange(Property<T> property, @Nullable T oldValue,
            @Nullable T newValue) {
        if (oldValue == null || !oldValue.equals(newValue)) {
            Set<PropertyListener> list = listenerMap.get(property);
            if (list != null) {
                for (PropertyListener listener : list) {
                    listener.propertyChanged(property, oldValue, newValue);
                }
            }
            for (PropertyListener listener : globalListeners) {
                listener.propertyChanged(property, oldValue, newValue);
            }
        }
    }


    @Override
    public abstract Properties clone();
}
