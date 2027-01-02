/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang;

import java.util.Collections;
import java.util.LinkedHashMap;
import java.util.Map;
import java.util.Objects;

import de.uka.ilkd.key.logic.op.LocationVariable;

import org.key_project.util.collection.ImmutableList;

/**
 * Snapshot information for a JML ghost label.
 *
 * @param label the ghost label name
 * @param snapshots map from each program variable to its snapshot variable at the label
 * @param parameterSnapshots snapshot variables for the method parameters in declaration order
 */
public record GhostLabelSpec(String label, Map<LocationVariable, LocationVariable> snapshots,
        ImmutableList<LocationVariable> parameterSnapshots) {
    public GhostLabelSpec {
        Objects.requireNonNull(label, "label");
        Objects.requireNonNull(snapshots, "snapshots");
        if (parameterSnapshots == null) {
            parameterSnapshots = ImmutableList.nil();
        }
        snapshots = Collections.unmodifiableMap(new LinkedHashMap<>(snapshots));
    }

    public GhostLabelSpec(String label, Map<LocationVariable, LocationVariable> snapshots) {
        this(label, snapshots, ImmutableList.nil());
    }
}
