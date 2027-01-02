/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.logic.label;

import org.key_project.logic.Name;
import org.key_project.util.collection.ImmutableList;

import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.*;

// JUnit initializes these fields per test (@BeforeEach); the Initialization Checker
// cannot see that lifecycle.
@SuppressWarnings("initialization.field.uninitialized")
class LabelCollectionTest {

    private LabelCollection collection;
    private ParameterlessTermLabel paramA;
    private ParameterlessTermLabel paramB;

    @BeforeEach
    void setup() {
        paramA = new ParameterlessTermLabel(new Name("A"));
        paramB = new ParameterlessTermLabel(new Name("B"));
        final TermLabel[] labels = {
            paramA,
            paramB,
        };
        this.collection = new LabelCollection(ImmutableList.of(labels));
    }


    @Test
    void addSuccess() {
        assertFalse(collection.isModified(), "Initial collection should not be marked as modified");
        final int oldSize = collection.getLabels().size();
        ParameterlessTermLabel label = new ParameterlessTermLabel(new Name("C"));
        collection.add(label);
        assertTrue(collection.isModified());
        assertTrue(collection.contains(label));
        assertTrue(collection.getLabels().size() == oldSize + 1);
    }

    void addFail() {
        assertFalse(collection.isModified(), "Initial collection should not be marked as modified");
        final int oldSize = collection.getLabels().size();
        collection.add(paramA);
        assertFalse(collection.isModified());
        assertTrue(collection.contains(paramA));
        assertTrue(collection.getLabels().size() == oldSize);
    }

    @Test
    void removeSuccess() {
        assertFalse(collection.isModified(), "Initial collection should not be marked as modified");

        final int oldSize = collection.getLabels().size();
        collection.remove(paramB);
        assertTrue(collection.isModified());
        assertFalse(collection.contains(paramB));
        assertTrue(collection.getLabels().size() == oldSize - 1);
    }

    @Test
    void removeFail() {
        assertFalse(collection.isModified(), "Initial collection should not be marked as modified");

        final int oldSize = collection.getLabels().size();
        ParameterlessTermLabel label = new ParameterlessTermLabel(new Name("C"));
        assertFalse(collection.contains(label));
        collection.remove(label);
        assertFalse(collection.isModified());
        assertFalse(collection.contains(label));
        assertTrue(collection.getLabels().size() == oldSize);
    }

    @Test
    void removeIfSuccess() {
        assertFalse(collection.isModified(), "Initial collection should not be marked as modified");

        final int oldSize = collection.getLabels().size();
        collection.removeIf(l -> l.getClass() == ParameterlessTermLabel.class);
        assertTrue(collection.isModified());
        assertFalse(collection.contains(paramA));
        assertFalse(collection.contains(paramB));
        assertTrue(collection.getLabels().size() == oldSize - 2);
    }

    @Test
    void removeIfFail() {
        assertFalse(collection.isModified(), "Initial collection should not be marked as modified");

        final int oldSize = collection.getLabels().size();
        ParameterlessTermLabel label = new ParameterlessTermLabel(new Name("C"));
        assertFalse(collection.contains(label));
        collection.removeIf(l -> l.name().toString().equals("C"));
        assertFalse(collection.isModified());
        assertFalse(collection.contains(label));
        assertTrue(collection.getLabels().size() == oldSize);
    }

    @Test
    void getFirst() {
        assertFalse(collection.isModified(), "Initial collection should not be marked as modified");
        assertEquals(collection.getFirst(ParameterlessTermLabel.class), paramA);
    }
}
