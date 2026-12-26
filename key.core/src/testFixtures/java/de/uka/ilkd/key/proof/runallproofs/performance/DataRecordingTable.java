/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.performance;

import java.io.File;
import java.io.FileNotFoundException;
import java.io.FileOutputStream;
import java.io.PrintWriter;
import java.nio.charset.StandardCharsets;

import org.jspecify.annotations.NonNull;

/**
 * A table in which data is stored during a {@link RunAllProofsTestWithComputeCostProfiling} test
 * run.
 */
public class DataRecordingTable implements AutoCloseable {

    /**
     * @param description
     *        A description of the data stored in the table.
     */
    DataRecordingTable(@NonNull File location, String @NonNull [] columns, String description) {
        this.location = location;
        this.columns = columns;

        boolean exists = location.exists();

        try {
            w = new PrintWriter(new FileOutputStream(location, true /* append = true */), false,
                StandardCharsets.UTF_8);
            if (!exists) {
                // First line will be the table description
                w.println("# " + description);
                // Second line will be a list of columns.
                StringBuilder sb = new StringBuilder("#");
                for (String s : columns) {
                    sb.append(" ").append(s);
                }
                w.println(sb);
            }
        } catch (FileNotFoundException e) {
            throw new RuntimeException(e);
        }
    }

    private final @NonNull PrintWriter w;

    @Override
    public void close() {
        // PrintWriter.close() declares no checked exception, so 'throws Exception' (which javac
        // treated as "could throw InterruptedException") was unnecessary; keeping it tripped the
        // 'try' lint at every try-with-resources use site.
        w.close();
    }

    /**
     * The file to which the recorded data is written.
     */
    final @NonNull File location;

    /**
     * The table columns.
     */
    final String @NonNull [] columns;

    public void writeComment(String comment) {
        w.println("# " + comment);
    }

    /*
     * Write a row to the table file. Column entries are specified via map, which maps: columnName
     * -> columnValue
     */
    public void writeRow(Object @NonNull... lineData) {
        if (lineData.length != columns.length) {
            throw new RuntimeException(
                "Incorrect number of column values specified.\n" + "Expected: " + columns.length
                    + "\n" + "Actual number of columns specified: " + lineData.length);
        }

        /*
         * Start each line with one space so that they are indented at the same level as comments,
         * starting with "#".
         */
        StringBuilder line = new StringBuilder(" ");

        for (int i = 0; i < lineData.length; i++) {
            line.append(String.format(" %1$" + columns[i].length() + "s", lineData[i]));
        }

        w.println(line);
    }

}
