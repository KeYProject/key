/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.util;

import java.io.IOException;
import java.io.InputStream;
import java.net.URI;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Enumeration;
import java.util.List;
import java.util.NoSuchElementException;
import java.util.Objects;
import java.util.zip.ZipEntry;
import java.util.zip.ZipException;
import java.util.zip.ZipFile;

import de.uka.ilkd.key.proof.io.consistency.FileRepo;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;


/**
 * Allows to iterate a zip file to return all matching entries as InputStreams.
 *
 * @author MU
 */


@NullMarked
public class ZipFileCollection implements FileCollection, AutoCloseable {
    private static final Logger LOGGER = LoggerFactory.getLogger(ZipFileCollection.class);

    private final Path path;
    private ZipFile zipFile;

    public ZipFileCollection(Path path) throws IOException {
        this.path = path;
        try {
            zipFile = new ZipFile(path.toFile());
        } catch (ZipException ex) {
            throw new IOException("can't open " + path + ": " + ex.getMessage(), ex);
        }
    }


    /**
     * {@inheritDoc}
     * <p>
     * In contrast to the interface contract, {@code null} (meaning "all files") is not supported
     * by this implementation and results in a {@link NullPointerException}; the walker always
     * filters on the given extensions.
     */
    @Override
    public Walker createWalker(@Nullable String[] extensions) throws IOException {
        if (extensions == null) {
            throw new NullPointerException("extensions");
        }
        return new Walker(extensions);
    }

    @Override
    public Walker createWalker(@Nullable String extension) throws IOException {
        return createWalker(new String[] { Objects.requireNonNull(extension, "extension") });
    }

    @Override
    public void close() throws IOException {
        zipFile.close();
    }

    public class Walker implements FileCollection.Walker {

        private final Enumeration<? extends ZipEntry> enumeration;
        private @Nullable ZipEntry currentEntry;
        private final List<String> extensions;

        public Walker(@Nullable String[] extensions) {
            assert extensions.length > 0;
            this.enumeration = zipFile.entries();
            this.extensions = new ArrayList<>();
            for (String extension : extensions) {
                this.extensions.add(Objects.requireNonNull(extension, "extension").toLowerCase());
            }
        }

        public InputStream openCurrent() throws IOException {
            final ZipEntry entry = currentEntry;
            if (entry == null) {
                throw new NoSuchElementException();
            } else {
                return zipFile.getInputStream(currentEntry);
            }
            return Objects.requireNonNull(zipFile.getInputStream(entry), "entry input stream");
        }

        @Override
        public InputStream openCurrent(@Nullable FileRepo fileRepo) throws IOException {
            if (currentEntry == null) {
                throw new NoSuchElementException();
            } else if (fileRepo != null) {
                // request an InputStream from the FileRepo
                URI uri = MiscTools.getZipEntryURI(zipFile, currentEntry.getName());
                return Objects.requireNonNull(fileRepo.getInputStream(uri.toURL()),
                    "input stream");
            } else {
                return openCurrent(); // fallback without FileRepo
            }
        }

        @Override
        public Path getCurrentLocation() {
            return path.resolve(Objects.requireNonNull(currentEntry, "current entry").toString());
        }

        public String getRelativeLocation() {
            return Objects.requireNonNull(currentEntry, "current entry").getName().toString();
        }

        public boolean step() {
            currentEntry = null;
            outer: while (enumeration.hasMoreElements()) {
                var entry = enumeration.nextElement();
                var name = entry.getName().toLowerCase();
                for (String extension : extensions) {
                    if (name.endsWith(extension)) {
                        currentEntry = entry;
                        break outer;
                    }
                }
            }
            return currentEntry != null;
        }

        public String getType() {
            return "zip";
        }
    }

    @Override
    public String toString() {
        return "ZipFileCollection[" + path + "]";
    }
}
