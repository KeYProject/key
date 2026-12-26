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

import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;


/**
 * Allows to iterate a zip file to return all matching entries as InputStreams.
 *
 * @author MU
 */


public class ZipFileCollection implements FileCollection, AutoCloseable {
    private static final Logger LOGGER = LoggerFactory.getLogger(ZipFileCollection.class);

    private final Path path;
    private @Nullable ZipFile zipFile;

    public ZipFileCollection(Path path) throws IOException {
        this.path = path;
        try {
            zipFile = new ZipFile(path.toFile());
        } catch (ZipException ex) {
            throw new IOException("can't open " + path + ": " + ex.getMessage(), ex);
        }
    }


    public Walker createWalker(String[] extensions) throws IOException {
        return new Walker(extensions);
    }

    public Walker createWalker(String extension) throws IOException {
        return createWalker(new String[] { extension });
    }

    @Override
    public void close() throws IOException {
        if (zipFile != null) {
            zipFile.close();
        }
    }

    public class Walker implements FileCollection.Walker {

        private final Enumeration<? extends ZipEntry> enumeration;
        private @Nullable ZipEntry currentEntry;
        private final List<String> extensions;

        public Walker(String[] extensions) {
            assert extensions.length > 0;
            this.enumeration = Objects.requireNonNull(zipFile).entries();
            this.extensions = new ArrayList<>();
            for (String extension : extensions) {
                this.extensions.add(extension.toLowerCase());
            }
        }

        public InputStream openCurrent() throws IOException {
            if (currentEntry == null || zipFile == null) {
                throw new NoSuchElementException();
            } else {
                InputStream res = zipFile.getInputStream(currentEntry);
                if (res == null) {
                    throw new NoSuchElementException();
                }
                return res;
            }
        }

        @Override
        public InputStream openCurrent(FileRepo fileRepo) throws IOException {
            ZipEntry entry = currentEntry;
            if (entry == null) {
                throw new NoSuchElementException();
            } else if (fileRepo != null) {
                // request an InputStream from the FileRepo
                URI uri = MiscTools.getZipEntryURI(Objects.requireNonNull(zipFile),
                    entry.getName());
                return fileRepo.getInputStream(uri.toURL());
            } else {
                return openCurrent(); // fallback without FileRepo
            }
        }

        @Override
        public Path getCurrentLocation() {
            if (currentEntry == null) {
                throw new NoSuchElementException();
            }
            return path.resolve(currentEntry.toString());
        }

        public String getRelativeLocation() {
            if (currentEntry == null) {
                throw new NoSuchElementException();
            }
            return currentEntry.getName().toString();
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
