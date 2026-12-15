/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java;

import com.github.javaparser.ast.Modifier;
import com.github.javaparser.ast.jml.doc.JmlDoc;
import com.github.javaparser.printer.DefaultPrettyPrinterVisitor;
import com.github.javaparser.printer.configuration.PrinterConfiguration;

/**
 * Pretty printer for the Java AST. JMLtk's own visitors print JML contracts and clauses; this
 * class only preserves raw JML documents and JML modifiers.
 *
 * @author Alexander Weigl
 * @version 1 (3/30/26)
 */
public class SpecialJavaPrinter extends DefaultPrettyPrinterVisitor {
    public SpecialJavaPrinter(PrinterConfiguration configuration) {
        super(configuration);
    }

    @Override
    public void visit(JmlDoc n, Void arg) {
        printer.print(n.getContent());
    }

    @Override
    public void visit(Modifier n, Void arg) {
        var isJML = n.getKeyword() instanceof Modifier.DefaultKeyword kw
                && kw.toString().startsWith("JML_");
        if (!(n.getKeyword() instanceof Modifier.DefaultKeyword)) {
            isJML = true;
        }

        if (isJML) {
            printer.print("/*@ ");
            printer.print(n.getKeyword().asString());
            printer.print("*/ ");
        } else {
            super.visit(n, arg);
        }
    }
}
