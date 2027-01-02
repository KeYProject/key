/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.smt;

import java.util.ArrayList;
import java.util.List;
import java.util.Objects;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Simple routine to prettyprint an SMT2 input.
 * <p>
 * This is not specific to KeY at all.
 * <p>
 * However, it is rather pragmatic and I cannot guarantee that it works correctly on all SMTLib2
 * input.
 * <p>
 * Use the static method {@link #indent(String)} to obtain a nice indented version of your
 * SMTLib2-code.
 *
 * @author Mattias Ulbrich
 */
@NullMarked
public abstract class SMTBeautifier {

    private SMTBeautifier() {
    }

    // A kind of "int*" in Java.
    private static class MutableInt {
        private int val;
    }

    // An element is either a single string or a list of elements
    private static class Element {
        private @Nullable String head;
        private @Nullable List<Element> children;

        public int length() {
            int result = 0;
            if (head != null) {
                result += head.length();
            }
            final List<Element> children = this.children;
            if (children != null) {
                for (Element child : children) {
                    result += child.length();
                }
                result += 2 + children.size(); // "(", ")" and spaces
            }
            return result;
        }

        @Override
        public String toString() {
            if (head != null) {
                return head;
            } else {
                // an element without a head always carries children (see parseParen)
                return Objects.requireNonNull(children, "children").toString();
            }
        }

        public boolean hasComments() {
            return isComment()
                    || (children != null && children.stream().anyMatch(Element::hasComments));
        }

        public boolean isComment() {
            return (head != null && head.startsWith(";"));
        }

        public boolean lastChildIsComment() {
            return children != null && !children.isEmpty()
                    && children.get(children.size() - 1).isComment();
        }
    }

    /**
     * Indent a piece of SMTLib2-code.
     * <p>
     * Each line consists of some initial spaces and then at most 80 characters (not counting spaces
     * again).
     * <p>
     * The code may crash with some {@link IndexOutOfBoundsException} or
     * {@link NullPointerException} if invoked on illegal smt code.
     *
     * @param smtCode the code to indent.
     * @return a string representation equivalent to the input
     */
    public static String indent(String smtCode) {
        return indent(smtCode, 80);
    }

    /**
     * Indent a piece of SMTLib2-code.
     * <p>
     * Each line consists of some initial spaces and then at most lineLength characters (not
     * counting spaces again).
     * <p>
     * The code may crash with some {@link IndexOutOfBoundsException} or
     * {@link NullPointerException} if invoked on illegal smt code.
     *
     * @param smtCode the code to indent.
     * @param lineLength the number of characters per line, > 0
     * @return a string representation equivalent to the input
     */
    public static String indent(String smtCode, int lineLength) {
        MutableInt pos = new MutableInt();
        StringBuilder sb = new StringBuilder();
        Element element = parse(smtCode, pos);
        while (element != null) {
            sb.append(prettyPrint(element, 1, lineLength)).append("\n");
            element = parse(smtCode, pos);
        }
        return sb.toString();
    }

    private static @Nullable Element parse(String s, MutableInt pos) {
        while (pos.val < s.length()) {
            switch (s.charAt(pos.val)) {
                case ' ':
                case '\t':
                case '\r':
                case '\n':
                    break;

                case '(':
                    return parseParen(s, pos);

                case '|':
                    int start = pos.val;
                    pos.val++;
                    while (s.charAt(pos.val) != '|') {
                        pos.val++;
                    }
                    Element result = new Element();
                    pos.val++;
                    result.head = s.substring(start, pos.val);
                    return result;

                case ';':
                    start = pos.val;
                    pos.val++;
                    while (pos.val < s.length() && s.charAt(pos.val) != '\n') {
                        pos.val++;
                    }
                    result = new Element();
                    result.head = s.substring(start, pos.val);
                    pos.val++;
                    return result;

                default:
                    start = pos.val;
                    pos.val++;
                    while (pos.val < s.length() && " \t\n();|".indexOf(s.charAt(pos.val)) == -1) {
                        pos.val++;
                    }
                    result = new Element();
                    result.head = s.substring(start, pos.val);
                    return result;
            }
            pos.val++;
        }
        // no further element
        return null;
    }

    private static Element parseParen(String s, MutableInt pos) {
        assert s.charAt(pos.val) == '(';
        Element result = new Element();
        final List<Element> children = new ArrayList<>();
        result.children = children;
        pos.val++;
        while (pos.val < s.length() && s.charAt(pos.val) != ')') {
            children.add(Objects.requireNonNull(parse(s, pos), "unexpected end of the element"));
            while (pos.val < s.length() && Character.isWhitespace(s.charAt(pos.val))) {
                pos.val++;
            }
        }
        pos.val++;
        return result;
    }

    private static CharSequence prettyPrint(Element element, int indent, int lineLength) {
        if (element.head == null) {
            StringBuilder sb = new StringBuilder("(");
            boolean oneLine = (element.length() < lineLength) && !element.hasComments();
            boolean first = true;
            // an element without a head always carries children (see parseParen)
            List<Element> children = Objects.requireNonNull(element.children, "children");
            for (Element child : children) {
                if (first) {
                    first = false;
                } else {
                    if (oneLine) {
                        sb.append(" ");
                    } else {
                        sb.append("\n");
                        sb.append("  ".repeat(indent));
                    }
                }
                sb.append(prettyPrint(child, indent + 1, lineLength));
            }
            if (element.lastChildIsComment()) {
                // was a bug: if comment at end of SExpr, the ")" would be in comment
                sb.append("\n").append("  ".repeat(indent));
            }
            sb.append(")");
            return sb;

        } else {
            assert element.children == null : "Either head or children must be null";
            return element.head;
        }

    }
}
