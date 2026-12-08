/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package edu.kit.kastel.formal.mixfix;

/**
 * Very simple sample implementation for a rule which matches certain strings.
 */
public class NaturalNumberRule implements MixFixRule<String, String> {

    @Override
    public boolean isLeftRecursive() {
        return false;
    }

    @Override
    public ADTList<ParseContext<String, String>> parse(
            ParseContext<String, String> context, int minBinding) {
        DebugLog.enter(context, minBinding);

        String t = context.getCurrentToken();

        if (t.matches("[0-9]+")) {
            context = context.consumeToken();
            context = context.setResult(t);
            DebugLog.leave(context);
            return ADTList.singleton(context);
        } else {
            DebugLog.leave("nil");
            return ADTList.nil();
        }
    }
}
