/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package org.key_project.key.llm;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The HTTP client must set connect and response timeouts, so a stalled LLM endpoint cannot block
 * a dispatcher thread forever.
 */
class DefaultChatCompletionsClientTest {

    @Test
    void requestConfigSetsConnectAndResponseTimeouts() {
        var config = DefaultChatCompletionsClient.requestConfig();
        assertNotNull(config.getConnectTimeout());
        assertNotNull(config.getConnectionRequestTimeout());
        assertNotNull(config.getResponseTimeout());
        assertTrue(config.getConnectTimeout().toMilliseconds() > 0);
        assertTrue(config.getConnectTimeout().toMilliseconds() <= 60_000,
            "connect timeout should be short, was " + config.getConnectTimeout());
        assertTrue(config.getResponseTimeout().toMilliseconds() > 0);
        assertTrue(config.getResponseTimeout().toMilliseconds() <= 10 * 60_000,
            "response timeout must bound a stalled endpoint, was "
                + config.getResponseTimeout());
    }
}
