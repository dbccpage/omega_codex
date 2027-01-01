# OEGOV003: authenticated stored meeting directory

AuthorityEffect: None.

Base: `d4f0c763c4bf692436b8e503848f84cf8e39addd`.

The existing council API and recorded-decisions page gain a bounded directory of
stored sessions. The host operator credential authorizes the same database-wide
visibility as opening a session by ID. Removing a profile or fixture runner does
not remove its historical meetings from this directory. Legacy sessions are
included; opening a contextless session keeps the existing typed refusal.

GET `/api/councils/meetings` accepts a canonical integer `limit` from 1 through 50
(default 20) and an optional exact session-ID `cursor`. Unknown or repeated query
parameters refuse. The store selects at most `limit + 1` metadata rows in SQLite
BINARY session-ID order, strictly after the cursor. A next cursor is the last
returned ID only when the extra row proves more entries exist. Under the existing
ASCII identifier grammar, in-memory storage has the same ordering. The cursor is a navigation position, not a
credential, and does not need to identify a currently existing row.

Pages contain only session ID, council name, topic and storage revision, plus the
next cursor and authority ceiling. They do not load the potentially large fixture
or decision histories. Malformed selected metadata refuses the whole page;
corrupt opaque histories remain discoverable and are refused by the existing full
GET when opened. Directory inclusion is not evidence that a meeting's contents
or decision have been validated. No status, outcome or seal is inferred here.

Pagination is not a database snapshot across requests. Changing a row's metadata
does not move its ID. Insertions after the cursor may appear on later pages;
insertions at or before it require refreshing from the beginning. No offset,
total-count, new timestamp or secondary catalogue is introduced.

The browser sends a fresh credential for each page and clears it before dispatch.
Rows use literal text. Selecting a row fills the existing open form, clears the
old decision/credential/action targets and invalidates older decision responses.
It makes no automatic session or fixture request. The operator opens the selected
session with a fresh credential. Directory requests update only the directory;
they do not replace an already opened decision. Failed or pending page requests
clear stale rows and navigation state.

## Targeted verification

An authenticated real-SQLite API control returned HTTP 404 for the missing
directory before implementation (Python 3.12.10 / pytest 8.3.5, exit 1).
No full canonical CI, hosted dispatch or live provider run.

The missing browser binder failed before implementation with Node v25.3.0,
`node --test omega_engine_governance/tests/frontend/council_directory.test.cjs`,
exit 1. A second named case reproduced a navigation defect: selecting a row while
an older full-record read was pending left Open disabled. The shared display
generation now releases the old read button, and only the current read may change
its button in completion. The test also requires the old completion not to unlock
a newer pending read.

```text
node --test omega_engine_governance/tests/frontend/council_directory.test.cjs omega_engine_governance/tests/frontend/council_decisions.test.cjs
```

That targeted Node v25.3.0 run passed all 117 cases (34 directory and 83 adjacent
page controls), exit 0. These are isolated DOM/transport checks, not browser
automation or evidence of deployed service availability. The pending-read RED
used `--test-name-pattern="selected directory row can open while older decision read is pending without losing button custody"`
on the new directory test file and exited 1 before the fix.

```text
py -3.12 -m pytest omega_engine_governance/tests/integration/test_council_session_directory.py -q -o addopts= --basetemp C:/Users/a343o/AppData/Local/Temp/oegov-directory-green-20261011
```

The new integration file passed all 36 cases with Python 3.12.10 / pytest 8.3.5,
exit 0. A SQLite authorizer denied reads of all session columns except the four
metadata fields; the directory still worked. Tests also bound ordering to a
literal legal-ID list, checked SQL/memory/API agreement and unchanged session,
event and outbox rows, and distinguished metadata corruption from opaque fixture
corruption. Empty historical council/topic strings remain empty. Metadata limits
are 1,024 UTF-8 bytes for council names and 4,096 for topics, with existing ID and
stored-revision rules. Lookahead metadata is validated as part of the selected
page even when that extra row is not returned.

An in-memory mutation changed the production SQL continuation from
`session_id COLLATE BINARY > ?` to `session_id COLLATE BINARY >= ?`:

```text
py -3.12 C:/Users/a343o/.codex/visualizations/2026/10/11/01a12870-b97e-7013-bcc7-bfc551d77299/directory-keyset-mutation.py
```

The real API/SQLite continuation repeated the prior boundary row and failed the
store comparison, exit 1. The named
`test_binary_keyset_pages_match_sqlite_memory_and_public_api` node then passed
with `py -3.12 -m pytest`, `-o addopts= -q` and an owned recovery basetemp, exit 0.
The SQLite source SHA-256 before and after was
`2681c6673e07967ac72731e74ec68d59dc297ca2595d54f2fe03bca19196b59b`.

Two Codex reviewers reported no remaining actionable findings. One reviewed the
entire delta independently; the frontend test author separately reviewed the
production/backend-test/document changes and excluded its own test file from
that independent verdict. The API and browser controls are local finite evidence,
not a deployment or a completed OEGOV epic.
