# Woland v010 adjacent label collapse

The `collapse` command takes the labels operation directly as its body, a nonempty array of nonempty strings. Each maximal run of equal neighboring labels contributes one label to `row.labels`. String comparison preserves Unicode code points, whitespace, and encounter order. The record stores the collapsed list.

For the historical v001 id, serialize the object with arity, input_colours, output_colour, and stage_sequence as compact sorted-key UTF-8 JSON. Hash those bytes with SHA-256 and prefix lowercase hex with `op_`. The runner derives trace membership and outcome counts independently, checks complete returned rows, and recomputes ids from their returned fields. `A` and `B` belong to the fixture.

The replay observation binds compact UTF-8 stdin with SHA-256. The reply id hashes the ASCII prefix `woland-connect-reply\n`, sorted-key compact UTF-8 JSON for the full reply, and a final LF. The source digest covers repository-relative Cargo.toml, Cargo.lock, then sorted src/**/*.rs. Each path is followed by NUL, LF-normalized content, and NUL.

**Supports** collapsing adjacent repetitions and preserving distinct neighbors and separated repeats.

**Does not support** a global operad simplifier or an inference about NEXT-W-1.

**Narrowest defensible claim** The three-label bounded suite checks every word of lengths one through seven. The separate v001 replay checks the three recorded ids in order.

**Next test** the unbuilt v011 template gate.
