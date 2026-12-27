# Substitution-rule archive — experimental format `aleph_ir.subst-exp/v1`

AuthorityEffect: None. This is an opt-in experiment format. It is not
the production Ball format (`ball-nf/v1`), not a second production
pipeline, and no result in this folder promotes it to one.

All JSON is canonicalized with the production owner's serialization
(`aleph_ir.production.dumps`: UTF-8, `ensure_ascii=False`, separators
`(",", ":")`, keys sorted). Numbers in trees are integers. There is no
bit packing, so there is no padding; a truncated archive is a JSON
parse failure and must refuse, never decode partially.

## Archive

```
{ "schema": "aleph_ir.subst-exp/v1",
  "authority_effect": "None",
  "encoding": "subst",
  "declaration_count": <int>,            // must equal len(declarations)
  "rules": [ <template tree>, ... ],     // the rule dictionary, charged once
  "declarations": [ <decl>, ... ] }      // in reference order
```

## Declaration

A production canonical record (`aleph_ir.production.canon_record`,
fields `schema_version, module, source_file, name, kind,
level_params, type_tree, body_tree, type_binders, body_binders,
deps_type, deps_body, extra`) with `type_tree`/`body_tree` removed and
replaced by:

```
"decl" = { ...every other canonical field, unchanged...,
           "type": <treeEnc>,
           "body": <treeEnc> | null }
```

Non-tree fields are stored literally, exactly as the production DAG
archive stores them. Binder names appear only inside
`type_binders`/`body_binders`; trees are de Bruijn and carry no binder
names, so no encoding in this experiment can infer binder identity
from spellings.

## Tree encoding

```
<treeEnc> = {"l": <tree>}                          // literal (escape)
          | {"r": <rule index>, "res": [<tree>, ...]}  // rule + ordered residuals
```

`<tree>` is the exporter's tree encoding (tagged JSON arrays; tags
`@`, `lam`, `pi`, `let`, `proj`, `c`, `v`, `sort`, `nat`, `str`,
`fvar`, `mvar`, `invalid`). Residuals are literal trees: rule
application is not recursive.

## Rules

A rule is a template tree: a tree that may contain hole nodes
`["hole", <name>]` in child positions. Child positions by tag
(the owner's table, `aleph_ir.ir.CHILD_POS`):

| tag    | child positions |
|--------|-----------------|
| `@`    | 1, 2            |
| `lam`  | 2, 3            |
| `pi`   | 2, 3            |
| `let`  | 2, 3, 4         |
| `proj` | 3               |

All other positions are scalar/metadata positions and are copied
verbatim; a `["hole", ...]`-shaped value in a metadata position is
data, not a hole.

The **ordered residuals** of a rule are the substitution images for
its holes in first-occurrence traversal order (traverse the template
in index order, descending into child positions; record each hole
name the first time it occurs). `res` must have exactly one image per
distinct hole name, in that order.

## Decoding

1. Refuse unless `schema` and `encoding` match and
   `declaration_count` equals the number of declarations.
2. For `{"l": tree}`: the tree is the value; charge its node count
   against the expansion budget.
3. For `{"r": i, "res": [...]}`: refuse if `i` is out of range or the
   residual count differs from the rule's distinct hole count.
   Substitute: replace each hole node in a child position (or at the
   root) by a deep copy of its image; copy metadata positions
   verbatim. Charge the reconstructed tree's node count against the
   budget; refuse on over-budget expansion.
4. Rebuild each record (canonical fields, `type_tree`, `body_tree`)
   and emit records in archive order. Decoding either produces the
   full record list or refuses; there is no partial output.

Node count of a tree = 1 per scalar, and for an array 1 + the node
counts of its array elements (the Python decoder's convention; an
independent decoder may use its own budget accounting, which is an
internal safety limit, not part of the format).

## Verification

Verification is a separate step from decoding: compare the decoded
records against the reference canonical records **in order, field by
field** (all 13 canonical fields). Report count mismatches and, per
record, the exact fields that differ. A decoder's own round-trip is
not independent verification; the independent implementation is the
Rust `aleph-ir-subst-verify` binary in `src/alephir`, written from
this document.

Canonical-record equality is not source-byte equality and is not Lean
kernel replay. The exporter erases binder names inside trees,
`Expr.mdata` payloads, and metavariable identity (see
`aleph_ir.production.ERASED_BY_EXPORT`); those fields are outside
every claim made here.
