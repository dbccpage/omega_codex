#!/usr/bin/env python3
"""Reconcile the Projection Obstruction crosswalk against its ledger snippets.

AuthorityEffect: None. GenesisEffect: None.

The authoritative definition of PROMOTED (26 rows, neither 0 nor 28) is
PROMOTION_POLICY.md in this directory; this checker parses its
machine-readable identity block and fails closed if the policy file or
block is missing, unparseable, internally duplicated, or disagrees with
the TSV in either direction.

Checks (fail-closed, exit 1 on any failure):
  1. Identity uniqueness: (source_path, claim_id) occurs exactly once
     across all TSV rows. Duplicate keys are named, never overwritten.
  2. Row partition: 1175 = 217 atlas paper claims + 807 current-Discovery
     declarations + 151 extra (113 predecessor/module-registration rows
     + 38 owner/new-theorem rows), pairwise disjoint and exhaustive.
  3. PROMOTED set equality: the set of (source_paper, claim_id) identities
     with disposition PROMOTED in the TSV equals the policy block's set
     exactly (no missing, no extra, no duplicates on either side); every
     promoted row is PROVED, names >=1 declaration present in its staged
     canonical (non-Discovery) module file, and 110 C09 is included.
  4. No verified-owner claim (PROMOTED / EXISTING_OWNER / DISCHARGED) on a
     destination marked unfetched / 429 / predecessor in the canonical
     module or declaration fields.
  5. Snippet set equality: the set of claim identities tabulated in the
     eight ledger snippets (217 atlas (family, claim_id) + 38 owner
     claim_id) equals the expected set derived from the TSV exactly.
     Duplicate snippet rows and missing snippet rows are both failures
     and are named; a bare row count is never accepted as a substitute
     (a duplicate plus a missing row preserves the count).
  6. Snippet headers/pins: exactly the eight expected snippet families;
     each header cites audited head a209d5c4 and base main 3deaf5d7...,
     carries AuthorityEffect/GenesisEffect None and the 1175-row crosswalk
     reference, states PROMOTED=26 with this snippet's own promoted-row
     count matching its table, and contains no stale 81b193e2 pin.
     Snippet verified_status/disposition agree with the TSV for every
     tabulated row, and no snippet verified_ref cell claims an unfetched
     destination under a verified-owner disposition.

Usage: check_crosswalk_reconciliation.py [repo_root]
repo_root defaults to the repository root inferred from this file's path
(fm/lean/Verifications/projection_obstruction/<this file>).
"""
import csv
import pathlib
import re
import sys
from collections import Counter

UNFETCHED = re.compile(r"unfetched|429|predecessor", re.I)
VERIFIED_OWNER = {"PROMOTED", "EXISTING_OWNER", "DISCHARGED"}

# Census expectations (Repair A partition; see
# CROSSWALK_RECONCILIATION_REPAIR.md section 1). PROMOTED expectations are
# NOT hard-coded here: they are read from PROMOTION_POLICY.md.
EXPECTED_PARTITION = (1175, 217, 807, 151, 113, 38)
EXPECTED_SNIPPET_FAMILIES = {"020", "030", "040", "050", "060", "070",
                             "080", "110"}
AUDITED_HEAD = "a209d5c4"
STALE_HEAD = "81b193e2"
BASE_MAIN = "3deaf5d7118b78a2363fbbbf427c6af3741238d1"
POLICY_REL = ("fm/lean/Verifications/projection_obstruction/"
              "PROMOTION_POLICY.md")


def fail(msg, failures):
    failures.append(msg)
    print(f"FAIL: {msg}")


def duplicates(keys):
    """Return {key: count} for keys occurring more than once."""
    return {k: n for k, n in Counter(keys).items() if n > 1}


def check_set_equality(label, expected_keys, observed_keys, failures):
    """Explicit duplicate detection + set equality, both directions.

    expected_keys / observed_keys are lists (not sets) so duplicates on
    either side are detected instead of being silently collapsed.
    Returns True iff the two multisets are the same set with no dupes.
    """
    ok = True
    for side, keys in (("expected", expected_keys),
                       ("observed", observed_keys)):
        dup = duplicates(keys)
        if dup:
            ok = False
            fail(f"{label}: duplicate {side} identities: "
                 f"{sorted((str(k), n) for k, n in dup.items())}", failures)
    expected, observed = set(expected_keys), set(observed_keys)
    missing = sorted(str(k) for k in expected - observed)
    extra = sorted(str(k) for k in observed - expected)
    if missing:
        ok = False
        fail(f"{label}: {len(missing)} missing identities: {missing}",
             failures)
    if extra:
        ok = False
        fail(f"{label}: {len(extra)} extra identities: {extra}", failures)
    print(f"{label}: expected={len(expected)} observed={len(observed)} "
          f"missing={len(missing)} extra={len(extra)}")
    return ok


def split_row(line):
    # Split a markdown table row on unescaped pipes.
    cells, cur, i = [], "", 0
    body = line.strip()
    if body.startswith("|"):
        body = body[1:]
    if body.endswith("|") and not body.endswith("\\|"):
        body = body[:-1]
    while i < len(body):
        if body[i] == "\\" and i + 1 < len(body) and body[i + 1] == "|":
            cur += "\\|"
            i += 2
        elif body[i] == "|":
            cells.append(cur.strip())
            cur = ""
            i += 1
        else:
            cur += body[i]
            i += 1
    cells.append(cur.strip())
    return cells


def load_policy(root, failures):
    """Parse PROMOTION_POLICY.md's machine-readable block.

    Returns (count, [identity, ...]) or (None, []) after recording a
    failure. Identity = (source_paper, claim_id).
    """
    path = root / POLICY_REL
    if not path.exists():
        fail(f"promotion policy missing: {POLICY_REL}", failures)
        return None, []
    text = path.read_text(encoding="utf-8")
    m = re.search(r"^PROMOTED_COUNT=(\d+)\s*$", text, re.M)
    block = re.search(
        r"^PROMOTED_IDENTITIES_BEGIN\s*$\n(.*?)^PROMOTED_IDENTITIES_END\s*$",
        text, re.M | re.S)
    if not m or not block:
        fail("promotion policy block unparseable "
             "(PROMOTED_COUNT / PROMOTED_IDENTITIES_BEGIN..END)", failures)
        return None, []
    identities = []
    for line in block.group(1).splitlines():
        line = line.strip()
        if not line:
            continue
        if "|" not in line:
            fail(f"promotion policy identity unparseable: {line!r}",
                 failures)
            continue
        paper, claim = line.split("|", 1)
        identities.append((paper.strip(), claim.strip()))
    count = int(m.group(1))
    if count != len(identities):
        fail(f"policy PROMOTED_COUNT={count} but "
             f"{len(identities)} identities listed", failures)
    return count, identities


def main():
    if len(sys.argv) > 1:
        root = pathlib.Path(sys.argv[1])
    else:
        root = pathlib.Path(__file__).resolve().parents[4]
    tsv = root / "fm/lean/Verifications/projection_obstruction/projection_obstruction_crosswalk.tsv"
    rows = list(csv.DictReader(tsv.open(newline="", encoding="utf-8"),
                               delimiter="\t"))
    failures = []

    # 1. TSV identity uniqueness: duplicates named, never overwritten.
    tsv_keys = [(r["source_path"], r["claim_id"]) for r in rows]
    dup = duplicates(tsv_keys)
    print(f"tsv identities={len(tsv_keys)} distinct={len(set(tsv_keys))} "
          f"duplicate_keys={len(dup)}")
    if dup:
        fail(f"duplicate TSV (source_path, claim_id) identities: "
             f"{sorted((str(k), n) for k, n in dup.items())}", failures)

    # 2. Partition.
    atlas = [r for r in rows if r["source_path"].startswith("atlas/")]
    discovery = [r for r in rows
                 if r["original_status"] == "Discovery declaration at 3deaf5d7"]
    seen = {id(r) for r in atlas} | {id(r) for r in discovery}
    extra = [r for r in rows if id(r) not in seen]
    pred = [r for r in extra if r["source_paper"] == "Discovery"]
    owner = [r for r in extra if r["source_paper"] != "Discovery"]
    print(f"rows={len(rows)} atlas={len(atlas)} discovery={len(discovery)} "
          f"extra={len(extra)} predecessor={len(pred)} owner/new={len(owner)}")
    if (len(rows), len(atlas), len(discovery), len(extra), len(pred),
            len(owner)) != EXPECTED_PARTITION:
        fail(f"partition counts differ from {EXPECTED_PARTITION} "
             f"(1175=217+807+151, 151=113+38)", failures)
    if len(atlas) + len(discovery) + len(extra) != len(rows):
        fail("partition is not disjoint/exhaustive", failures)

    # 3. PROMOTED: policy set equality + per-row criteria.
    policy_count, policy_ids = load_policy(root, failures)
    promoted = [r for r in rows if r["disposition"] == "PROMOTED"]
    promoted_ids = [(r["source_paper"], r["claim_id"]) for r in promoted]
    print(f"PROMOTED={len(promoted)} policy_count={policy_count} "
          f"by source_paper={dict(Counter(r['source_paper'] for r in promoted))}")
    if policy_count is not None:
        check_set_equality("promoted identities (policy vs TSV)",
                           policy_ids, promoted_ids, failures)
    if not any(r["claim_id"] == "C09" for r in promoted):
        fail("110 C09 is not among PROMOTED rows", failures)
    decl_names = 0
    for r in promoted:
        if r["verified_status"] != "PROVED":
            fail(f"PROMOTED {r['claim_id']}: verified_status="
                 f"{r['verified_status']}, policy requires PROVED", failures)
        mod = r["canonical_module"]
        if "Discovery/" in mod:
            fail(f"PROMOTED {r['claim_id']}: destination is a Discovery "
                 f"module: {mod!r}", failures)
        m = re.search(r"(0\.\d+(?:\.\d+)*\.[A-Za-z]+)\.lean", mod) or \
            re.search(r"«(0\.\d+(?:\.\d+)*\.[A-Za-z]+)»", mod)
        if not m:
            fail(f"PROMOTED {r['claim_id']}: unparseable module {mod!r}",
                 failures)
            continue
        path = root / "fm/lean/Aleph" / (m.group(1) + ".lean")
        if not path.exists():
            fail(f"PROMOTED {r['claim_id']}: module file absent: {path}",
                 failures)
            continue
        text = path.read_text(encoding="utf-8", errors="ignore")
        decls = [d.strip() for d in r["canonical_declaration"].split(";")
                 if d.strip()]
        if not decls:
            fail(f"PROMOTED {r['claim_id']}: names no canonical declaration",
                 failures)
        decl_names += len(decls)
        for decl in decls:
            name = decl.split(".")[-1].strip()
            if name and not re.search(
                    r"(?:theorem|def|lemma)\s+" + re.escape(name) + r"\b",
                    text):
                fail(f"PROMOTED {r['claim_id']}: decl {name} not in "
                     f"{path.name}", failures)
    print(f"PROMOTED declarations named={decl_names}")

    # 4. No verified-owner claim on an unfetched destination.
    dest_unfetched = [r for r in rows if UNFETCHED.search(
        r["canonical_module"] + " " + r["canonical_declaration"])]
    bad = [r for r in dest_unfetched if r["disposition"] in VERIFIED_OWNER]
    print(f"destination-unfetched={len(dest_unfetched)} "
          f"verified-owner-on-unfetched={len(bad)}")
    if bad:
        fail(f"verified-owner claims on unfetched destinations: "
             f"{[r['claim_id'] for r in bad]}", failures)

    # 5+6. Snippets: expected identity set from the TSV; observed set
    # from the snippet tables; duplicates/missing/extra all fail by name.
    expected_keys = []
    by_key = {}
    for r in atlas:
        fam = r["source_path"].split("/")[3][:3]
        key = (fam, r["claim_id"])
        expected_keys.append(key)
        by_key.setdefault(key, r)  # dupes already failed above by name
    for r in owner:
        key = ("owner", r["claim_id"])
        expected_keys.append(key)
        by_key.setdefault(key, r)

    snip_dir = root / "atlas/papers/003_projection_obstruction"
    snippet_files = sorted(
        snip_dir.glob("*/paper_claim_ledger.canonical_refs.md"))
    observed_families = [p.parent.name[:3] for p in snippet_files]
    check_set_equality("snippet families",
                       sorted(EXPECTED_SNIPPET_FAMILIES), observed_families,
                       failures)

    observed_keys = []
    checked = 0
    snippet_promoted = 0
    for p in snippet_files:
        fam = p.parent.name[:3]
        text = p.read_text(encoding="utf-8")
        header = "\n".join(text.splitlines()[:12])
        for needle, what in (
                (f"audited PR #1531 head `{AUDITED_HEAD}`", "audited head pin"),
                (f"base main `{BASE_MAIN}`", "base main pin"),
                ("AuthorityEffect: None. GenesisEffect: None.",
                 "Authority/Genesis None"),
                ("(1175 rows)", "1175-row crosswalk reference"),
                ("PROMOTED=26 crosswalk rows total", "PROMOTED=26 policy"),
                ("PROMOTION_POLICY.md", "promotion policy reference")):
            if needle not in header:
                fail(f"{p.parent.name}: header missing {what} "
                     f"({needle!r})", failures)
        if STALE_HEAD in header:
            fail(f"{p.parent.name}: header carries stale pin {STALE_HEAD}",
                 failures)
        m = re.search(r"PROMOTED rows in this snippet: (\d+)\.", header)
        if not m:
            fail(f"{p.parent.name}: header missing per-snippet PROMOTED "
                 f"count", failures)
            header_promoted = None
        else:
            header_promoted = int(m.group(1))
        counts = re.search(r"Counts \((\d+) paper claims\)", text)
        atlas_in_family = sum(
            1 for r in atlas if r["source_path"].split("/")[3][:3] == fam)
        if not counts or int(counts.group(1)) != atlas_in_family:
            fail(f"{p.parent.name}: Counts line paper-claim total "
                 f"{counts.group(1) if counts else 'absent'} != TSV atlas "
                 f"rows in family {atlas_in_family}", failures)

        file_promoted = 0
        for line in text.splitlines():
            if not line.startswith("| "):
                continue
            cells = split_row(line)
            if len(cells) == 9 and cells[0] != "claim_id":
                key, verified, disp, vref = \
                    (fam, cells[0]), cells[2], cells[3], cells[5]
            elif len(cells) == 7 and cells[0] != "row_id":
                key, verified, disp, vref = \
                    ("owner", cells[0]), cells[2], cells[3], cells[5]
            else:
                continue
            observed_keys.append(key)
            if disp == "PROMOTED":
                file_promoted += 1
            r = by_key.get(key)
            if r is None:
                fail(f"{p.parent.name}: snippet row {cells[0]} has no TSV row",
                     failures)
                continue
            checked += 1
            if verified != r["verified_status"] or disp != r["disposition"]:
                fail(f"{fam} {cells[0]}: snippet {verified}/{disp} != "
                     f"TSV {r['verified_status']}/{r['disposition']}",
                     failures)
            if vref and disp in VERIFIED_OWNER and UNFETCHED.search(vref):
                fail(f"{fam} {cells[0]}: verified_ref claims unfetched "
                     f"destination under {disp}", failures)
        snippet_promoted += file_promoted
        if header_promoted is not None and header_promoted != file_promoted:
            fail(f"{p.parent.name}: header PROMOTED rows "
                 f"{header_promoted} != table PROMOTED rows {file_promoted}",
                 failures)

    check_set_equality("snippet claim identities (TSV vs snippets)",
                       expected_keys, observed_keys, failures)
    print(f"snippet rows checked={checked} "
          f"snippet PROMOTED rows={snippet_promoted}")
    if policy_count is not None and snippet_promoted != policy_count:
        fail(f"snippet PROMOTED rows={snippet_promoted}, policy "
             f"PROMOTED_COUNT={policy_count}", failures)

    if failures:
        print(f"{len(failures)} failure(s)")
        return 1
    print("OK: crosswalk reconciliation holds")
    return 0


if __name__ == "__main__":
    sys.exit(main())
