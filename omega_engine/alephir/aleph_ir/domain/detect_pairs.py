"""Candidate pair generation for detection (domain). Layer: domain, pure. Owns exact matches, bucketing and pair eligibility counts. Scores are syntactic leads, never verified equivalences.

AuthorityEffect: None.
"""
from __future__ import annotations

import dataclasses
import difflib
import itertools
import re
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from typing import Callable, Optional



from .detect_alias_subterms import AliasWhitelist, _shared_rare_by_record, expand_aliases
from .detect_records import CONFIDENCE, Record, _MATCH_HELPER, as_record, canonical, group_of, key_hash, leaf_of, tree_key, type_key_of
from .invariants import require


def structural_agreement(a: Record, b: Record) -> dict:
    """Full-record comparison. This, not any hash, grounds agreement claims."""
    return {
        "same_universe_count": a.universe_count == b.universe_count,
        "same_type": (a.universe_count == b.universe_count
                      and canonical(a.type_tree) == canonical(b.type_tree)),
        "same_body": (a.body is not None and b.body is not None
                      and a.universe_count == b.universe_count
                      and canonical(a.body) == canonical(b.body)),
    }


def _partition_by_full_key(items, key_fn, hash_fn):
    """Group by hash index, then partition each hash bucket by the full key
    (compared in full) so collisions never merge distinct records."""
    by_hash: dict[str, list] = defaultdict(list)
    for item in items:
        by_hash[hash_fn(key_fn(item))].append(item)
    groups = []
    for h in sorted(by_hash):
        by_key: dict[str, list] = {}
        for item in by_hash[h]:
            by_key.setdefault(key_fn(item), []).append(item)
        for k in sorted(by_key):
            groups.append((h, k, by_key[k]))
    return groups


def exact_matches(records, hash_fn: Callable[[str], str] = key_hash) -> list:
    """Groups (size >= 2) agreeing on universe count, type tree AND body
    tree, verified by full canonical comparison within hash buckets."""
    records = [as_record(r) for r in records]
    usable = [r for r in records if r.body is not None]
    key_fn = lambda r: tree_key([r.universe_count, r.type_tree, r.body])
    out = []
    for h, k, group in _partition_by_full_key(usable, key_fn, hash_fn):
        if len(group) < 2:
            continue
        # Belt and braces: verify pairwise full agreement before claiming.
        first = group[0]
        require(all(structural_agreement(first, r)["same_type"]
                    and structural_agreement(first, r)["same_body"]
                    for r in group[1:]), "full-key bucket members disagree")
        out.append({"key": k, "key_hash": h,
                    "records": sorted(group, key=lambda r: (r.name, r.file))})
    out.sort(key=lambda g: [r.name for r in g["records"]])
    return out


def name_similarity(a: str, b: str) -> float:
    leaf_a, leaf_b = leaf_of(a), leaf_of(b)
    ratio = difflib.SequenceMatcher(None, leaf_a, leaf_b).ratio()
    toks_a = set(re.findall(r"[A-Za-z]+", leaf_a))
    toks_b = set(re.findall(r"[A-Za-z]+", leaf_b))
    jaccard = (len(toks_a & toks_b) / len(toks_a | toks_b)
               if toks_a | toks_b else 0.0)
    return max(ratio, jaccard)


@dataclass
class CandidatePair:
    left: Record
    right: Record
    mode: str
    same_body: bool                 # exact, full comparison
    same_body_after_alias: bool
    alias_expansions: int
    alias_truncated: bool
    shared_rare_subterms: list
    rarity_score: Fraction
    name_similarity: float
    type_key: str

    def rank_key(self):
        # same body > shared rare subterms > name similarity; then names.
        return (0 if self.same_body else 1,
                0 if self.same_body_after_alias else 1,
                -self.rarity_score, -len(self.shared_rare_subterms),
                -self.name_similarity,
                self.left.name, self.right.name,
                self.left.file, self.right.file)

    def to_dict(self):
        return {
            "left": self.left.name, "right": self.right.name,
            "left_file": self.left.file, "right_file": self.right.file,
            "left_group": group_of(self.left),
            "right_group": group_of(self.right),
            "mode": self.mode,
            "universe_count": self.left.universe_count,
            "same_type": True,  # verified by full comparison in bucket
            "same_body": self.same_body,
            "same_body_after_alias": self.same_body_after_alias,
            "alias_expansions": self.alias_expansions,
            "alias_truncated": self.alias_truncated,
            "shared_rare_subterms": self.shared_rare_subterms,
            "rarity_score": str(self.rarity_score),
            "name_similarity": round(self.name_similarity, 6),
            "type_key_hash": key_hash(self.type_key),
            "purpose": "definitional-equality candidate for Lean rfl replay",
            "confidence": CONFIDENCE,
        }


def binom2(n: int) -> int:
    """``C(n, 2)`` without building the pairs."""
    if not isinstance(n, int) or isinstance(n, bool) or n < 0:
        raise ValueError(f"n must be a non-negative int, got {n!r}")
    if n < 2:
        return 0
    return n * (n - 1) // 2


def eligible_pair_count(n: int, group_sizes, mode: str) -> int:
    """Eligible pairs in one bucket. The pairs themselves are not built.

    ``all`` is ``C(n, 2)``. ``within`` sums ``C(n_i, 2)``. ``cross`` is
    ``C(n, 2) - sum C(n_i, 2)``.
    """
    if mode not in ("cross", "within", "all"):
        raise ValueError(f"unknown mode {mode!r}")
    if not isinstance(n, int) or isinstance(n, bool) or n < 0:
        raise ValueError(f"n must be a non-negative int, got {n!r}")
    sizes = []
    for size in group_sizes:
        if not isinstance(size, int) or isinstance(size, bool) or size < 0:
            raise ValueError(f"group size must be a non-negative int, got {size!r}")
        sizes.append(size)
    if sum(sizes) != n:
        raise ValueError("group sizes must sum to n")
    within = sum(binom2(size) for size in sizes)
    if mode == "within":
        return within
    if mode == "all":
        return binom2(n)
    return binom2(n) - within


@dataclass
class BucketStats:
    type_key: str
    bucket_size: int
    total_pairs: int
    emitted_pairs: int
    omitted_pairs: int
    incomplete: bool
    scores_evaluated: int = 0
    postings_visited: int = 0
    eligible_pairs: int = 0
    visited_pairs: int = 0
    generated_candidates: int = 0
    duplicate_candidates: int = 0
    verified_pairs: int = 0
    retrieval: str = "exhaustive-reference"

    def to_dict(self):
        return {"type_key_hash": key_hash(self.type_key),
                "bucket_size": self.bucket_size,
                "total_pairs": self.total_pairs,
                "emitted_pairs": self.emitted_pairs,
                "omitted_pairs": self.omitted_pairs,
                "incomplete": self.incomplete,
                "scores_evaluated": self.scores_evaluated,
                "postings_visited": self.postings_visited,
                "eligible_pairs": self.eligible_pairs,
                "visited_pairs": self.visited_pairs,
                "generated_candidates": self.generated_candidates,
                "duplicate_candidates": self.duplicate_candidates,
                "verified_pairs": self.verified_pairs,
                "retrieval": self.retrieval,
                # An omitted count is not a negative result.
                "omitted_establishes_inequivalence": False}


def bucket_pairs(records, mode: str = "cross",
                 max_pairs_per_bucket: Optional[int] = None,
                 aliases: Optional[AliasWhitelist] = None,
                 max_alias_expansions: Optional[int] = None,
                 include_kinds=("def", "definition"),
                 exclude_match_helpers: bool = True,
                 max_rare_df: int = 4,
                 hash_fn: Callable[[str], str] = key_hash,
                 max_scores: Optional[int] = None,
                 max_postings: Optional[int] = None,
                 resume_from=None) -> dict:
    """Definitional-equality candidate pairs from elaborated type buckets.

    mode: "cross" (different groups; pilot Aleph/Math join), "within"
    (same group), or "all". Pairs are ranked same-body first, then shared
    rare body subterms, then name similarity, deterministically.
    When no budget is set, or the budget covers the bucket, generation is
    the exhaustive reference. A tighter budget selects through same-body
    postings, rare-subterm postings, and group postings, and stops once
    ``max_scores`` (default: ``max_pairs_per_bucket``) scores or
    ``max_postings`` postings have been used. Eligible totals are binomial
    counts, not materialised pairs. Omitted pairs are not inequivalences.
    ``verified_pairs`` stays 0: this function does not replay Lean.
    Generation only: candidates still need Lean rfl replay (slice 4)."""
    if mode not in ("cross", "within", "all"):
        raise ValueError(f"unknown mode {mode!r}")
    for label, bound in (("max_pairs_per_bucket", max_pairs_per_bucket),
                         ("max_scores", max_scores),
                         ("max_postings", max_postings)):
        if bound is not None and (isinstance(bound, bool)
                                  or not isinstance(bound, int) or bound < 0):
            raise ValueError(f"{label} must be an int >= 0 or None")
    skipped = {tuple(item) for item in (resume_from or ())}
    records = [as_record(r) for r in records]
    eligible = [r for r in records
                if r.kind in include_kinds
                and not (exclude_match_helpers and _MATCH_HELPER.search(r.name))]
    # Alias expansion (originals retained on the records themselves).
    expanded_type, expanded_body, alias_meta = {}, {}, {}
    for idx, r in enumerate(eligible):
        if aliases is not None:
            et = expand_aliases(r.type_tree, aliases, max_alias_expansions)
            eb = expand_aliases(r.body, aliases, max_alias_expansions)
            expanded_type[idx] = et.expanded
            expanded_body[idx] = eb.expanded
            alias_meta[idx] = (et.count + eb.count,
                               et.truncated or eb.truncated)
        else:
            expanded_type[idx] = r.type_tree
            expanded_body[idx] = r.body
            alias_meta[idx] = (0, False)
    index_of = {id(r): i for i, r in enumerate(eligible)}
    # Rare subterms are indexed over the alias-expanded trees, so an alias
    # whitelist affects retrieval and rarity exactly as it affects bucketing.
    expanded_records = [
        dataclasses.replace(r, type_tree=expanded_type[idx], body=expanded_body[idx])
        for idx, r in enumerate(eligible)]
    _, rare_per_record = _shared_rare_by_record(expanded_records,
                                                max_df=max_rare_df,
                                                source="body")
    key_fn = lambda r: type_key_of(r.universe_count,
                                   expanded_type[index_of[id(r)]])
    pairs: list[CandidatePair] = []
    buckets: list[BucketStats] = []
    rejected_candidates = 0
    for _h, tkey, group in _partition_by_full_key(eligible, key_fn, hash_fn):
        if len(group) < 2:
            continue
        # Full comparison inside the bucket before any same-type claim.
        first = group[0]
        fi = index_of[id(first)]
        for r in group[1:]:
            ri = index_of[id(r)]
            require(r.universe_count == first.universe_count,
                    "same-type bucket: universe counts differ")
            require(canonical(expanded_type[ri]) == canonical(expanded_type[fi]),
                    "same-type bucket: expanded types differ")
        sizes = []
        grouped = defaultdict(list)
        for record in group:
            grouped[group_of(record)].append(record)
        for name in sorted(grouped):
            sizes.append(len(grouped[name]))
        eligible_n = eligible_pair_count(len(group), sizes, mode)
        if eligible_n == 0:
            continue
        score_cap = max_scores
        if score_cap is None and max_pairs_per_bucket is not None:
            score_cap = max_pairs_per_bucket
        pair_cap = max_pairs_per_bucket
        use_index = (
            bool(skipped) or max_postings == 0
            or (pair_cap is not None and eligible_n > pair_cap)
            or (score_cap is not None and eligible_n > score_cap))
        if not use_index:
            bucket_pairs_list = []
            for a, b in itertools.combinations(
                    sorted(group, key=lambda r: (r.name, r.file)), 2):
                built = _candidate_from_pair(
                    a, b, mode, tkey, index_of, expanded_body, alias_meta,
                    rare_per_record)
                if built is not None:
                    bucket_pairs_list.append(built)
            bucket_pairs_list.sort(key=lambda p: p.rank_key())
            total = len(bucket_pairs_list)
            if total != eligible_n:
                raise RuntimeError(
                    "exhaustive pair count disagrees with the binomial total")
            incomplete = False
            emitted = bucket_pairs_list
            if total:
                buckets.append(BucketStats(
                    tkey, len(group), total, len(emitted), 0, incomplete,
                    scores_evaluated=total, postings_visited=1,
                    eligible_pairs=total, visited_pairs=total,
                    generated_candidates=total, duplicate_candidates=0,
                    verified_pairs=0, retrieval="exhaustive-reference"))
                pairs.extend(emitted)
            continue
        posting_cap = max_postings
        if posting_cap is None:
            posting_cap = max(64, (score_cap or 0) * 8)
        built_pairs, accounting = _indexed_bucket_pairs(
            group, grouped, mode, tkey, index_of, expanded_body, alias_meta,
            rare_per_record, pair_cap=pair_cap, score_cap=score_cap,
            posting_cap=posting_cap, resume_from=skipped)
        rejected_candidates += accounting["rejected_candidates"]
        built_pairs.sort(key=lambda p: p.rank_key())
        emitted_n = len(built_pairs)
        omitted = eligible_n - emitted_n
        incomplete = omitted > 0
        buckets.append(BucketStats(
            tkey, len(group), eligible_n, emitted_n, omitted, incomplete,
            scores_evaluated=accounting["scores_evaluated"],
            postings_visited=accounting["postings_visited"],
            eligible_pairs=eligible_n,
            visited_pairs=accounting["visited_pairs"],
            generated_candidates=emitted_n,
            duplicate_candidates=accounting["duplicate_candidates"],
            verified_pairs=0, retrieval="indexed"))
        pairs.extend(built_pairs)
    pairs.sort(key=lambda p: p.rank_key())
    buckets.sort(key=lambda s: s.type_key)
    return {
        "pairs": pairs,
        "buckets": buckets,
        "mode": mode,
        "total_pairs": sum(s.total_pairs for s in buckets),
        "emitted_pairs": len(pairs),
        "omitted_pairs": sum(s.omitted_pairs for s in buckets),
        "incomplete": any(s.incomplete for s in buckets),
        "eligible_records": len(eligible),
        "eligible_pairs": sum(s.eligible_pairs for s in buckets),
        "visited_pairs": sum(s.visited_pairs for s in buckets),
        "generated_candidates": sum(s.generated_candidates for s in buckets),
        "duplicate_candidates": sum(s.duplicate_candidates for s in buckets),
        "verified_pairs": 0,
        "scores_evaluated": sum(s.scores_evaluated for s in buckets),
        "postings_visited": sum(s.postings_visited for s in buckets),
        "incomplete_recall": any(s.incomplete for s in buckets),
        "omitted_establishes_inequivalence": False,
        "retrieval": ("indexed" if any(s.retrieval == "indexed" for s in buckets)
                      else "exhaustive-reference"),
        "rejected_candidates": rejected_candidates,
        "continuation": (
            [list(item) for item in sorted(skipped | {
                (p.left.name, p.left.file, p.right.name, p.right.file)
                for p in pairs})]
            if any(s.incomplete for s in buckets) else None),
    }


def _candidate_from_pair(a, b, mode, tkey, index_of, expanded_body,
                         alias_meta, rare_per_record):
    """One scored candidate, or None when ``mode`` excludes the pair."""
    ga, gb = group_of(a), group_of(b)
    if mode == "cross" and ga == gb:
        return None
    if mode == "within" and ga != gb:
        return None
    left, right = sorted((a, b), key=lambda r: (r.name, r.file))
    ia, ib = index_of[id(left)], index_of[id(right)]
    same_body = (left.body is not None and right.body is not None
                 and canonical(left.body) == canonical(right.body))
    same_alias = (expanded_body[ia] is not None
                  and expanded_body[ib] is not None
                  and canonical(expanded_body[ia]) == canonical(expanded_body[ib]))
    shared_keys = sorted(set(rare_per_record.get(ia, {}))
                         & set(rare_per_record.get(ib, {})))
    shared = [{"key": k,
               "head": rare_per_record[ia][k].head,
               "df": rare_per_record[ia][k].df,
               "size": rare_per_record[ia][k].size}
              for k in shared_keys]
    rarity = sum((Fraction(1, item["df"]) for item in shared), Fraction(0))
    return CandidatePair(
        left=left, right=right, mode=mode, same_body=same_body,
        same_body_after_alias=same_alias,
        alias_expansions=alias_meta[ia][0] + alias_meta[ib][0],
        alias_truncated=alias_meta[ia][1] or alias_meta[ib][1],
        shared_rare_subterms=shared, rarity_score=rarity,
        name_similarity=name_similarity(left.name, right.name),
        type_key=tkey)


def _indexed_bucket_pairs(group, grouped, mode, tkey, index_of, expanded_body,
                          alias_meta, rare_per_record, *, pair_cap, score_cap,
                          posting_cap, resume_from=()):
    """Select candidates from postings until the score or posting budget.

    Same-body postings of size at least 2 come first, then rare-subterm
    postings, then group postings. Singleton postings are not visited.
    A posting is counted when it is opened, and pairs inside that posting
    are not refused by the posting cap. Mode-rejected pairs and duplicate
    hits count toward the score cap. ``resume_from`` idents are skipped
    and do not consume the new budget.
    """
    seen = set()
    built = []
    scores = 0
    visited = 0
    duplicates = 0
    rejected = 0
    postings = 0
    resume = set(resume_from)

    def room():
        charged = scores + duplicates + rejected
        if score_cap is not None and charged >= score_cap:
            return False
        if pair_cap is not None and len(built) >= pair_cap:
            return False
        return True

    def posting_open():
        nonlocal postings
        if postings >= posting_cap:
            return False
        postings += 1
        return True

    def take(a, b):
        nonlocal scores, visited, duplicates, rejected
        if not room():
            return False
        left, right = sorted((a, b), key=lambda r: (r.name, r.file))
        ident = (left.name, left.file, right.name, right.file)
        if ident in resume:
            seen.add(ident)
            return room()
        visited += 1
        if ident in seen:
            duplicates += 1
            return room()
        seen.add(ident)
        candidate = _candidate_from_pair(
            left, right, mode, tkey, index_of, expanded_body, alias_meta,
            rare_per_record)
        if candidate is None:
            rejected += 1
            return room()
        scores += 1
        built.append(candidate)
        return room()

    def combinations_until(members):
        if not room():
            return
        ordered = sorted(members, key=lambda r: (r.name, r.file))
        if len(ordered) < 2:
            return
        if not posting_open():
            return
        for a, b in itertools.combinations(ordered, 2):
            if not take(a, b):
                return

    by_body = defaultdict(list)
    # Postings use the alias-expanded body; with no whitelist it is the body.
    for record in group:
        body = expanded_body[index_of[id(record)]]
        if body is not None:
            by_body[canonical(body)].append(record)
    for key in sorted(by_body, key=lambda item: (len(by_body[item]), str(item))):
        if len(by_body[key]) >= 2:
            combinations_until(by_body[key])
            if not room():
                break
    if room():
        posting = defaultdict(list)
        for record in group:
            for key in rare_per_record.get(index_of[id(record)], {}):
                posting[key].append(record)
        for key in sorted(posting, key=lambda item: (len(posting[item]), item)):
            if len(posting[key]) >= 2:
                combinations_until(posting[key])
                if not room():
                    break
    if room():
        names = sorted(grouped)
        if mode == "within":
            sections = [(name, name) for name in names]
        elif mode == "cross":
            sections = itertools.combinations(names, 2)
        else:
            sections = itertools.combinations_with_replacement(names, 2)
        for left_name, right_name in sections:
            if not room():
                break
            if not posting_open():
                break
            if left_name == right_name:
                iterator = itertools.combinations(
                    sorted(grouped[left_name], key=lambda r: (r.name, r.file)), 2)
            else:
                iterator = itertools.product(
                    sorted(grouped[left_name], key=lambda r: (r.name, r.file)),
                    sorted(grouped[right_name], key=lambda r: (r.name, r.file)))
            for a, b in iterator:
                if not take(a, b):
                    break
    return built, {
        "scores_evaluated": scores,
        "postings_visited": postings,
        "visited_pairs": visited,
        "duplicate_candidates": duplicates,
        "rejected_candidates": rejected,
    }
