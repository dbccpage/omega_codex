"""Marked partition reports for probe-restricted futures. Exact, stdlib only.

Setting
-------
A : finite alphabet (set of literals, here ints).
P : subset of A, the probed literals.
x : word over A (tuple of literals; length retained, empty word allowed).

K(x) is the position equality relation: length n together with the
partition of {0..n-1} into classes of positions carrying equal literals.
First-occurrence and last-occurrence label tuples are *presentations* of
K(x): within one convention, tuple equality is K equality; across
conventions the tuples differ and must not be compared directly.
Example x = (7, 9, 7):
  K(x) classes      = ({0,2}, {1})
  first labels      = (0, 1, 0)   rank of first occurrence of the class
  last labels       = (2, 1, 2)   index of last occurrence of the class
Both label tuples induce the same relation (i ~ j iff labels agree).

Equivalence: x ~_P y iff for every z in P*, K(x++z) = K(y++z).

Reports:
  (1) all futures:      z |-> K(x++z) for z in P*        (suffix_profile truncates)
  (2) singleton profile: K(x) and K(x++[p]) for each p in P
  (3) marked partition:  position partition of x where the class of a
      probed literal p is marked by p itself, and every other class is
      unlabelled but distinct from every other class.

Canonical marked encoding: tuple of entries, one per position.
  ('P', p)  if the literal at this position is p in P
  ('U', k)  if unprobed, k = rank of its class among unlabelled classes
            ordered by first occurrence (0-based)
Entry equality holds iff literal equality holds (marked refines K, in
fact entry-equality *is* K); what the marks add is which classes are
which probed literals.  Unlabelled ranks carry no literal identity:
renaming unprobed literals (fixing P pointwise) leaves the report fixed.

AuthorityEffect: None.
"""

from itertools import product


class UndeterminedAppend(Exception):
    """Append not determined by the marked report alone (see terms below)."""


# ---------------------------------------------------------------- K(x)

def k_relation(x):
    """K(x) as (length, tuple of frozenset classes sorted by least element)."""
    classes = {}
    for i, a in enumerate(x):
        classes.setdefault(a, []).append(i)
    return (len(x), tuple(sorted((frozenset(v) for v in classes.values()),
                                  key=min)))


def first_labels(x):
    """First-occurrence presentation: rank of class by first occurrence."""
    rank = {}
    out = []
    for a in x:
        if a not in rank:
            rank[a] = len(rank)
        out.append(rank[a])
    return tuple(out)


def last_labels(x):
    """Last-occurrence presentation: index of last occurrence of the class."""
    last = {}
    for i, a in enumerate(x):
        last[a] = i
    return tuple(last[a] for a in x)


def relation_of_labels(labels):
    """Position relation induced by a label tuple (either convention)."""
    classes = {}
    for i, lab in enumerate(labels):
        classes.setdefault(lab, []).append(i)
    return (len(labels), tuple(sorted((frozenset(v) for v in classes.values()),
                                       key=min)))


# ------------------------------------------------------- marked report

def marked_report(x, P):
    """Canonical marked partition of x w.r.t. probe set P (frozenset/set)."""
    rank = {}
    out = []
    for a in x:
        if a in P:
            out.append(('P', a))
        else:
            if a not in rank:
                rank[a] = len(rank)
            out.append(('U', rank[a]))
    return tuple(out)


def k_from_marked(report):
    """K(x) recovered from marked(x): entry equality is literal equality."""
    return relation_of_labels(report)


def unlabelled_class_count(report):
    return len({e for e in report if e[0] == 'U'})


def marked_append(report, P, a, A=None):
    """Induced append on the marked report, where determined.

    Terms / domain (what is given matters):
    - a in P: always determined from (report, P, a).  The new position's
      class is marked a; old entries are unchanged (unlabelled ranks are
      by first occurrence, probed marks are literal names).
    - a not in P, no unlabelled class in report: determined from
      (report, P, a) alone; a is certainly absent from x and the new
      class is ('U', 0).
    - a not in P, some unlabelled class, no alphabet term: NOT
      determined.  The report does not say whether a equals an existing
      unlabelled class's literal or is fresh: UndeterminedAppend.
    - a not in P, known alphabet A with A \\ P = {a} (a the sole
      unprobed literal, x over A): determined given the extra term A.
      Any unlabelled class present must carry a, and a realized report
      has at most one; appended entry is ('U', 0) either way.  A report
      with >= 2 unlabelled classes is unrealized over such A and is
      refused rather than extended.
    - a not in P, known A with >= 2 unprobed literals and an unlabelled
      class present: still not determined (witness inside A).
    Further certificates change the domain again: freshness (a absent
    from x) via marked_append_fresh_unprobed, or identification of a's
    class.  Neither is contained in the report.
    """
    if a in P:
        return report + (('P', a),)
    n_unlabelled = unlabelled_class_count(report)
    if n_unlabelled == 0:
        return report + (('U', 0),)
    if A is not None and set(A) - set(P) == {a}:
        if n_unlabelled > 1:
            raise UndeterminedAppend(
                "report unrealized over A: >1 unlabelled class but only "
                "one unprobed literal in A")
        return report + (('U', 0),)
    raise UndeterminedAppend(
        "unprobed append not determined: report has unlabelled classes "
        "and does not identify which (if any) carries the appended literal")


def marked_append_fresh_unprobed(report):
    """Append an unprobed letter certified absent from x (extra term:
    freshness is supplied from outside the report, not read off it)."""
    return report + (('U', unlabelled_class_count(report)),)


# ------------------------------------------------------------ profiles

def singleton_profile(x, P, probes=None, presentation='relation'):
    """Report (2): K(x) plus K(x++[p]) for each probe in `probes`.

    Default probes = sorted(P), each once.  An explicit probe list may
    repeat probes (same information, longer tuple) or omit some (that is
    the profile for the smaller probe set actually listed, whatever P
    says).  presentation in {'relation', 'first', 'last'} selects how
    each K is presented; fibres must not depend on the choice.
    """
    if probes is None:
        probes = sorted(P)
    present = {'relation': k_relation,
               'first': first_labels,
               'last': last_labels}[presentation]
    return (present(x), tuple(present(tuple(x) + (p,)) for p in probes))


def suffix_words(P, max_len):
    """All z in P* with |z| <= max_len, ordered by (length, lexicographic)."""
    probes = sorted(P)
    out = [()]
    for n in range(1, max_len + 1):
        out.extend(product(probes, repeat=n))
    return out


def suffix_profile(x, P, max_len, presentation='relation'):
    """Truncated report (1): K(x++z) for all z in P*, |z| <= max_len.

    Defined directly from K and concatenation; does not consult the
    marked report.  Outputs x++z may be longer than any input bound.
    """
    present = {'relation': k_relation,
               'first': first_labels,
               'last': last_labels}[presentation]
    return tuple(present(tuple(x) + z) for z in suffix_words(P, max_len))


# --------------------------------------------------------------- fibres

def fibres(inputs, key):
    """Actual partition of `inputs` induced by key: frozenset of frozensets."""
    groups = {}
    for x in inputs:
        groups.setdefault(key(x), set()).add(x)
    return frozenset(frozenset(g) for g in groups.values())


def merged_pairs(partition):
    """Number of unordered input pairs identified by the partition."""
    return sum(len(g) * (len(g) - 1) // 2 for g in partition)


def all_words(A, max_len):
    out = [()]
    for n in range(1, max_len + 1):
        out.extend(product(sorted(A), repeat=n))
    return out


def decode_marked(report, P, A):
    """Recover the word from marked(x) when at most one literal of the
    known alphabet A is unprobed; otherwise return None (not determined:
    unlabelled classes could carry any of the >=2 unprobed literals,
    subject to distinctness).  Terms: A known and x over A."""
    unprobed = [a for a in sorted(A) if a not in P]
    if len(unprobed) > 1:
        return None
    out = []
    for tag, val in report:
        if tag == 'P':
            out.append(val)
        elif unprobed:
            out.append(unprobed[0])
        else:
            return None  # unlabelled class but no unprobed literal: impossible over A
    return tuple(out)
