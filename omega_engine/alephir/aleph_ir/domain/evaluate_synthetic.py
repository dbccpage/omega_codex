"""Synthetic corpus builders for evaluation tests (domain). Layer: domain, pure and seeded. Owns the deterministic fixture corpus used by adversarial evaluation.

AuthorityEffect: None.
"""
from __future__ import annotations

import difflib
import json
import random
import re
import time
from collections import Counter, defaultdict
from dataclasses import dataclass, field
from pathlib import Path

from ..domain import schemas as _schemas


from .evaluate_records import DEFAULT_TOOLCHAIN, Decl, Edge


def _nm(name: str):
    parts = name.split(".")
    out = None
    for p in parts:
        out = [out, p]
    return out


def _c(name: str):
    return ["c", _nm(name), []]


def _app2(f, *args):
    for a in args:
        f = ["@", f, a]
    return f


def _pi(dom, body):
    return ["pi", 0, dom, body]


def _v(i):
    return ["v", i]


def _classifier_thm(op: str):
    # forall x y, op x = op y <-> E x y   (pilot classifier shape)
    lhs = _app2(_c("Eq"), _NAT, _app2(_c(op), _v(1)), _app2(_c(op), _v(0)))
    rhs = _app2(_c("E"), _v(1), _v(0))
    return _pi(_NAT, _pi(_NAT, _app2(_c("Iff"), lhs, rhs)))


def _readout_thm(readout: str, op: str):
    # forall x, readout (op x) = readout x   (readout_invariance shape)
    lhs = _app2(_c(readout), _app2(_c(op), _v(0)))
    rhs = _app2(_c(readout), _v(0))
    return _pi(_NAT, _app2(_c("Eq"), _NAT, lhs, rhs))


def synthetic_corpus(seed: int = 0):
    """Seeded corpus modelled on pilot shapes.  Returns (decls, gt, verification).

    Includes: same-body bridge, wrapper bridge (body differs, rfl holds),
    separated same-type pair (Factors pattern), same-name different-meaning,
    unresolved same-type pairs, classifier/readout law theorems on both
    sides, and one positive whose only verification record is stamped with
    the old 4.33.0 toolchain (recorded-evidence must flag, not promote, it).
    """
    D = lambda corpus, name, kind, ty, body=None, u=0: Decl(
        f"out/{corpus}/{name}.olean", name, kind, u, ty, body, corpus)
    decls = [
        D("Aleph", "A.FiberConstant", "def", _PRED_TYPE, _PRED_BODY, 3),
        D("Aleph", "A.FibreConstant", "def", _PRED_TYPE, _WRAPPER_BODY, 3),
        D("Aleph", "A.Factors", "def", _PRED_TYPE, _FACTORS_BODY, 3),
        D("Aleph", "A.Recoverable", "def", _PRED_TYPE, ["lam", 0, _NAT, _v(0)], 3),
        D("Math", "B.ConstantOnFibers", "def", _PRED_TYPE, _PRED_BODY, 3),
        D("Aleph", "A.SigEq", "def", _pi(_NAT, _PROP), _pi(_v(0), _v(0))),
        D("Math", "B.SigEq", "def", _pi(_NAT, _PROP), _pi(_v(0), _v(0))),
        D("Aleph", "A.ind", "def", _pi(_NAT, _NAT), ["lam", 0, _NAT, ["nat", 1]]),
        D("Math", "B.ind", "def", _pi(_NAT, _NAT), ["lam", 0, _NAT, ["nat", 2]]),
        D("Aleph", "A.rank", "def", _NAT, ["nat", 7]),
        D("Math", "B.rank", "def", _NAT, ["nat", 8]),
        D("Math", "B.capacity", "def", _NAT, ["nat", 9]),
        D("Aleph", "A.normalize", "def", _pi(_NAT, _NAT), ["lam", 0, _NAT, _v(0)]),
        D("Math", "B.normalizeColumn", "def", _pi(_NAT, _NAT),
          ["lam", 0, _NAT, _app2(_c("B.helper"), _v(0))]),
        D("Aleph", "A.labels", "def", _pi(_NAT, _NAT), ["lam", 0, _NAT, _v(0)]),
        D("Math", "B.labels", "def", _pi(_NAT, _NAT),
          ["lam", 0, _NAT, _app2(_c("B.helper"), _v(0))]),
        D("Aleph", "A.normalize_classifies", "theorem", _classifier_thm("A.normalize")),
        D("Math", "B.normalizeColumn_classifies", "theorem",
          _classifier_thm("B.normalizeColumn")),
        D("Aleph", "A.labels_idempotent", "theorem", _readout_thm("A.labels", "A.normalize")),
        D("Math", "B.labels_idempotent", "theorem", _readout_thm("B.labels", "B.normalizeColumn")),
        D("Aleph", "A.match_1", "def", _NAT, ["nat", 7]),  # ineligible: generated helper
    ]
    gt = [
        Edge("A.FiberConstant", "B.ConstantOnFibers", "RFL"),
        Edge("A.FibreConstant", "B.ConstantOnFibers", "RFL"),   # wrapper
        Edge("A.Factors", "B.ConstantOnFibers", "SEPARATED"),   # empty-domain pattern
        Edge("A.Recoverable", "B.ConstantOnFibers", "IFF"),
        Edge("A.SigEq", "B.SigEq", "RFL"),
        Edge("A.ind", "B.ind", "RFL"),
        Edge("A.rank", "B.rank", "SEPARATED"),                  # same name, diff meaning
        Edge("A.rank", "B.capacity", "UNRESOLVED"),
        Edge("A.normalize", "B.normalizeColumn", "RFL"),
        Edge("A.labels", "B.labels", "RFL"),
    ]
    tc = DEFAULT_TOOLCHAIN
    verification = [
        Edge("A.FiberConstant", "B.ConstantOnFibers", "RFL", tc),
        Edge("A.FibreConstant", "B.ConstantOnFibers", "RFL", tc),
        Edge("A.Factors", "B.ConstantOnFibers", "SEPARATED", tc),
        Edge("A.Recoverable", "B.ConstantOnFibers", "IFF", tc),
        Edge("A.SigEq", "B.SigEq", "RFL", tc),
        Edge("A.ind", "B.ind", "RFL", "4.33.0"),  # stale-toolchain record only
        Edge("A.rank", "B.capacity", "UNRESOLVED", tc),
        Edge("A.normalize", "B.normalizeColumn", "RFL", tc),
        Edge("A.labels", "B.labels", "RFL", tc),
    ]
    random.Random(seed).shuffle(decls)
    return decls, gt, verification


_NAT = _c("Nat")

_PROP = ["sort", ["0"]]

_PRED_TYPE = _pi(_pi(_v(0), _v(1)), _pi(_pi(_v(1), _v(2)), _PROP))  # (r:X->Y)(d:X->Z):Prop-ish

_PRED_BODY = _pi(_v(0), _v(0))

_WRAPPER_BODY = _app2(_c("B.ConstantOnFibers"), _v(1), _v(0))

_FACTORS_BODY = _app2(_c("Exists"), _v(0))
