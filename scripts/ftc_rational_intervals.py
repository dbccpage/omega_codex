#!/usr/bin/env python3
"""Exact rational interval arithmetic and certified enclosures (standard library only).

Port of atlas/finite_to_continuum/code/interval_calculus.py with two defects fixed:
 1. ln1p_alternating (legacy ln_interval_around_one) with order 1 returned [0, 0] for
    ln(1 + u), u in (0, 1): a false enclosure. Orders below 2 are now refused.
 2. For -1 < u < 0 the legacy series branch used the partial sum as the lower end,
    which there is an upper bound: on a point it raised (bounds swapped), and on an
    interval with a negative lower end, e.g. [-1/2, 1/2], it returned a false enclosure
    whose lower end lies above ln(1/2), with no error. The atanh series z = u / (u + 2) has
    terms of one sign, so for z < 0 the partial sum is the upper bound and partial sum minus
    the tail bound is the lower bound; both are now ordered by sign.
Every other formula is kept: Heron square roots, Taylor exponential with a geometric
remainder, atanh logarithm with range reduction by powers of two, Machin's formula for pi
with alternating-series bounds. Floats and booleans are refused as scalars.

Each enclosure is certified by its own written bound (stated next to each function); the
check scripts test these certificates against independent exact facts (round trips, the
Archimedes bracket and the published reference digits for pi), not against floating point.
"""
from __future__ import annotations

from fractions import Fraction


def exact(value, name="value"):
    """Accept int, Fraction or a numeric string; refuse float and bool."""
    if isinstance(value, bool) or isinstance(value, float):
        raise TypeError(f"{name} must be exact, got {type(value).__name__}")
    if isinstance(value, Fraction):
        return value
    if isinstance(value, int):
        return Fraction(value)
    if isinstance(value, str):
        return Fraction(value)
    raise TypeError(f"{name} must be exact, got {type(value).__name__}")


def exact_int(value, name="integer"):
    if isinstance(value, bool) or not isinstance(value, int):
        raise TypeError(f"{name} must be an int, got {type(value).__name__}")
    return value


class Interval:
    """Closed rational interval [lo, hi] with lo <= hi."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        a = exact(lo, "lo")
        b = a if hi is None else exact(hi, "hi")
        if a > b:
            raise ValueError(f"lower bound {a} exceeds upper bound {b}")
        object.__setattr__(self, "lo", a)
        object.__setattr__(self, "hi", b)

    def __setattr__(self, *_):
        raise AttributeError("Interval is immutable")

    def __eq__(self, other):
        return isinstance(other, Interval) and (self.lo, self.hi) == (other.lo, other.hi)

    def __hash__(self):
        return hash((self.lo, self.hi))

    def __repr__(self):
        return f"Interval({self.lo}, {self.hi})"

    @property
    def width(self):
        return self.hi - self.lo

    @property
    def midpoint(self):
        return (self.lo + self.hi) / 2

    def contains(self, x):
        x = exact(x, "x")
        return self.lo <= x <= self.hi

    def contains_interval(self, other):
        return self.lo <= other.lo and other.hi <= self.hi

    def intersects(self, other):
        return not (self.hi < other.lo or other.hi < self.lo)

    def intersect(self, other):
        if not self.intersects(other):
            raise ValueError(f"{self} and {other} are disjoint")
        return Interval(max(self.lo, other.lo), min(self.hi, other.hi))

    def _coerce(self, other):
        return other if isinstance(other, Interval) else Interval(exact(other, "operand"))

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __add__(self, other):
        o = self._coerce(other)
        return Interval(self.lo + o.lo, self.hi + o.hi)

    __radd__ = __add__

    def __sub__(self, other):
        o = self._coerce(other)
        return Interval(self.lo - o.hi, self.hi - o.lo)

    def __rsub__(self, other):
        return self._coerce(other) - self

    def __mul__(self, other):
        o = self._coerce(other)
        p = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return Interval(min(p), max(p))

    __rmul__ = __mul__

    def __truediv__(self, other):
        o = self._coerce(other)
        if o.lo <= 0 <= o.hi:
            raise ZeroDivisionError(f"division by an interval containing zero: {o}")
        q = (self.lo / o.lo, self.lo / o.hi, self.hi / o.lo, self.hi / o.hi)
        return Interval(min(q), max(q))

    def __rtruediv__(self, other):
        return self._coerce(other) / self

    def __pow__(self, n):
        n = exact_int(n, "exponent")
        if n == 0:
            return Interval(1)
        if n < 0:
            return Interval(1) / (self ** (-n))
        if n % 2 == 1:
            return Interval(self.lo ** n, self.hi ** n)
        if self.lo <= 0 <= self.hi:
            return Interval(0, max(self.lo ** n, self.hi ** n))
        a, b = self.lo ** n, self.hi ** n
        return Interval(min(a, b), max(a, b))


BITS = 160


def round_out(lo, hi, bits=BITS):
    """Widen [lo, hi] to the grid 2^-bits (floor of lo, ceiling of hi). Sound: the result
    contains the input; it keeps numerators from growing without bound."""
    scale = 1 << bits
    a = (lo.numerator * scale) // lo.denominator
    b = -((-hi.numerator * scale) // hi.denominator)
    return Fraction(a, scale), Fraction(b, scale)


def sqrt_point(v, steps=15):
    """[v / y, y] with y the Heron iterate from y0 = max(1, v) >= sqrt v.

    Certificate: y_{k+1}^2 - v = (y_k - v / y_k)^2 / 4 >= 0, so y >= sqrt v and
    v / y <= sqrt v. Each iterate is rounded up to the grid 2^-BITS, which keeps
    y >= sqrt v; only that inequality is used."""
    v = exact(v, "radicand")
    if v < 0:
        raise ValueError("negative radicand")
    if v in (0, 1):
        return v, v
    y = max(Fraction(1), v)
    for _ in range(steps):
        if y * y == v:
            return y, y
        y = round_out(y, (y + v / y) / 2)[1]  # rounding up keeps y >= sqrt v
    return round_out(min(v / y, y), max(v / y, y))


def sqrt_interval(x, steps=20):
    if x.lo < 0:
        raise ValueError("square root of an interval with negative values")
    return Interval(sqrt_point(x.lo, steps)[0], sqrt_point(x.hi, steps)[1])


def exp_point(x, order=20):
    """Taylor sum S_N(x) <= e^x <= S_N(x) + R for x > 0, with
    R = t_{N+1} (N+2)/(N+2-x) when x < N+2 (geometric tail), else R = t_{N+1} 3^ceil(x)
    (tail <= t_{N+1} e^x). For x < 0, e^x = 1 / e^-x."""
    x = exact(x, "exponent")
    order = exact_int(order, "order")
    if order < 1:
        raise ValueError("order must be >= 1")
    if x == 0:
        return Fraction(1), Fraction(1)
    if x < 0:
        lo, hi = exp_point(-x, order)
        return round_out(1 / hi, 1 / lo)
    term, total = Fraction(1), Fraction(1)
    for k in range(1, order + 1):
        term = term * x / k
        total += term
    nxt = term * x / (order + 1)
    gap = order + 2 - x
    if gap > 0:
        rem = nxt * (order + 2) / gap
    else:
        ceil_x = -((-x.numerator) // x.denominator)
        rem = nxt * 3 ** ceil_x
    return round_out(total, total + rem)


def exp_interval(x, order=20):
    return Interval(exp_point(x.lo, order)[0], exp_point(x.hi, order)[1])


def _atanh_log(y, order):
    """ln y = 2 sum_{k>=0} z^(2k+1)/(2k+1), z = (y-1)/(y+1), y > 0, |z| < 1.

    Truncation after `order` terms leaves a tail of the sign of z with absolute value at
    most 2 |z|^(2M+1) / ((2M+1)(1 - z^2))."""
    z = (y - 1) / (y + 1)
    z2 = z * z
    cur, partial = z, Fraction(0)
    for k in range(order):
        partial += cur / (2 * k + 1)
        cur *= z2
    a = 2 * partial
    tail = 2 * (abs(cur) / (2 * order + 1)) / (1 - z2)
    return (a, a + tail) if z >= 0 else (a - tail, a)


def ln1p_alternating(u, order=30):
    """ln(1 + u) for u > -1.

    For 0 < u < 1 the alternating series brackets the value between consecutive partial
    sums (Leibniz); at least two terms are required (fix of legacy defect 1). Other u use
    the atanh series with the sign-aware tail (fix of legacy defect 2)."""
    u = exact(u, "u")
    order = exact_int(order, "order")
    if order < 2:
        raise ValueError("order must be >= 2 (order 1 gave the false enclosure [0, 0])")
    if u <= -1:
        raise ValueError("u must exceed -1")
    if u == 0:
        return Fraction(0), Fraction(0)
    if 0 < u < 1:
        m = order // 2 * 2
        terms = []
        cur = Fraction(1)
        for k in range(1, m + 1):
            cur *= u
            terms.append((-1) ** (k - 1) * cur / k)
        even = sum(terms)
        odd = sum(terms[:-1])
        return round_out(min(even, odd), max(even, odd))
    return round_out(*_atanh_log(1 + u, order))


def ln1p_interval(u, order=30):
    return Interval(ln1p_alternating(u.lo, order)[0], ln1p_alternating(u.hi, order)[1])


def ln_point(x, order=25):
    """ln x for x > 0: x = 2^k c with c in [1, 2), ln x = k ln 2 + ln c, both by atanh."""
    x = exact(x, "argument")
    order = exact_int(order, "order")
    if order < 1:
        raise ValueError("order must be >= 1")
    if x <= 0:
        raise ValueError("logarithm needs x > 0")
    if x == 1:
        return Fraction(0), Fraction(0)
    if x < 1:
        lo, hi = ln_point(1 / x, order)
        return round_out(-hi, -lo)
    k, c = 0, x
    while c >= 2:
        c /= 2
        k += 1
    clo, chi = _atanh_log(c, order) if c != 1 else (Fraction(0), Fraction(0))
    tlo, thi = _atanh_log(Fraction(2), order)
    return round_out(k * tlo + clo, k * thi + chi)


def ln_interval(x, order=25):
    if x.lo <= 0:
        raise ValueError("logarithm needs a positive lower bound")
    return Interval(ln_point(x.lo, order)[0], ln_point(x.hi, order)[1])


def pi_interval(terms=12):
    """Machin: pi = 16 arctan(1/5) - 4 arctan(1/239); for 0 < x < 1 the partial sums
    S_{2m-1} < arctan x < S_{2m} of the alternating series bracket the value."""
    terms = exact_int(terms, "terms")
    if terms < 1:
        raise ValueError("terms must be >= 1")

    def arctan_bounds(x):
        cur, x2, total = x, x * x, Fraction(0)
        partials = []
        for k in range(2 * terms):
            total += cur / (2 * k + 1) if k % 2 == 0 else -cur / (2 * k + 1)
            partials.append(total)
            cur *= x2
        return min(partials[-2], partials[-1]), max(partials[-2], partials[-1])

    lo1, hi1 = arctan_bounds(Fraction(1, 5))
    lo2, hi2 = arctan_bounds(Fraction(1, 239))
    return Interval(4 * (4 * lo1 - hi2), 4 * (4 * hi1 - lo2))
