"""Verify the fixed-point availability certificate for the proper-coloring threshold."""

import argparse
from fractions import Fraction
from decimal import Decimal, getcontext, ROUND_FLOOR, ROUND_CEILING
from functools import lru_cache
from pathlib import Path
import os
import subprocess
import tempfile
import json

getcontext().prec = 46
SCALE = 100_000_000


class Interval:
    """Closed decimal interval, with each operation rounded on both sides."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo = Decimal(lo)
        self.hi = self.lo if hi is None else Decimal(hi)
        if self.lo > self.hi:
            raise ArithmeticError("Invalid interval.")

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __add__(self, other):
        b = as_interval(other)
        return Interval((self.lo + b.lo).next_minus(), (self.hi + b.hi).next_plus())

    __radd__ = __add__

    def __sub__(self, b):
        return self + -as_interval(b)

    def __rsub__(self, a):
        return as_interval(a) + -self

    def __mul__(self, other):
        b = as_interval(other)
        ab = [x * y for x in (self.lo, self.hi) for y in (b.lo, b.hi)]
        return Interval(min(ab).next_minus(), max(ab).next_plus())

    __rmul__ = __mul__

    def __truediv__(self, other):
        b = as_interval(other)
        if b.lo <= 0 <= b.hi:
            raise ValueError("zero denominator")
        return self * Interval((1 / b.hi).next_minus(), (1 / b.lo).next_plus())

    def __rtruediv__(self, a):
        return as_interval(a) / self

    def sqrt(self):
        return Interval(self.lo.sqrt().next_minus(), self.hi.sqrt().next_plus())

    def exp(self):
        return Interval(self.lo.exp().next_minus(), self.hi.exp().next_plus())


def as_interval(x):
    return x if isinstance(x, Interval) else Interval(x)


def imin(a, b):
    return Interval(min(a.lo, b.lo), min(a.hi, b.hi))


def imax(a, b):
    return Interval(max(a.lo, b.lo), max(a.hi, b.hi))


zero = Interval(0)


@lru_cache(maxsize=None)
def scalar_psi(value):
    """Use 1 ≤ ψ(t) ≤ 1 + t/2 near zero and the logarithmic formula elsewhere."""
    if value <= Decimal("1e-15"):
        return Interval(1, (Decimal(1) + max(value, Decimal(0)) / 2).next_plus())
    x = Interval(value)
    p = 1 + x
    logarithm = Interval(p.lo.ln().next_minus(), p.hi.ln().next_plus())
    return (1 + 1 / x) * logarithm


def psi(x):
    # All applications have nonnegative exact argument.
    return Interval(scalar_psi(x.lo).lo, scalar_psi(x.hi).hi)


def slope(y):
    # ψ'(y)=∫₀¹ t/(1+t*y) dt lies between 1/2-y/3 and 1/2.
    # This avoids cancellation for very small user-specified tangencies.
    if y.hi < Decimal("1e-15"):
        return Interval((Decimal(".5") - y.hi / 3).next_minus(), Decimal(".5"))
    p = 1 + y
    logarithm = Interval(p.lo.ln().next_minus(), p.hi.ln().next_plus())
    return (y - logarithm) / (y * y)


def integer_floor(a):
    return int((a * Decimal(SCALE)).to_integral_value(rounding=ROUND_FLOOR))


def integer_ceil(a):
    return int((a * Decimal(SCALE)).to_integral_value(rounding=ROUND_CEILING))


def write_table(stream, p, first=0, end=None):
    def write_ints(*values):
        print(*values, file=stream)

    if p["scale"] != SCALE or not (1 <= p["N"] <= 720 and 1 <= p["B"] <= 128):
        raise ValueError("Unsupported witness dimensions or scale.")
    if Decimal(p["s"]) <= 0:
        raise ValueError("The normalized color surplus must be positive.")
    s = Interval(p["s"])
    N, B = p["N"], p["B"]
    bins = 8192
    Q = 1 + s

    h = p["h"]
    W = p["W"]
    if len(h) != B or len(W) != N + 1 or any(len(block) != B for block in W):
        raise ValueError("Witness has the wrong number of bands or knots.")
    for row in h:
        if len(row) != N + 1 or any(type(v) is not int for v in row):
            raise ValueError("Malformed height row.")
        if min(row) <= 0 or max(row) > SCALE or row != sorted(row):
            raise ValueError(
                "All height rows must be positive, nondecreasing and at most one."
            )
    band_denominator = p.get("band_denominator", B)
    band_numerators = p.get("band_numerators", list(range(B + 1)))
    if (
        type(band_denominator) is not int or band_denominator <= 0
        or not isinstance(band_numerators, list) or len(band_numerators) != B + 1
        or any(type(num) is not int for num in band_numerators)
        or band_numerators[0] != 0 or band_numerators[-1] != band_denominator
        or any(a >= b for a, b in zip(band_numerators, band_numerators[1:]))
    ):
        raise ValueError("Band endpoints must strictly partition [0,1].")
    band_edges = [Interval(num) / band_denominator for num in band_numerators]
    pressures = [psi(edge / s) for edge in band_edges]
    caps = [Q * (-u / Q).exp() for u in pressures]
    end = N if end is None else end
    if not 0 <= first < end <= N:
        raise ValueError("Invalid slab range.")
    if not (p.get("occupation_weights") is True and p.get("child_mass_cap") is True):
        raise ValueError("This verifier requires occupation and child mass controls.")
    if not (p.get("concave_inverse") is True and Decimal(p["cross_tangent"]) == Decimal(".4")):
        raise ValueError("This verifier requires the concave inverse and its .4 tangent.")
    maximum = caps[0]
    lower_cross = psi(1 / maximum) - 1
    L = slope(1 / s) / (s * Q)
    tang = Interval(".4")
    tangent_stats = []
    for point in (".05", ".85", "2", "3.4", "4.8", "6.2"):
        y = Interval(point)
        dy = slope(y)
        tangent_stats.append((dy, psi(y) - y * dy))
    for n, block in enumerate(W):
        for z, ww in enumerate(block):
            if len(ww) != 17 or any(type(a) is not int or a < 0 for a in ww):
                raise ValueError("Expected 17 nonnegative integer numerators.")
            if sum(ww[:10]) != h[z][n]:
                raise ValueError("The first ten weights must sum to the knot height.")
    write_ints(N, B, bins, first, end)
    import fast_bounds_slope as fast_bounds
    import sys
    fast_bounds.emit(stream,h,caps,s,first,end,sys.modules[__name__],p["occupation_slope"])
    for slab in range(first, end):
        eta = imin(L * (Interval(N - slab - 1) / N), s / maximum)
        feedback = L * (Interval(N - slab - 1) / N) / (1 - eta)
        for side in (0, 1):
            i = slab + side
            x0 = Interval(i) / N
            for z in range(B):
                ww = [Interval(Decimal(a) / Decimal(SCALE)) for a in W[i][z]]
                ww_primal = [w * Interval("2.71828") for w in ww[:10]]
                c0 = ww_primal[0] * caps[z + 1] - ww[10] * pressures[z + 1]
                cr = ww[10]
                weighted_slopes = zero
                c_hi_psi = zero
                for k, (dy, intercept) in enumerate(tangent_stats):
                    wp, wc = ww_primal[k + 1], ww[11 + k]
                    factor = wp * caps[z] / Q + wc
                    c0 += wp * caps[z] * (1 + pressures[z] / Q) + wc * pressures[z]
                    cr -= factor * intercept
                    weighted_slopes += factor * dy
                    c_hi_psi -= factor
                cr -= weighted_slopes * L * tang * tang
                planes = []
                for k, val in enumerate(("1", "1.5", "2.2")):
                    wp = ww_primal[7+k]
                    if W[i][z][7+k] == 0:
                        continue
                    kappa = x0 * Interval(val) / (s + x0)
                    factor = wp * (-kappa).exp()
                    planes.append((wp*caps[z], factor * (1+kappa)*s,
                                   factor*(1+kappa), -factor))
                for j in range(B):
                    beta = imax(zero, 1 / s - 1 / caps[j + 1])
                    root = Interval(max(Decimal(0), beta.lo.sqrt().next_minus()),
                                    beta.hi.sqrt().next_plus())
                    cxc = (ww[10]*lower_cross + weighted_slopes *
                           (feedback*beta + 2*L*tang*root - 1/s))
                    row = [c0, cr, -weighted_slopes/s, cxc, ww[10], c_hi_psi]
                    integers = [integer_floor(a.lo) for a in row]
                    integers.append(len(planes))
                    for plane in planes:
                        integers.extend(integer_floor(a.lo) for a in plane)
                    write_ints(*integers)
    # Bin enclosures for d -> ψ(d/b), ordered by child type.  Column 1
    # is also used for t -> ψ(t/b_lo), which is monotone in t.
    edges = [Interval(i) / bins for i in range(bins+1)]
    all_values = [[psi(d / b) for d in edges] for b in caps]
    for j in range(B):
        for i in range(bins):
            write_ints(integer_floor(all_values[j][i].lo), integer_ceil(all_values[j][i+1].hi),
                       integer_floor(all_values[j+1][i].lo), integer_ceil(all_values[j+1][i+1].hi))
    write_ints(int((1/(3*s*s)).hi.to_integral_value(rounding=ROUND_CEILING)))
    for j in range(B):
        write_ints(integer_floor(all_values[j][-1].lo),integer_floor(all_values[j+1][-1].lo))


def main():
    directory = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path, nargs="?", default=directory / "witness.json")
    parser.add_argument("--first", type=int, default=0)
    parser.add_argument("--end", type=int)
    args = parser.parse_args()
    with args.witness.open() as witness:
        policy = json.load(witness)
    print(f"Verifying q/Delta = {1 + Fraction(policy['s'])}.", flush=True)
    with tempfile.TemporaryDirectory() as tmp_dir:
        temporary = Path(tmp_dir)
        table = temporary / "bounds.txt"
        binary = temporary / "cover"
        with table.open("w") as output:
            write_table(output, policy, args.first, args.end)
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-O3",
                "-std=c++17",
                "-ftrapv",
                str(directory / "cover.cpp"),
                "-o",
                str(binary),
            ],
            check=True,
        )
        with table.open() as bounds:
            subprocess.run([str(binary)], stdin=bounds, check=True)


if __name__ == "__main__":
    main()
