#!/usr/bin/env python3
"""Independent integer/rational checks for the SquareFrame revision.

Only the Python standard library is required.  No stored numerical answers,
tables or Lean executables are used to generate the test values.  As an extra
consistency check the generated Farey certificate is compared, as data, with
the literals in the sibling Lean source.  Run with python -B certificates.py.
"""
from bisect import bisect_right
from fractions import Fraction
from functools import lru_cache
from math import isqrt
from pathlib import Path
import re

P = 314159
C = 400000
END = 1000000


def require(ok, *details):
    """Do not let python -O disable a proof obligation."""
    if not ok:
        raise ArithmeticError(details)


def make_counter():
    """Store one sorted squared distance per ordered point, including ties.

    Generate the squares by successive odd differences. Every pair whose
    squared distance is less than END lies in this square of positive indices.
    Queries use a right bisection instead of a row sum or a histogram.
    """
    squares = []
    distance = 0
    odd = 1
    while distance + odd < END:
        distance += odd
        odd += 2
        squares.append(distance)
    points = sorted(a + b for a in squares for b in squares if a + b < END)

    def count(n):
        require(0 <= n < END, "F domain", n)
        return bisect_right(points, n)

    require(count(0) == 0 and count(19) == 11 and count(20) == 13, "F checks")
    print(f"F: positive ordered points 0 < i^2+j^2 < {END}: {len(points)}")
    return count


def middle(count):
    """Check walk, and independently evaluate the uncompressed inequality.

    Each block [lo,hi) updates its conservative peak before testing its target.
    The second scan is pointwise, with the exact peak for each separate n.
    """
    lo = blocks = active = covered = 0
    peak = P
    best = (10**40,)
    while lo < END:
        blocks += 1
        require(blocks <= 15000, "walk exhausted its fuel", lo)
        hi = min(END, lo + max(1, max(0, isqrt(lo) - 45) // 5))
        first, last = 4*lo//9 + 1, 4*hi//9
        if first <= last:
            peak = max(peak, P*(last+1) - C*count(first))
        if hi > 441:
            slack = P*lo - C*count(hi-1) - peak
            require(slack >= 0, "walk", lo, hi, slack)
            best = min(best, (slack, lo, hi-1))
            covered += hi - max(441, lo)
            active += 1
        lo = hi
    require(lo == END and covered == END - 441, "walk coverage", lo, covered)
    print(f"M block scan: fuel=15000 blocks={blocks} active={active} n={covered}")
    print("M minimum block slack, first n, last n (units 1/400000):", best)
    inner = 0
    exact_peak = (-1, 0)
    minimum = (10**40,)
    for n in range(441, END):
        while 9*inner <= 4*(n+1):
            val = P*(inner+1) - C*count(inner)
            if val > exact_peak[0]:
                exact_peak = (val, inner)
            inner += 1
        slack = P*n - C*count(n) - exact_peak[0]
        require(slack >= 0, "pointwise", n, exact_peak, slack)
        minimum = min(minimum, (slack, n, exact_peak[1]))
    print("M exact pointwise minimum, n, j (units 1/400000):", minimum)


def bins(m, s, level):
    """All ordered pairs of ten width bins. Width is sqrt(m/s)*h/30.

    Count angular modes by a nested enumeration. Count ordinary longitudinal
    strip modes by enumerating all admissible indices. For the thin relaxed
    strip the square root is bounded by an integer found by bisection.
    """
    require(m > 0 and s > 0 and level >= 0 and m*40**2 < s*330**2,
            "width cap", m, s, level)
    scale = 1 if level else 1000

    @lru_cache(maxsize=None)
    def corner(h, g):
        return sum(900*s*(i*i*g*g + j*j*h*h) <= 4*m*h*h*g*g
                   for i in range(1, 22, 2) for j in range(1, 22, 2))

    @lru_cache(maxsize=None)
    def strip(h):
        total = 0
        for l in range(1, 12):
            remainder = m*h*h - 900*s*l*l
            if remainder < 0:
                break
            if level:
                total += sum(j*j*m*h*h <= level*remainder
                             for j in range(isqrt(level)+1))
            else:
                num, den = 16000000*remainder, s*h*h
                a, b = 0, 1
                while b*b*den <= num:
                    b *= 2
                while b > a+1:
                    mid = (a+b)//2
                    if mid*mid*den <= num:
                        a = mid
                    else:
                        b = mid
                require(a*a*den <= num < b*b*den, "strip bracket", h, l)
                total += 1000+b
        return total

    axes = [(30-i, 31+i) for i in range(10)]
    for i, wall1 in enumerate(axes):
        for j, wall2 in enumerate(axes):
            count = scale*sum(corner(h, g) for h in wall1 for g in wall2)
            count += sum(strip(h) for h in wall1+wall2)
            yield i, j, count


def thin():
    best = (10**40,)
    total = 0
    for k in range(1, 641):
        for h, g, upper in bins(k, 10, 0):
            slack = 1570*(k-1) - upper
            require(slack >= 0, "thin", k, h, g, slack)
            if upper:
                best = min(best, (slack, k, h, g))
            total += 1
    require(total == 640*100, "T coverage")
    print(f"T: ordered cells={total}")
    print("T minimum nonempty slack, k, h, g (units 1/1000):", best)


def low(count):
    by_area = by_width = cases = 0
    seen = []
    max_d = 0
    best = square_min = (10**40,)
    for n in range(1, 441):
        for b in range(n):
            U = C*(count(n)-count(b))
            L = P*max(9*(n-b-1), 5*n)
            if 9*U <= L:
                by_area += 1
                continue
            if (n,b,U) == (20,4,4800000):
                seen.append((n,b))
                continue
            require(P*n >= U, "negative radicand", n,b)
            d = isqrt(10000*n)+1-isqrt((10000*(P*n-U))//P)
            square = 40000*n*(P*d)**2 - (10000*U + P*d*d)**2
            require(0 < d <= 859 and square >= 0, "width", n,b,d,square)
            square_min = min(square_min, (square,n,b,d))
            max_d = max(max_d,d)
            by_width += 1
            for h, g, upper in bins(d*d,40000,b+1):
                slack = L-9*C*upper
                require(slack >= 0, "low", n,b,h,g,upper,slack)
                best = min(best, (slack,n,b,h,g))
                cases += 1
    pairs = by_area + by_width + len(seen)
    require(pairs == 441*440//2 and cases == by_width*100 and seen == [(20,4)],
            "L coverage", pairs, cases, seen)
    print(f"L: floor pairs={pairs} A={by_area} B={by_width} G(n,b)={seen}")
    print(f"L: ordered cells={cases} max d={max_d}")
    print("L minimum squared-certificate difference, n, b, d:", square_min)
    print("L minimum B slack, n, b, h, g (units 1/3600000):", best)


def angles():
    """Generate and check the exact nodes and all 18 competing phases.

    Farey recurrence generates denominators without sorting rationals.
    The shifted remainders are computed as fractional parts of Fractions.
    """
    a, b, c, d = 0, 1, 1, 17
    grid = [Fraction(a,b)]
    while c <= d:
        require(b*c - a*d == 1 and b+d > 17, "gap", a,b,c,d)
        grid.append(Fraction(c,d))
        step = (17+b)//d
        a,b,c,d = c,d,step*c-a,step*d-b
    require(len(grid) == 97 and grid[-1] == 1, "angle coverage")
    weights = list(range(1,10)) + list(range(9,0,-1))
    require(sum(weights) == 90 and sum(w*(2*i-17)**2 for i,w in enumerate(weights)) == 5370,
            "moments")
    heights = {}
    bounds = {}
    for x in grid:
        values = [sum(w*(((i-j)*x) % 1) for i,w in enumerate(weights))
                  for j in range(18)]
        m = min(values)*x.denominator
        require(m.denominator == 1, "residue", x)
        bounds[x] = m.numerator
        heights[x] = 1 - min(values)/45
        require(heights[x] >= 0, "negative envelope", x)
    generated = []
    for left, right in zip(grid,grid[1:]):
        chord = (right-left)*(heights[left]+heights[right])/2
        val = 1000000*chord/(1+Fraction(3,2)*left**2)
        toll = -(-val.numerator//val.denominator)
        require(toll-1 < val <= toll, "ceiling", left)
        generated.append((left.numerator,left.denominator,bounds[left],toll))
    generated.append((1,1,bounds[grid[-1]],0))
    total = sum(toll for _,_,_,toll in generated)
    require(total < 155000, "E", total)
    print(f"E: gaps={len(grid)-1} phase sums={len(grid)*18} ceilings={total}/1000000")
    source = Path(__file__).resolve().parent.parent / "SquareFrame" / "Angles.lean"
    if source.is_file():
        spec = source.read_text(encoding="utf-8").split("def first : Node :=",1)[1]
        spec = spec.split("set_option",1)[0]
        facts = re.findall(r"⟨(\d+),(\d+),(\d+),(\d+)⟩", spec)
        require([tuple(map(int,v)) for v in facts] == generated,
                "Angles.lean literal certificate differs")
        print("E: all 97 generated (a,b,m,toll) records equal the Lean literals.")
    else:
        print("E: sibling Angles.lean absent; source comparison skipped.")


if __name__ == "__main__":
    F = make_counter()
    middle(F)
    thin()
    low(F)
    angles()
    print("PASS: finite arithmetic only. The exceptional case needs a separate proof.")
