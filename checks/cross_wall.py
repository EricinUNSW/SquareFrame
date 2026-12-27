"""Cross-check the enlarged-offset square-frame T and L inequalities.

This standard-library implementation imports no solver or certificate.
Count corners via exact entry events, count low strip modes directly, and
check the thin strip rounding by inequalities on consecutive squares.
Input floors n,b are zero-based; the upper squared hole radius is b+1.
"""
from bisect import bisect_right
from functools import lru_cache
from itertools import product

P = 314159
BINS = [(30-h, 31+h) for h in range(10)]
PAIRS = tuple(product(range(10), repeat=2))


def check(ok, *witness):
    if not ok:
        raise ArithmeticError(witness)


def root(num, den, ceiling):
    """Largest integer r with r² den <= num. The upper bound is exclusive."""
    check(den > 0 and 0 <= num < den*ceiling*ceiling,
          "invalid root bracket", num, den, ceiling)
    lo, hi = 0, ceiling
    while lo+1 < hi:
        mid = (lo+hi)//2
        if den*mid*mid <= num:
            lo = mid
        else:
            hi = mid
    check(den*lo*lo <= num < den*(lo+1)**2, "bad rounding", num, den, lo)
    return lo


@lru_cache(None)
def entry_events(s, h, g):
    """For a²=m/s, tabulate the least m admitting each labelled corner mode."""
    entries = []
    for u, v in product(BINS[h], BINS[g]):
        den = (u*v)**2
        for i, j in product(range(1, 22, 2), repeat=2):
            num = 225*s*((i*v)**2 + (j*u)**2)
            entries.append(-(-num//den))
    return sorted(entries)


def thin():
    # At k=640 the largest rounded width is (8*40)/30, below 11.
    # So every odd index < 22 and every transverse index <= 11 suffices.
    check(8*40 < 11*30, "thin truncation")
    best, cells = None, 0
    for k in range(1, 641):
        # Per-axis upper bounds from the two opposite strips.
        strips = []
        for walls in BINS:
            cost = 0
            for u in walls:
                for n in range(1, 12):
                    # Bound 1000*(1 + 4*sqrt(k/10 - (30*n/u)^2)).
                    a = 1600000*k*u*u - (120000*n)**2
                    if a >= 0:
                        cost += 1001 + root(a, u*u, 32001)
            strips.append(cost)
        for h, g in PAIRS:
            corners = bisect_right(entry_events(10, h, g), k)
            total = 1000*corners + strips[h]+strips[g]
            slack = 1570*(k-1) - total
            check(slack >= 0, "thin", k, h, g, total, slack)
            if total > 0:
                case = slack, k, h, g
                if best is None or case < best:
                    best = case
            cells += 1
    print("T: ordered cells", cells, "minimum nonempty (slack, k, h, g)", best)
    check(cells == 64000 and best == (1452, 7, 9, 9), "thin totals", cells, best)


def strip_modes(d, level, u):
    # Physical transverse length d*u/6000. The longitudinal mode starts at
    # zero, and the full sum of scaled squares must be <= the threshold.
    w = (d*u)**2
    total = 0
    for n in range(1, 12):
        transverse = level*(6000*n)**2
        if transverse > level*w:
            break
        for j in range(21):
            if transverse + w*j*j > level*w:
                break
            total += 1
    return total


def low():
    # Count actual labelled pairs in b < i²+j² <= n by two binary searches.
    # No prefix histogram, disk-row square root or jump-point reduction.
    events = sorted(i*i+j*j for i, j in product(range(1, 21), repeat=2))
    passed_a, passed_b, cells, max_d = 0, 0, 0, 0
    special, best = [], None
    check(859*40 < 11*6000 and 440 < 21**2, "low truncation")
    for n in range(441):
        outer = bisect_right(events, n)
        for b in range(n):
            modes = outer-bisect_right(events, b)
            area = P*max(9*(n-b-1), 5*n)
            if 3600000*modes <= area:
                passed_a += 1
                continue
            if (n, b, modes) == (20, 4, 12):
                special.append((n, b, modes))
                continue
            level = b+1
            U = 400000*modes
            d = root(10000*n, 1, 2100)+1-root(10000*(P*n-U), P, 2100)
            check(0 < d <= 859, "low width", n, b, d)
            check((10000*U+P*d*d)**2 <= n*(200*P*d)**2, "width certificate", n, b, d)
            max_d = max(max_d, d)
            strips = [sum(strip_modes(d, level, u) for u in walls) for walls in BINS]
            for h, g in PAIRS:
                corners = bisect_right(entry_events(40000, h, g), d*d)
                total = corners + strips[h]+strips[g]
                slack = area - 3600000*total
                check(slack >= 0, "low", n, b, h, g, total, slack)
                case = slack, n, b, h, g
                if best is None or case < best:
                    best = case
                cells += 1
            passed_b += 1
    pairs = passed_a + passed_b + len(special)
    print("L: floor pairs", pairs, "A", passed_a, "B", passed_b, "G (n,b,modes)", special)
    print("L: ordered B cells", cells, "maximum d", max_d,
          "minimum (slack, n, b, h, g)", best)
    check((pairs, passed_a, passed_b, cells) == (97020, 96957, 62, 6200),
          "low totals", pairs, passed_a, passed_b, cells)
    check(special == [(20, 4, 12)] and max_d == 859 and best[0] == 987516,
          "low witnesses", special, max_d, best)


if __name__ == "__main__":
    thin()
    low()
    print("PASS: expanded walls")
