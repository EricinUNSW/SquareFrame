"""Check the middle range by minimizing over the outer radius for each b.

For 441 <= n < 10**6 and 0 <= 9*b <= 4*(n+1), verify
    400000 * (F(n) - F(b)) <= 314159 * (n - b - 1).
F(m) counts ordered positive integer pairs with i**2 + j**2 <= m.
All comparisons use integers. Run with python -O -B checks/reverse_middle.py.
"""

from array import array
from itertools import accumulate
from math import isqrt


FIRST = 441
LAST = 999_999
P = 314_159
SCALE = 400_000


def disk_counts():
    """Compute every jump of F twice and require entrywise agreement."""
    # The sum-of-two-squares formula counts signed ordered representations
    # of m > 0 as 4 * sum(chi_4(d) for d dividing m). Each positive pair has
    # four sign choices. At a square there are also four points on the axes.
    sieve = array("q", [0]) * (LAST + 1)
    for d in range(1, LAST + 1, 2):
        chi = 1 if d % 4 == 1 else -1
        for m in range(d, LAST + 1, d):
            sieve[m] += chi
    for i in range(1, isqrt(LAST) + 1):
        sieve[i * i] -= 1

    # Independently enumerate 1 <= i <= j. A diagonal point has one order,
    # and each strictly off-diagonal point has two. The upper edge is closed.
    direct = array("q", [0]) * (LAST + 1)
    for i in range(1, isqrt(LAST // 2) + 1):
        square = i * i
        direct[2 * square] += 1
        for j in range(i + 1, isqrt(LAST - square) + 1):
            direct[square + j * j] += 2
    for m, (a, b) in enumerate(zip(sieve, direct, strict=True)):
        if a != b:
            raise ArithmeticError(f"jump mismatch at m={m}: sieve={a}, direct={b}")

    counts = array("q", accumulate(direct))
    print(f"M: matching jumps={len(counts)} F({LAST})={counts[LAST]}")
    return counts


def reverse_middle(counts):
    # The slack is G(n) - G(b) - P. For a fixed b the admissible n form
    # a suffix starting at max(FIRST, ceil(9*b/4) - 1). Descending b only
    # extends this suffix to the left, so each n is visited exactly once.
    def g(n):
        return P * n - SCALE * counts[n]

    n = best_n = LAST
    suffix_min = g(n)
    minimum = None
    pairs = 0
    last_b = 4 * (LAST + 1) // 9
    for b in range(last_b, -1, -1):
        lower = max(FIRST, (9 * b + 3) // 4 - 1)
        if 9 * b > 4 * (lower + 1) or (lower > FIRST and 9 * b <= 4 * lower):
            raise ArithmeticError(f"incorrect lower endpoint at b={b}: {lower}")
        while n > lower:
            n -= 1
            value = g(n)
            if value <= suffix_min:
                suffix_min, best_n = value, n
        pairs += LAST - lower + 1
        slack = suffix_min - g(b) - P
        if slack < 0:
            raise ArithmeticError(f"negative slack {slack} at n={best_n}, b={b}")
        candidate = (slack, best_n, b)
        if minimum is None or candidate < minimum:
            minimum = candidate

    # Count the same region in the opposite order, including both endpoints.
    by_n = sum(4 * (k + 1) // 9 + 1 for k in range(FIRST, LAST + 1))
    if n != FIRST or pairs != by_n or pairs != 222_222_956_439:
        raise ArithmeticError(f"coverage mismatch: first={n}, by_b={pairs}, by_n={by_n}")
    if minimum != (15_834, 586, 259):
        raise ArithmeticError(f"unexpected minimum (slack, n, b): {minimum}")
    print(f"M: outer n={LAST - FIRST + 1} inner b={last_b + 1} pairs={pairs}")
    print("M: minimum (slack, n, b) in units of 1/400000:", minimum)


if __name__ == "__main__":
    reverse_middle(disk_counts())
    print("PASS: reverse middle")
