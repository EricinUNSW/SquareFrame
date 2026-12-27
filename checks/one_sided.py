"""Rebuild the slope certificate and check both inward limits of every gap.

Run with python -O -B checks/one_sided.py. All tests use integers or fractions.
The Lean table is read only after the independent calculation is complete.
"""

from fractions import Fraction
from itertools import pairwise
from math import ceil
from pathlib import Path
import re


HALF = tuple(range(1, 10))
WEIGHTS = HALF + HALF[::-1]
SIZE = len(WEIGHTS)
MASS = sum(WEIGHTS)
SCALE = 1_000_000


def phase_minimum(x):
    """Compute the minimum at slope p/q in units of 1/(MASS*q)."""
    p, q = x.as_integer_ratio()
    # Enumerate phase h/q directly. Each open phase interval of length
    # 1/q has no jumps and the weighted sum increases by MASS in these units.
    values = [
        sum(w * ((h + i * p) % q) for i, w in enumerate(WEIGHTS))
        for h in range(q)
    ]
    m = min(values)
    if not 0 <= m <= max(values) + MASS <= MASS * q - m:
        raise ArithmeticError(f"two-sided phase bound failed at {x}")
    return m


def inward_limits(x, direction, interior, minimum):
    """Check the limit from the right (+1) or left (-1), scaled by q."""
    p, q = x.as_integer_ratio()
    s, t = interior.as_integer_ratio()
    checked = jumps = 0
    for j in range(SIZE):
        total = 0
        for i, w in enumerate(WEIGHTS):
            k = i - j
            # The floor at an interior point stays fixed on the open gap.
            # Compute the limit with this floor, even for negative k.
            limit = k * p - q * ((k * s) // t)
            actual = (k * p) % q
            # At an integer, approaching the argument from below gives
            # fractional part 1 in the limit, though the actual value is 0.
            jump = actual == 0 and direction * k < 0
            if limit != (q if jump else actual) or actual > limit:
                raise ArithmeticError(
                    f"limit mismatch at {x}, direction={direction}, i={i}, j={j}"
                )
            total += w * limit
            checked += 1
            jumps += jump
        if total < minimum:
            raise ArithmeticError(f"endpoint envelope too small at {x}, j={j}")
    return checked, jumps


def rebuild():
    moment = sum(w * (2 * i - 17) ** 2 for i, w in enumerate(WEIGHTS))
    if (MASS, moment) != (90, 5370):
        raise ArithmeticError(f"unexpected weight data: {MASS}, {moment}")
    grid = sorted({Fraction(p, q) for q in range(1, SIZE) for p in range(q + 1)})
    minima = {x: phase_minimum(x) for x in grid}
    phases = sum(x.denominator for x in grid)
    heights = {
        x: 1 - Fraction(2 * m, MASS * x.denominator) for x, m in minima.items()
    }
    rows = []
    raw = Fraction(0)
    checked = jumps = 0
    for left, right in pairwise(grid):
        a, b = left.as_integer_ratio()
        c, d = right.as_integer_ratio()
        if b * c - a * d != 1 or b + d < SIZE:
            raise ArithmeticError(f"bad gap from {left} to {right}")
        interior = Fraction(a + c, b + d)
        for x, direction in ((left, 1), (right, -1)):
            count, hits = inward_limits(x, direction, interior, minima[x])
            checked += count
            jumps += hits

        # Integrate the chord and apply the density bound at the left end.
        area = (right - left) * (heights[left] + heights[right]) / 2
        cost = area / (1 + Fraction(3, 2) * left**2)
        raw += cost
        rows.append((a, b, minima[left], ceil(SCALE * cost)))
    rows.append((1, 1, minima[grid[-1]], 0))
    counts = (len(grid), phases, checked, jumps)
    if counts != (97, 1136, 62208, 1938):
        raise ArithmeticError(f"unexpected coverage: {counts}")
    units = sum(row[3] for row in rows)
    if units != 153930 or not raw <= Fraction(units, SCALE) < Fraction(31, 200):
        raise ArithmeticError(f"incorrect integral bound: raw={raw}, units={units}")
    print(f"E: mass={MASS} variance={Fraction(moment, 4 * MASS)}")
    print(f"E: endpoints={len(grid)} intervals={len(grid)-1} phases={phases}")
    print(f"E: one-sided limits={checked} jumps={jumps}")
    print(f"E: raw bound truncated to 17 decimal places=0.{raw * 10**17 // 1:017d}")
    print(f"E: rounded units={units} slack={155000 - units} scale={SCALE}")
    return rows


def compare_lean(rows):
    path = Path(__file__).resolve().parents[1] / "SquareFrame" / "Angles.lean"
    source = path.read_text(encoding="utf-8")
    table = re.search(
        r"^def first\s*:\s*Node\s*:=\s*(⟨[^⟩]*⟩)\s+"
        r"def rest\s*:\s*List Node\s*:=\s*\[([^\]]*)\]\s*$",
        source, re.MULTILINE,
    )
    if table is None:
        raise ValueError("cannot locate first and rest in Angles.lean")
    entries = [table[1], *re.split(r",\s*(?=⟨)", table[2].strip())]
    if len(entries) != len(rows):
        raise ValueError(f"expected {len(rows)} Lean nodes, found {len(entries)}")
    for index, (entry, expected) in enumerate(zip(entries, rows, strict=True)):
        node = re.fullmatch(r"⟨\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*⟩", entry)
        if node is None or tuple(map(int, node.groups())) != expected:
            raise ValueError(f"Lean node {index}: found {entry!a}, expected {expected}")
    print(f"E: matching Lean nodes={len(entries)} fields per node=4")


if __name__ == "__main__":
    compare_lean(rebuild())
    print("PASS: one-sided checks")
