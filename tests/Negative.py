"""Deliberately inject two arithmetic errors in memory. No project files change."""
from pathlib import Path
import runpy

CHECKS = Path(__file__).resolve().parents[1] / "checks"


def expect_failure(fn, value, kind, fragment):
    try:
        fn(value)
    except kind as exc:
        if fragment not in str(exc):
            raise
        print("Rejected as expected:", exc)
    else:
        raise RuntimeError("checker accepted the altered data")


def main():
    angles = runpy.run_path(str(CHECKS / "one_sided.py"))
    rows = list(angles["rebuild"]())
    angles["compare_lean"](rows)
    a, b, m, toll = rows[0]
    rows[0] = (a, b, m, toll + 1)
    expect_failure(angles["compare_lean"], rows, ValueError, "Lean node 0:")

    middle = runpy.run_path(str(CHECKS / "reverse_middle.py"))
    counts = middle["disk_counts"]()
    middle["reverse_middle"](counts)
    counts[586] += 1
    expect_failure(middle["reverse_middle"], counts, ArithmeticError, "negative slack")
    print("PASS: both intentional errors were detected.")


if __name__ == "__main__":
    main()
