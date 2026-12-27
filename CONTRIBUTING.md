# Reviewing SquareFrame

A useful report can be a corrected inequality, a small failing input, a formal statement that is weaker than the paper claim, or a reproducible build discrepancy. English and Chinese are both welcome.

## Suggested starting points

| Question | Inspect | Try |
|---|---|---|
| Does the analytic input match the operator? | [Written realization](docs/Analysis.md) and [Lean definitions](SquareFrame/Core.lean) | Track the factor $r^2$ in the hole mass and $x^2$ under dilation. Check the normalizations of the zero mode and both weight-20 modes. |
| Does strictness survive the infimum? | [Projection](docs/Projection.md), [Margin](SquareFrame/Margin.lean) and [Variational](SquareFrame/Variational.lean) | Reproduce the jump at $W=12$ with `python3 -B checks/threshold.py`. |
| Do the parameter cases leave any gap? | [Cases](docs/Cases.md) and [Scalar](SquareFrame/Scalar.lean) | Trace $3y=2x$, $13y=8x$, $x=21$, $x=1000$ and the endpoints of the offset cells. |
| Could finite arithmetic have a rounding error? | [Checks](checks/) and [log](records/arithmetic.log) | Rebuild a bound with a different summation order or independently enclose the equality cases. |
| Which axioms and data actually enter the final types? | [Kernel tests](tests/Kernel.lean), [full tests](tests/Full.lean) and [axiom output](records/axioms.log) | Run the two Lean modes in the [README](README.md). Compare the typed statements and the definitions they use. |

## Reports and changes

Use the [review template](.github/ISSUE_TEMPLATE/review.md). Give the revision, precise claim and earliest failing step. For numerical evidence specify the discretization, error bound and treatment of multiplicity. A variational upper bound and a floating-point approximation have different implications for a proposed lower bound.

For a change, keep the relevant statement test, proof, written estimate and independent check consistent. List any additional assumptions. Preserve a small test for a newly discovered boundary case. Identify source material and any AI involvement, and distinguish what was generated from what you checked. Avoid committing local caches, credentials or machine-specific paths.

The [CI workflow](.github/workflows/check.yml) uses [Lean Action](https://github.com/leanprover/lean-action) for setup. It runs the core and full checks separately. A new snapshot can refresh the records with `python3 -B verify.py --kernel-only --record` followed by `python3 -B verify.py --replay --record`. The archive manifest is a snapshot of the supplied files. It is deliberately outside the per-change CI gate.

## Provenance and scope

The starting point was a supplied Chinese mathematical draft about a square hole with coordinate offsets bounded by $(1-r)/10$. AI-assisted work revised the mathematical argument, extended the sufficient range to $(1-r)/6$, developed the Lean project and produced the arithmetic cross-checks. Different computational methods can expose different mistakes. They can still share a mistaken translation of the original problem. Scrutiny of that translation is particularly valuable.

The layout takes inspiration from [OpenAI's mathematics repository](https://github.com/openai/math) and [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures). Here each claimed result is paired with an inspectable statement, its assumptions and a way of testing it. Neither project is involved in reviewing this work.

See [The Unlicense](LICENSE) for the project's terms. Identify any third-party material in a contribution and preserve its applicable notices.
