# SquareFrame

**Strict Dirichlet Pólya inequality for a square with an offset square hole**

[中文复审报告](docs/Review.zh.md) · [中文证明 PDF](docs/SquareFrame.pdf) · [TeX](docs/SquareFrame.tex) · [English proof](docs/Analysis.md) · [Audit records](records/) · [How to review](CONTRIBUTING.md)

**Status.** Computer-assisted mathematical proof submitted here for scrutiny. Partial formalization in Lean 4. The realization of the analytic data for the actual Laplacian is a written argument. Three finite evaluations use the Lean compiler. AI assisted the revision, formalization and checks. No claim of priority, peer review or optimal displacement is made.

## Statement

Take the open unit square $Q=(-1/2,1/2)^2$. Remove the closed square $K=\delta+[-r/2,r/2]^2$ with parallel sides. Suppose

$$
0<r<1,\qquad |\delta_1|,\ |\delta_2|\le\frac{1-r}{6}.
$$

Impose homogeneous Dirichlet conditions on **both** boundaries of $\Omega=Q\setminus K$. With eigenvalues in nondecreasing order, repeated with multiplicity starting at one, the result is

$$
\boxed{\lambda_k(\Omega)>\frac{4\pi k}{|\Omega|}=\frac{4\pi k}{1-r^2}\quad(k\ge1).}
$$

The proof also gives $\lambda_{12}\ge(40403/2000)\pi^2$ for $r\ge12/25$ under the same displacement conditions. See [the two-mode argument](docs/Projection.md). This corollary is independent of all three large enumerations.

## Read the proof

Put $y=rx$ and count eigenvalues **at or below** $\pi^2x^2$. We prove $N<\pi(x^2-y^2)/4$ for every $x>0$. At $x=\sqrt{\lambda_k}/\pi$ this gives the strict result, including repeated eigenvalues.

| Step | What a reader can check | Lean entry points |
|---|---|---|
| [Analysis](docs/Analysis.md) | Why filling the hole and cutting eight rectangles bound the count. Precisely which analytic objects realize the assumptions. | [Domain](SquareFrame/Domain.lean), [Core](SquareFrame/Core.lean), [Form](SquareFrame/Form.lean), [Trial](SquareFrame/Trial.lean) |
| [Projection](docs/Projection.md) | Resolve the only exceptional floor pair $(20,4)$ using the modes $(2,4)$ and $(4,2)$. Keep the test square fixed near a discontinuity. | [Exception](SquareFrame/Exception.lean), [Margin](SquareFrame/Margin.lean) |
| [Disk estimate](docs/Disk.md) | Control the unbounded range using an 18-point average and 96 rational slope intervals. | [Estimates](SquareFrame/Estimates.lean), [Angles](SquareFrame/Angles.lean) |
| [All cases](docs/Cases.md) | Check the six ranges, every rounding direction and the three finite certificates. | [Scalar](SquareFrame/Scalar.lean), [Main](SquareFrame/Main.lean), [Dirichlet](SquareFrame/Dirichlet.lean) |

The Chinese supplements cover [variational comparisons and projection](docs/Exception.md), [thin frames](docs/Thin.md), and [disk estimates](docs/High.md). The standard spectral framework is also discussed in [Laugesen's lecture notes](https://arxiv.org/abs/1203.2344).

## Reproduce

Use Python 3.10 or newer. All Python checks use the standard library. Substitute `python` for `python3` as needed. For a quick check of a downloaded snapshot, run from its root

```sh
python3 -B verify.py --hashes --arithmetic-only
```

For Lean, use Git and [elan](https://github.com/leanprover/elan) with Lake on the path. The [toolchain](lean-toolchain) and [dependency lock](lake-manifest.json) pin Lean 4.32.1 and Mathlib with its dependencies. The first setup downloads dependencies and compiled Mathlib artifacts. Keep the lock file.

```sh
lake exe cache get
python3 -B verify.py --kernel-only
python3 -B verify.py --replay
```

* `--kernel-only` builds the core, checks [the statements](tests/Kernel.lean) and audits the axioms of 193 theorems. The three Boolean checks T, L and M are explicit hypotheses. This mode does not import the modules that use `native_decide`.
* `--replay` runs all six arithmetic scripts, builds the full library, checks [both](tests/Kernel.lean) [statement files](tests/Full.lean), audits 216 public theorems and replays 28 project modules plus the root with `leanchecker`. With no flags only the replay is omitted from this full check.
* `--record` refreshes the corresponding files under [records](records/). Use `--hashes` on the unmodified snapshot. The [manifest](MANIFEST.sha256) checks file integrity against the included list, not authorship.
* An offline installation can append `--packages-dir PATH` pointing at the parent of the nine prebuilt dependency checkouts. The runner checks their Git revisions against the lock. The recorded Windows run used this mode. The [Linux workflow](.github/workflows/check.yml) uses the ordinary Lake path.

For a negative control, run `python3 -I -B -O tests/Negative.py`. [This test](tests/Negative.py) changes the first slope cost and one disk count in memory. It fails if either altered input is accepted.

## Exactly what Lean proves

The area in `SF.strict_polya_area` is Lebesgue measure of a **concrete set**. The eigenvalue sequence `ev` is a parameter satisfying `SF.HasWeakData`. Inspect the [definition](SquareFrame/Core.lean), [final theorem](SquareFrame/Dirichlet.lean), and [typed tests](tests/Full.lean) together. The analytic hypothesis includes positivity, monotonicity, rectangle bases, weak equations, and identities for extension, projection and restriction. [Analysis](docs/Analysis.md) constructs them mathematically for the Dirichlet eigenfunctions. A second argument, `SF.strict_polya_minmax`, accepts trial data for a nonempty set of upper levels and proves a strict bound for its infimum.

| Audit | Scope |
|---|---|
| [Core](records/core-axioms.log) | `SF.strict_polya_from_checks` exposes the three evaluations. `SF.disk_estimate`, `SF.frame_area` and `SF.twelfth_lower` use at most the standard axioms. |
| [Full](records/axioms.log) · [JSON](records/theorems.json) | 201 of 216 theorems use at most `propext`, `Classical.choice`, `Quot.sound`. The other 15 depend on one or more of the three compiler-backed decisions in [GridPass](SquareFrame/GridPass.lean) and [Middle](SquareFrame/Middle.lean). |
| [Arithmetic](records/arithmetic.log) | Integer and rational cross-checks, including different counting orders. Python output is never a premise of a Lean proof. |
| [Build](records/build.log) · [Replay](records/replay.log) | Tool versions and local module coverage. Replay uses Lean's own kernel relative to imported dependencies. It retains compiler-backed axioms. |

The audit script inventories the public `theorem` declarations in this project's source format. Its text checks complement actual type checking and `#print axioms`. A successful run says nothing by itself about the correctness of the paper-to-formal translation. [Review suggestions](CONTRIBUTING.md) focus on that boundary.

## License

[The Unlicense](LICENSE) covers the original SquareFrame code and proof documents. You may use, modify and redistribute them, including commercially, without an attribution requirement. Third-party dependencies and cited works retain their own terms.
