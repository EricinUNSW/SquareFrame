import SquareFrame.Margin
import SquareFrame.Boundary

/-! Regression checks for the actual statements, independently written.
No compiled decision is imported in this target. -/
open Real MeasureTheory

example {t : ℝ} (ht : 0 < t) :
    let n := ⌊t^2⌋₊
    let count : ℕ := ∑ i ∈ Finset.range n.sqrt, (n - (i+1)^2).sqrt
    let Δ := π*t^2/4 - (count : ℝ)
    169/200*t-37 ≤ Δ ∧ Δ ≤ 231/200*t+95 :=
  SF.disk_estimate ht

example {r a b : ℝ} (hr : 0 < r) (hu : r < 1)
    (ha : |a| ≤ (1-r)/6) (hb : |b| ≤ (1-r)/6) :
    volume.real {p : ℝ × ℝ | |p.1| < 1/2 ∧ |p.2| < 1/2 ∧
      ¬ (|p.1-a| ≤ r/2 ∧ |p.2-b| ≤ r/2)} = 1-r^2 :=
  SF.frame_area hr hu ha hb

example {r a b : ℝ} {ev : ℕ → ℝ}
    (hr : 0 < r) (hu : r < 1) (ha : |a| ≤ (1-r)/6) (hb : |b| ≤ (1-r)/6)
    (data : SF.HasWeakData r a b ev)
    (T : SF.thinTest = true) (L : SF.lowTest = true) (M : SF.walk 15000 0 314159 = true) :
    ∀ k : ℕ, 1 ≤ k → 4*π*k/(1-r^2) < ev k :=
  SF.strict_polya_from_checks hr hu ha hb data T L M

example {r a b : ℝ} {ev : ℕ → ℝ}
    (hr : 12/25 ≤ r) (hu : r < 1) (ha : |a| ≤ (1-r)/6) (hb : |b| ≤ (1-r)/6)
    (data : SF.HasWeakData r a b ev) : 40403/2000 * π^2 ≤ ev 12 :=
  SF.twelfth_lower hr hu ha hb data

#print axioms SF.disk_estimate
#print axioms SF.frame_area
#print axioms SF.strict_polya_from_checks
#print axioms SF.twelfth_lower
