import SquareFrame

open Real MeasureTheory

example {r a b : ℝ} {ev : ℕ → ℝ}
    (hr : 0 < r) (hu : r < 1) (ha : |a| ≤ (1-r)/6) (hb : |b| ≤ (1-r)/6)
    (data : SF.HasWeakData r a b ev) :
    ∀ k : ℕ, 1 ≤ k → 4*π*k / volume.real (SF.frame r a b) < ev k :=
  SF.strict_polya_area hr hu ha hb data

example {r a b : ℝ} {ev : ℕ → ℝ}
    (hr : 0 < r) (hu : r < 1) (ha : |a| ≤ (1-r)/6) (hb : |b| ≤ (1-r)/6)
    (data : SF.HasWeakData r a b ev) :
    ∀ k : ℕ, 1 ≤ k → 4*π*k/(1-r^2) < ev k :=
  SF.strict_polya_of_weak_data hr hu ha hb data

example {k : ℕ} {r a b : ℝ} {S : Set ℝ}
    (hk : 1 ≤ k) (hr : 0 < r) (hu : r < 1)
    (ha : |a| ≤ (1-r)/6) (hb : |b| ≤ (1-r)/6)
    (hn : S.Nonempty)
    (h : ∀ e ∈ S, 0 < e ∧ ∃ μ : Fin k → ℝ,
      (∀ i, μ i ≤ e/π^2) ∧ SF.WeakData μ r a b (Real.sqrt e/π)) :
    4*π*k/(1-r^2) < sInf S :=
  SF.strict_polya_minmax hk hr hu ha hb hn h

#print axioms SF.strict_polya_area
#print axioms SF.strict_polya_of_weak_data
#print axioms SF.strict_polya_minmax
