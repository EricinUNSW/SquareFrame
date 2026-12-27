import SquareFrame.Estimates
import SquareFrame.Middle
import SquareFrame.GridPass

noncomputable section
namespace SF
open Real

/-- A purely arithmetic/geometric upper envelope. Neither eigenvalues nor
an assumed comparison with them occur in the statement of cap_lt. -/
def cap (x y u v w z : ℝ) : ℝ :=
  let m := min (D x - D y) (corners4 u v w z + strips4 u v w z y)
  if 20 ≤ x^2 ∧ y^2 < 5 ∧ Weyl x y ≤ 12 then min m 11 else m

theorem cap_lt {x y a u v w z : ℝ} (hy : 0 < y) (h : y < x) (ha : 2*a = x-y)
    (U : Walls a u v) (V : Walls a w z) :
    cap x y u v w z < Weyl x y := by
  have hmin : cap x y u v w z ≤
      min (D x-D y) (corners4 u v w z+strips4 u v w z y) := by
    unfold cap; dsimp only; split
    · exact min_le_left _ _
    · exact le_rfl
  apply count_bound hy h ha U V (hmin.trans (min_le_left _ _))
    (hmin.trans (min_le_right _ _)) _ low_pass middle thin_pass
    (discRange (hy.trans h) hy)
  intro he hf hg
  simp only [cap, if_pos (show 20 ≤ x^2 ∧ y^2 < 5 ∧ Weyl x y ≤ 12 from ⟨he,hf,hg⟩)]
  exact min_le_right _ _

theorem trial_le_cap {k : ℕ} {x r δ₁ δ₂ : ℝ} (hr : 0 < r)
    (h₁ : |δ₁| ≤ (1-r)/6) (h₂ : |δ₂| ≤ (1-r)/6)
    (T : TrialAt k r δ₁ δ₂ x) :
    (k:ℝ) ≤ cap x (r*x) (near x r δ₁) (far x r δ₁) (near x r δ₂) (far x r δ₂) := by
  obtain ⟨A,B,G⟩ := trial_bounds hr rfl h₁ h₂ T
  unfold cap; dsimp only; split
  · rename_i h
    exact le_min (le_min A B) (G h.1 h.2.1 h.2.2)
  · exact le_min A B

/-- All positive thresholds, with multiplicity represented by the dimension k. -/
theorem frame_count {k : ℕ} {x r δ₁ δ₂ : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hx : 0 < x)
    (h₁ : |δ₁| ≤ (1-r)/6) (h₂ : |δ₂| ≤ (1-r)/6)
    (T : TrialAt k r δ₁ δ₂ x) :
    (k:ℝ) < π*x^2*(1-r^2)/4 := by
  have h := cap_lt (mul_pos hr hx) (show r*x < x by nlinarith)
    (show 2*side x r = x-r*x by unfold side; ring) (actualWalls hx h₁) (actualWalls hx h₂)
  have hc := (trial_le_cap hr h₁ h₂ T).trans_lt h
  unfold Weyl at hc
  linarith only [hc]

/-- The only mathematical hypothesis beyond the geometry is the existence of
the data defined in Trial.lean at each eigenvalue. See §2 of the paper. -/
theorem strict_polya_of_trial {r δ₁ δ₂ : ℝ} {ev : ℕ → ℝ}
    (hr : 0 < r) (hr1 : r < 1)
    (h₁ : |δ₁| ≤ (1-r)/6) (h₂ : |δ₂| ≤ (1-r)/6)
    (spectral : HasTrialData r δ₁ δ₂ ev) :
    ∀ k : ℕ, 1 ≤ k → 4*π*k/(1-r^2) < ev k :=
  polya_reduction hr hr1 h₁ h₂ spectral low_pass middle thin_pass
    (fun _ hx => discRange hx (mul_pos hr hx))

end SF
end
