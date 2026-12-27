import SquareFrame.Exception

/-! An exact diagnostic for the strengthened displacement bound.
It excludes extending the old auxiliary I₄ ≥ ρ inequality by itself.
It is not a counterexample to the spectral inequality. -/
noncomputable section
namespace SF
open Real

theorem outer_example :
    let r : ℝ := 49/100
    let v : ℝ := 2/25
    let s : ℝ := 20
    (1-r)/10 < |v| ∧ |v| ≤ (1-r)/6 ∧
    s*r^2 < 5 ∧ π/4*(s-s*r^2) ≤ 12 ∧
    sfDiag 4 (sfRadius s) v < sfRadius s ∧
    (∀ a b : ℝ, sfAlpha s * (a^2+b^2) ≤ sfMass (sfRadius s) v 0 a b) := by
  let r : ℝ := 49/100
  let v : ℝ := 2/25
  let s : ℝ := 20
  have h1 : 0 < 2*(4*π)*v - π/2 := by unfold v; linarith [pi_pos]
  have h2 : 2*(4*π)*v - π/2 < π := by unfold v; linarith [pi_pos]
  have h3 : cos (2*(4*π)*v) < 0 := by
    have ht := Real.sin_pos_of_pos_of_lt_pi h1 h2
    rw [Real.sin_sub,Real.cos_pi_div_two,Real.sin_pi_div_two] at ht
    linarith
  have h4 : 0 < 2*π-4*π*sfRadius s := by unfold sfRadius s; linarith [pi_pos]
  have h5 : 2*π-4*π*sfRadius s < π := by unfold sfRadius s; linarith [pi_pos]
  have h6 := Real.sin_pos_of_pos_of_lt_pi h4 h5
  rw [Real.sin_two_pi_sub] at h6
  have hw : π/4*(s-s*r^2) ≤ 12 := by unfold s r; linarith [Real.pi_lt_d6]
  refine ⟨by norm_num,by norm_num,by norm_num,hw,?_,?_⟩
  · rw [sfDiag_formula (by norm_num : (4:ℝ) ≠ 0)]
    exact sub_lt_self _ (div_pos (mul_pos_of_neg_of_neg h3 (neg_pos.mp h6)) (by positivity))
  · exact exception_mass (s := s) (r := r) (by norm_num [s]) (by norm_num [r])
      (by norm_num [s,r]) hw (by norm_num [r]) (by norm_num [r])

end SF
end
