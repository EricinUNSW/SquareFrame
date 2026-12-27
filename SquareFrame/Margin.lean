import SquareFrame.Core

/-! Freeze the small square at the reference frequency. The strict
20-to-25 gap then survives a perturbation of the trial threshold. -/
noncomputable section
namespace SF
open Real Filter Topology

/-- A fixed square and a mass lower bound give an exclusion interval.
No area cutoff is needed once this square has been chosen. -/
theorem exclude_by_mask {k : ℕ} {t r δ₁ δ₂ ρ α : ℝ}
    (hpos : 0 < ρ) (hρ : ρ ≤ r) (hmax : α ≤ 1)
    (hmassLower : ∀ a b : ℝ, α*(a^2+b^2) ≤ sfMass ρ δ₁ δ₂ a b)
    (ht : t^2 < 20 + 5*α) : TrialAt k r δ₁ δ₂ t → (k:ℝ) ≤ 11 := by
  rintro ⟨μ,hμ,_,_,E,ne,ip,emb,low,p,q,hemb,hn,hgap,hm⟩
  have hsmall : t^2 * ρ^2 ≤ (r*t)^2 := by
    rw [mul_comm r, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le hρ 2) (sq_nonneg _)
  obtain ⟨mask,hzero,hmass,hG⟩ := hm _ hpos hsmall
  have hdim : Module.finrank ℝ (Amplitudes k) ≤ 11 := by
    apply sfCoord_dim low
    intro v hv
    let a := inner ℝ (emb v) p
    let b := inner ℝ (emb v) q
    let w := a • p + b • q
    have hg : 20*(a^2+b^2)+25*(‖emb v‖^2-(a^2+b^2)) ≤ t^2*‖emb v‖^2 :=
      (hgap v hv).trans (add_le_of_nonpos_left (trialQ_nonpos hμ v))
    have hip : inner ℝ (emb v) (w - mask w) = a^2+b^2 := by
      rw [inner_sub_right,hzero,sub_zero]
      unfold w
      rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
      unfold a b
      ring
    have hnt : ‖w-mask w‖^2 = (a^2+b^2) - sfMass ρ δ₁ δ₂ a b := by
      rw [norm_sub_sq_real,hmass]
      unfold w
      rw [hn,hG]
      ring
    have hp := sfProjection hmax (hmassLower a b) hip hnt
    by_contra bad
    have hh : emb v ≠ 0 := fun eq => bad (hemb (by rw [eq,map_zero]))
    have pos : 0 < ‖emb v‖^2 := pow_pos (norm_pos_iff.mpr hh) 2
    linarith only [hg,hp,mul_lt_mul_of_pos_right ht pos]
  simp only [Amplitudes, Module.finrank_pi, Fintype.card_fin] at hdim
  exact_mod_cast hdim

theorem stable_exception {k : ℕ} {x r δ₁ δ₂ : ℝ} (hr : 0 < r)
    (h₁ : |δ₁| ≤ (1-r)/6) (h₂ : |δ₂| ≤ (1-r)/6)
    (hs : 20 ≤ x^2) (hi : (r*x)^2 < 5) (hw : Weyl x (r*x) ≤ 12) :
    ∀ᶠ t : ℝ in 𝓝 x, TrialAt k r δ₁ δ₂ t → (k:ℝ) ≤ 11 := by
  have hi' : x^2*r^2 < 5 := by rw [mul_comm, ← mul_pow]; exact hi
  have hw' : π/4 * (x^2 - x^2*r^2) ≤ 12 := by
    rw [mul_comm (x^2), ← mul_pow]
    unfold Weyl at hw
    linarith
  obtain ⟨_,_,hl,_,hρ,hα,hmax⟩ := exception_geometry hs hr hi' hw'
  have hc : ContinuousAt (fun t : ℝ => t^2) x := continuousAt_id.pow 2
  filter_upwards [hc.eventually (gt_mem_nhds hα)] with t ht
  change t^2 < 20 + 5*sfAlpha (x^2) at ht
  exact exclude_by_mask (by linarith : 0 < sfRadius (x^2)) hρ.le hmax
    (exception_mass hs hr hi' hw' h₁ h₂) ht

/-- Quantitative check of the transition at W = 12. For r ≥ 12/25
a fixed test square already excludes twelve modes below 20.2015 π².
This estimate uses none of the three large finite tests. -/
theorem twelfth_lower {r δ₁ δ₂ : ℝ} {ev : ℕ → ℝ}
    (hr : 12/25 ≤ r) (hr1 : r < 1)
    (h₁ : |δ₁| ≤ (1-r)/6) (h₂ : |δ₂| ≤ (1-r)/6)
    (data : HasWeakData r δ₁ δ₂ ev) :
    40403/2000 * π^2 ≤ ev 12 := by
  obtain ⟨he,T⟩ := data.fourier.toTrial (by linarith) hr1 h₁ h₂ 12 (by decide)
  have hmass : ∀ a b : ℝ, 403/10000 * (a^2+b^2) ≤ sfMass (12/25) δ₁ δ₂ a b := by
    intro a b
    have h := sfGram_wide (ρ := 12/25) le_rfl (by norm_num)
      (show |δ₁| ≤ 1/10 by linarith) (show |δ₂| ≤ 1/10 by linarith) a b
    norm_num at h
    exact h
  by_contra! h
  have ht : (freq (ev 12))^2 < 20 + 5 * (403/10000) := by
    rw [freq,div_pow,sq_sqrt he.le]
    apply (div_lt_iff₀ (by positivity : (0:ℝ) < π^2)).mpr
    linarith
  have bad := exclude_by_mask (by norm_num) hr (by norm_num) hmass ht T
  norm_num at bad

end SF
end
