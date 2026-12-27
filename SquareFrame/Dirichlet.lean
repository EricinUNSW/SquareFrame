import SquareFrame.Core
import SquareFrame.Variational

/-! Discharge the three finite checks. The analytic realization remains explicit. -/
noncomputable section
namespace SF
open Real

theorem strict_polya_of_fourier {r δ₁ δ₂ : ℝ} {ev : ℕ → ℝ}
    (hr : 0 < r) (hr1 : r < 1)
    (h₁ : |δ₁| ≤ (1-r)/6) (h₂ : |δ₂| ≤ (1-r)/6)
    (data : HasFourierData r δ₁ δ₂ ev) :
    ∀ k : ℕ, 1 ≤ k → 4*π*k/(1-r^2) < ev k :=
  strict_polya_of_trial hr hr1 h₁ h₂ (data.toTrial hr hr1 h₁ h₂)

theorem strict_polya_of_weak_data {r δ₁ δ₂ : ℝ} {ev : ℕ → ℝ}
    (hr : 0 < r) (hr1 : r < 1)
    (h₁ : |δ₁| ≤ (1-r)/6) (h₂ : |δ₂| ≤ (1-r)/6)
    (data : HasWeakData r δ₁ δ₂ ev) :
    ∀ k : ℕ, 1 ≤ k → 4*π*k/(1-r^2) < ev k :=
  strict_polya_from_checks hr hr1 h₁ h₂ data thin_pass low_pass walk_pass

/-- A min-max proof that does not require the infimum to be attained.
S can consist of the maximum Rayleigh quotients of k-dimensional spaces
of smooth compactly supported test functions. -/
theorem strict_polya_minmax {k : ℕ} {r δ₁ δ₂ : ℝ} {S : Set ℝ} (hk : 1 ≤ k)
    (hr : 0 < r) (hr1 : r < 1)
    (h₁ : |δ₁| ≤ (1-r)/6) (h₂ : |δ₂| ≤ (1-r)/6)
    (hne : S.Nonempty)
    (realize : ∀ e ∈ S, 0 < e ∧ ∃ μ : Amplitudes k, (∀ i, μ i ≤ e/π^2) ∧
      WeakData μ r δ₁ δ₂ (freq e)) :
    4*π*k/(1-r^2) < sInf S := by
  apply strict_polya_sInf_of_subset hk hr hr1 h₁ h₂ hne
  intro e he
  obtain ⟨hp,μ,hμ,h⟩ := realize e he
  refine ⟨hp,h.toTrial (by unfold freq; positivity) hr hr1 h₁ h₂ ?_⟩
  intro i
  unfold freq
  rw [div_pow,sq_sqrt hp.le]
  exact hμ i

/-- The exact offset bound in the supplied second draft. -/
theorem original_offset {r δ₁ δ₂ : ℝ} {ev : ℕ → ℝ}
    (hr : 0 < r) (hr1 : r < 1)
    (h₁ : |δ₁| ≤ (1-r)/10) (h₂ : |δ₂| ≤ (1-r)/10)
    (data : HasWeakData r δ₁ δ₂ ev) :
    ∀ k : ℕ, 1 ≤ k → 4*π*k/(1-r^2) < ev k :=
  strict_polya_of_weak_data hr hr1 (by linarith) (by linarith) data

/-- Area form of the result. The set and its measure are concrete.
The spectral sequence still requires the weak data documented in Core. -/
theorem strict_polya_area {r δ₁ δ₂ : ℝ} {ev : ℕ → ℝ}
    (hr : 0 < r) (hr1 : r < 1)
    (h₁ : |δ₁| ≤ (1-r)/6) (h₂ : |δ₂| ≤ (1-r)/6)
    (data : HasWeakData r δ₁ δ₂ ev) :
    ∀ k : ℕ, 1 ≤ k → 4*π*k / MeasureTheory.volume.real (frame r δ₁ δ₂) < ev k := by
  rw [frame_area hr hr1 h₁ h₂]
  exact strict_polya_of_weak_data hr hr1 h₁ h₂ data

end SF
end
