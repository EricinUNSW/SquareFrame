import SquareFrame.Scalar
import SquareFrame.Fourier

/-! Spectrum of the square frame. Only the analytic realization of the
Hilbert bases, extension and restriction maps remains outside Lean. -/
noncomputable section
namespace SF
open Real

/-- The first k energies, in units of π². Multiplicities are allowed. -/
def energies (ev : ℕ → ℝ) (k : ℕ) : Amplitudes k :=
  fun i => ev (i.val + 1) / π^2

/-- Analytic input, stated without counting inequalities. The two Hilbert
basis expansions are specified in Fourier.lean. -/
def HasFourierData (r δ₁ δ₂ : ℝ) (ev : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 1 ≤ k → 0 < ev k) ∧
  (∀ i k : ℕ, 1 ≤ i → i ≤ k → ev i ≤ ev k) ∧
  ∀ k : ℕ, 1 ≤ k →
    let x := freq (ev k)
    FourierOuter (energies ev k) x (r*x) δ₁ δ₂ ∧
    FourierCut (energies ev k) x (r*x) (near x r δ₁) (far x r δ₁) (near x r δ₂) (far x r δ₂)

theorem wall_pos {x r δ : ℝ} (hx : 0 < x) (hr : r < 1)
    (hd : |δ| ≤ (1-r)/6) : 0 < near x r δ ∧ 0 < far x r δ := by
  have h := actualWalls hx hd
  have ha : 0 < side x r := by unfold side; nlinarith
  have hp : 0 < near x r δ := by linarith [h.lower]
  exact ⟨hp,hp.trans_le h.ordered⟩

theorem HasFourierData.toTrial {r δ₁ δ₂ : ℝ} {ev : ℕ → ℝ}
    (data : HasFourierData r δ₁ δ₂ ev) (hr : 0 < r) (hr1 : r < 1)
    (h₁ : |δ₁| ≤ (1-r)/6) (h₂ : |δ₂| ≤ (1-r)/6) :
    HasTrialData r δ₁ δ₂ ev := by
  obtain ⟨pos,mono,maps⟩ := data
  intro k hk
  have he := pos k hk
  have hx : 0 < freq (ev k) := by unfold freq; positivity
  obtain ⟨hu,hv⟩ := wall_pos hx hr1 h₁
  obtain ⟨hw,hz⟩ := wall_pos hx hr1 h₂
  refine ⟨he, FourierTrial.toTrial ⟨hx,mul_pos hr hx,hu,hv,hw,hz,
    energies ev k, ?_, maps k hk⟩⟩
  intro i
  unfold freq energies
  rw [div_pow,Real.sq_sqrt he.le]
  exact div_le_div_of_nonneg_right (mono _ _ (Nat.succ_pos _) i.isLt) (sq_nonneg _)

end SF
end
