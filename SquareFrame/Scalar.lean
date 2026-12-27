import SquareFrame.Domain
import SquareFrame.Walls
import SquareFrame.Trial

noncomputable section
open Real
namespace SF

/-- The estimate only used on the unbounded thick branch. -/
def DiskRange (x y : ℝ) : Prop :=
  1000 ≤ x → 13*y ≤ 8*x →
    (169/200)*x-37 ≤ defect x ∧ defect y ≤ (231/200)*y+95

theorem count_bound {x y a u v w z N : ℝ} (hy : 0 < y) (h : y < x) (ha : 2*a = x-y)
    (U : Walls a u v) (V : Walls a w z)
    (A : N ≤ D x - D y)
    (B : N ≤ corners4 u v w z + strips4 u v w z y)
    (G : Exceptional x y N)
    (low : lowTest = true) (mid : MidOK) (thin : thinTest = true)
    (H : DiskRange x y) : N < Weyl x y := by
  have ap : 0 < a := by linarith
  have area : Weyl x y = π*a*(a+y) := by
    unfold Weyl; rw [show x = 2*a+y by linarith]; ring
  have B1 := fun ha8 ↦ bOneBound ha8 hy.le U.lower
      (U.lower.trans U.ordered) V.lower (V.lower.trans V.ordered)
      U.balance V.balance area B
  by_cases hb : 4*a ≤ y
  · rcases lt_or_ge a 8 with ht|ht
    · exact small_thin thin ap ht hb ha U V B
    · exact bOne ht hb (B1 ht)
  have r : 3*y ≤ 2*x := by linarith
  by_cases h0 : x < 21
  · exact low_bound low hy.le h r h0 A (narrow ap hy.le ha U V B) G
  by_cases h1 : x < 1000
  · exact middle_bound mid hy.le h r (le_of_not_gt h0) h1 A
  by_cases h2 : 13*y ≤ 8*x
  · obtain ⟨hl,hu⟩ := H (le_of_not_gt h1) h2
    have hg : (29/13 : ℝ) ≤ defect x - defect y := by linarith only [hl,hu,h1,h2]
    unfold defect at hg
    unfold Weyl
    linarith only [hg,A]
  · exact bTwo (by linarith) (by linarith) (B1 (by linarith))

def side (x r : ℝ) := (x-r*x)/2
def near (x r δ : ℝ) := side x r - x*|δ|
def far  (x r δ : ℝ) := side x r + x*|δ|

theorem actualWalls {x r δ : ℝ} (hx : 0 < x) (hd : |δ| ≤ (1-r)/6) :
    Walls (side x r) (near x r δ) (far x r δ) := by
  unfold near far side
  constructor
  · ring
  · linarith only [mul_nonneg hx.le (abs_nonneg δ)]
  · linarith only [mul_le_mul_of_nonneg_left hd hx.le]

def TrialAt (k : ℕ) (r δ₁ δ₂ x : ℝ) : Prop :=
  Trial k x (r*x) δ₁ δ₂ (near x r δ₁) (far x r δ₁) (near x r δ₂) (far x r δ₂)

theorem trial_count {k : ℕ} {x r δ₁ δ₂ : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hx : 0 < x)
    (h₁ : |δ₁| ≤ (1-r)/6) (h₂ : |δ₂| ≤ (1-r)/6)
    (T : TrialAt k r δ₁ δ₂ x)
    (low : lowTest = true) (mid : MidOK) (thin : thinTest = true)
    (H : DiskRange x (r*x)) :
    (k:ℝ) < Weyl x (r*x) := by
  obtain ⟨A,B,G⟩ := trial_bounds hr rfl h₁ h₂ T
  exact count_bound (mul_pos hr hx) (by nlinarith) (by unfold side; ring)
    (actualWalls hx h₁) (actualWalls hx h₂) A B G low mid thin H

def freq (e : ℝ) := √e / π

theorem eigen_step {k : ℕ} {e r : ℝ} (hr : 0 < r) (hr1 : r < 1) (he : 0 < e)
    (h : (k:ℝ) < Weyl (freq e) (r*freq e)) :
    4*π*k/(1-r^2) < e := by
  have hπ := Real.pi_pos
  have eq : Weyl (freq e) (r*freq e) = e*(1-r^2)/(4*π) := by
    unfold Weyl freq
    rw [mul_pow, div_pow, Real.sq_sqrt he.le]
    field_simp
  rw [eq] at h
  apply (div_lt_iff₀ (show 0 < 1-r^2 by nlinarith)).mpr
  linarith only [(lt_div_iff₀ (by positivity : (0:ℝ)<4*π)).mp h]

/-- The analytic bridge is an explicit obligation at each spectral threshold.
A family λ is indexed from 1. No simplicity of the eigenvalues is required. -/
def HasTrialData (r δ₁ δ₂ : ℝ) (ev : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → 0 < ev k ∧ TrialAt k r δ₁ δ₂ (freq (ev k))

theorem polya_reduction {r δ₁ δ₂ : ℝ} {ev : ℕ → ℝ}
    (hr : 0 < r) (hr1 : r < 1)
    (h₁ : |δ₁| ≤ (1-r)/6) (h₂ : |δ₂| ≤ (1-r)/6)
    (spectral : HasTrialData r δ₁ δ₂ ev)
    (low : lowTest = true) (mid : MidOK) (thin : thinTest = true)
    (H : ∀ x : ℝ, 0 < x → DiskRange x (r*x)) :
    ∀ k : ℕ, 1 ≤ k → 4*π*k/(1-r^2) < ev k := by
  intro k hk
  obtain ⟨he,T⟩ := spectral k hk
  have hx : 0 < freq (ev k) := by unfold freq; positivity
  exact eigen_step hr hr1 he (trial_count hr hr1 hx h₁ h₂ T low mid thin (H _ hx))
end SF
end
