import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

/-!
# The two-dimensional exceptional eigenspace of the outer square

All estimates below are kernel proofs. The final application to a Dirichlet
space requires the separately stated Fourier/zero-extension input.
-/
namespace SF
open Real

noncomputable section

/-- Normalized one-dimensional mode, with arguments in the centered square. -/
def sfDiag (m ρ u : ℝ) : ℝ :=
  ∫ t in u - ρ/2..u + ρ/2, 2 * sin (m * π * t)^2

/-- The sine modes used here are unshifted. The actual pair has one sign
change in each direction. Thus the product of the two cross terms is unchanged. -/
def sfCross (ρ u : ℝ) : ℝ :=
  ∫ t in u - ρ/2..u + ρ/2, 2 * sin (2*π*t) * sin (4*π*t)

private theorem cos_interval (ρ u : ℝ) {k : ℝ} (hk : k ≠ 0) :
    (∫ t in u - ρ/2..u + ρ/2, cos (2 * k * t)) =
      cos (2 * k * u) * sin (k * ρ) / k := by
  rw [intervalIntegral.integral_comp_mul_left Real.cos (mul_ne_zero two_ne_zero hk),
    integral_cos, smul_eq_mul, Real.sin_sub_sin]
  rw [show (2 * k * (u + ρ / 2) - 2 * k * (u - ρ / 2)) / 2 = k*ρ by ring,
      show (2 * k * (u + ρ / 2) + 2 * k * (u - ρ / 2)) / 2 = 2*k*u by ring]
  field_simp

theorem sfDiag_formula {m : ℝ} (hm : m ≠ 0) (ρ u : ℝ) :
    sfDiag m ρ u = ρ - cos (2*(m*π)*u)*sin (m*π*ρ)/(m*π) := by
  have hi : (fun t : ℝ => 2*sin (m*π*t)^2) = fun t => 1 - cos (2*(m*π)*t) := by
    funext t
    rw [Real.sin_sq_eq_half_sub, ← mul_assoc]
    ring
  have hc : Continuous (fun t : ℝ => cos (2*(m*π)*t)) := by fun_prop
  unfold sfDiag
  rw [hi, intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const, smul_eq_mul, cos_interval ρ u (mul_ne_zero hm pi_ne_zero)]
  ring

theorem sfCross_formula (ρ u : ℝ) :
    sfCross ρ u = cos (2*π*u)*sin (π*ρ)/π -
      cos (2*(3*π)*u)*sin (3*π*ρ)/(3*π) := by
  have hi : (fun t : ℝ => 2*sin (2*π*t)*sin (4*π*t)) =
      fun t => cos (2*π*t) - cos (2*(3*π)*t) := by
    funext t
    conv_rhs =>
      lhs
      rw [show 2*π*t = 4*π*t - 2*π*t by ring, Real.cos_sub]
    rw [show 2*(3*π)*t = 4*π*t + 2*π*t by ring, Real.cos_add]
    ring
  have h₁ : Continuous (fun t : ℝ => cos (2*π*t)) := by fun_prop
  have h₂ : Continuous (fun t : ℝ => cos (2*(3*π)*t)) := by fun_prop
  unfold sfCross
  rw [hi, intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)]
  rw [cos_interval ρ u pi_ne_zero, cos_interval ρ u (by positivity : 3*π ≠ 0)]

theorem sfCross_bound (ρ u : ℝ) : |sfCross ρ u| ≤ 4/(3*π) := by
  have h (k : ℝ) (hk : 0 < k) :
      |cos (2*k*u)*sin (k*ρ)/k| ≤ 1/k := by
    rw [abs_div, abs_mul, abs_of_pos hk]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
        (abs_nonneg _) zero_le_one).trans (by norm_num)) hk.le
  rw [sfCross_formula]
  exact (abs_sub _ _).trans ((add_le_add (h π pi_pos) (h (3*π) (by positivity))).trans
    (le_of_eq (by field_simp; ring)))

theorem sfDiag_two {ρ : ℝ} (hρ : 0 ≤ ρ) (hh : ρ ≤ 1/2) (u : ℝ) :
    2*ρ-1/2 ≤ sfDiag 2 ρ u := by
  have h0 : 0 ≤ 2*π*ρ := by positivity
  have h1 : 2*π*ρ ≤ π := by nlinarith [pi_pos]
  have h2 := Real.sin_le (sub_nonneg.mpr h1)
  rw [Real.sin_pi_sub] at h2
  have h3 := mul_le_of_le_one_left
    (Real.sin_nonneg_of_nonneg_of_le_pi h0 h1) (Real.cos_le_one (2*(2*π)*u))
  have h4 : cos (2*(2*π)*u)*sin (2*π*ρ)/(2*π) ≤ 1/2 - ρ := by
    apply (div_le_iff₀ (by positivity : 0 < 2*π)).2
    linarith
  rw [sfDiag_formula (by norm_num : (2:ℝ) ≠ 0)]
  linarith

theorem sfDiag_four {ρ u : ℝ} (hl : 1/4 ≤ ρ) (hh : ρ ≤ 1/2) (hu : |u| ≤ 1/16) :
    ρ ≤ sfDiag 4 ρ u := by
  have h1 : π ≤ 4*π*ρ := by nlinarith [pi_pos]
  have h2 : 4*π*ρ ≤ 2*π := by nlinarith [pi_pos]
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h2)
    (show 2*π - 4*π*ρ ≤ π by linarith)
  rw [Real.sin_two_pi_sub] at hs
  obtain ⟨ha,hb⟩ := abs_le.mp hu
  have hc : 0 ≤ cos (2*(4*π)*u) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
  rw [sfDiag_formula (by norm_num : (4:ℝ) ≠ 0)]
  have ht := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hc (by linarith : sin (4*π*ρ) ≤ 0))
    (by positivity : 0 ≤ 4*π)
  linarith

/-- Iterated mass on the sub-square of side ρ, translated by (u,v).
The sign of the two normalized centered modes is reversed simultaneously. -/
def sfMass (ρ u v a b : ℝ) : ℝ :=
  ∫ x in u-ρ/2..u+ρ/2, ∫ y in v-ρ/2..v+ρ/2,
    (2*a*sin (2*π*x)*sin (4*π*y) + 2*b*sin (4*π*x)*sin (2*π*y))^2

private theorem sfGram_row (ρ u A B C : ℝ) :
    (∫ x in u-ρ/2..u+ρ/2, A * (2*sin (2*π*x)^2) +
      B * (2*sin (2*π*x)*sin (4*π*x)) + C * (2*sin (4*π*x)^2)) =
      A * sfDiag 2 ρ u + B * sfCross ρ u + C * sfDiag 4 ρ u := by
  have hf : Continuous (fun x : ℝ => A * (2*sin (2*π*x)^2)) := by fun_prop
  have hg : Continuous (fun x : ℝ => B * (2*sin (2*π*x)*sin (4*π*x))) := by fun_prop
  have hh : Continuous (fun x : ℝ => C * (2*sin (4*π*x)^2)) := by fun_prop
  have hfg : Continuous (fun x : ℝ => A * (2*sin (2*π*x)^2) +
      B * (2*sin (2*π*x)*sin (4*π*x))) := hf.add hg
  rw [intervalIntegral.integral_add (hfg.intervalIntegrable _ _)
       (hh.intervalIntegrable _ _), intervalIntegral.integral_add
       (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul, sfDiag, sfCross]

theorem sfMass_formula (ρ u v a b : ℝ) :
    sfMass ρ u v a b = sfDiag 2 ρ u * sfDiag 4 ρ v * a^2 +
      2 * (sfCross ρ u * sfCross ρ v) * a * b +
      sfDiag 4 ρ u * sfDiag 2 ρ v * b^2 := by
  have he (x : ℝ) :
      (∫ y in v-ρ/2..v+ρ/2,
        (2*a*sin (2*π*x)*sin (4*π*y) + 2*b*sin (4*π*x)*sin (2*π*y))^2) =
        (a^2 * sfDiag 4 ρ v) * (2*sin (2*π*x)^2) +
        (2*a*b*sfCross ρ v) * (2*sin (2*π*x)*sin (4*π*x)) +
        (b^2 * sfDiag 2 ρ v) * (2*sin (4*π*x)^2) := by
    have e := sfGram_row ρ v (2*b^2*sin (4*π*x)^2)
      (4*a*b*sin (2*π*x)*sin (4*π*x)) (2*a^2*sin (2*π*x)^2)
    refine Eq.trans ?_ (e.trans (by ring))
    apply intervalIntegral.integral_congr
    intro y _
    ring
  unfold sfMass
  simp_rw [he]
  rw [sfGram_row]
  ring

/-- This lower bound also works when the two diagonals differ. -/
theorem sfGram_lower {ρ u v : ℝ}
    (hl : 1/4 ≤ ρ) (hh : ρ ≤ 1/2) (hu : |u| ≤ 1/16) (hv : |v| ≤ 1/16)
    (a b : ℝ) :
    (ρ * (2*ρ - 1/2) - 361/2000) * (a^2+b^2) ≤ sfMass ρ u v a b := by
  have h₀ : 0 ≤ ρ := by linarith
  have h₁ : 0 ≤ 2*ρ - 1/2 := by linarith
  have ha := mul_le_mul (sfDiag_two h₀ hh u) (sfDiag_four hl hh hv)
    h₀ (h₁.trans (sfDiag_two h₀ hh u))
  have hb := mul_le_mul (sfDiag_four hl hh hu) (sfDiag_two h₀ hh v)
    h₁ (h₀.trans (sfDiag_four hl hh hu))
  have hπ : 4 / (3 * π) * (4 / (3 * π)) ≤ (361/2000 : ℝ) := by
    rw [div_mul_div_comm]
    apply (div_le_iff₀ (by positivity : 0 < 3 * π * (3 * π))).2
    nlinarith only [Real.pi_gt_d6, sq_nonneg (π-3.141592)]
  have hcross : |sfCross ρ u * sfCross ρ v| ≤ 361/2000 := by
    rw [abs_mul]
    exact (mul_le_mul (sfCross_bound ρ u) (sfCross_bound ρ v)
      (abs_nonneg _) (by positivity)).trans hπ
  have hleft := mul_nonneg (sub_nonneg.mpr (abs_le.mp hcross).2) (sq_nonneg (a-b))
  have hright := mul_nonneg (sub_nonneg.mpr (abs_le.mp hcross).1) (sq_nonneg (a+b))
  rw [sfMass_formula]
  linarith only [hleft, hright, mul_le_mul_of_nonneg_right ha (sq_nonneg a),
    mul_le_mul_of_nonneg_right hb (sq_nonneg b)]

/-- Beyond the central strip, proximity to a cosine zero gives a
stronger off-diagonal estimate. -/
theorem sfCross_outer {u : ℝ} (hu : 1/16 ≤ |u|) (hu' : |u| ≤ 1/10) (ρ : ℝ) :
    |sfCross ρ u| ≤ 7/(6*π) := by
  have hc : |cos (2*(3*π)*u)| ≤ 1/2 := by
    rw [← Real.cos_abs, abs_mul, abs_of_pos (by positivity : 0 < 2*(3*π)),
      ← Real.sin_pi_div_two_sub]
    apply Real.abs_sin_le_abs.trans
    apply abs_le.mpr
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hu' pi_pos.le, Real.pi_lt_four]
    · linarith only [mul_le_mul_of_nonneg_left hu pi_pos.le, Real.pi_lt_four]
  have h₁ : |cos (2*π*u)*sin (π*ρ)/π| ≤ 1/π := by
    rw [abs_div, abs_mul, abs_of_pos pi_pos]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
        (abs_nonneg _) zero_le_one).trans (by norm_num)) pi_pos.le
  have h₂ : |cos (2*(3*π)*u)*sin (3*π*ρ)/(3*π)| ≤ (1/2)/(3*π) := by
    rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < 3*π)]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul hc (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)).trans
        (by norm_num)) (by positivity)
  rw [sfCross_formula]
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans (le_of_eq (by field_simp; ring)))

/-- Uniform diagonal estimate, with no assumption on the center. -/
theorem sfDiag_four_any {ρ : ℝ} (hh : ρ ≤ 1/2) (u : ℝ) :
    2*ρ-1/2 ≤ sfDiag 4 ρ u := by
  have h : 0 ≤ 2*π-4*π*ρ := by nlinarith [pi_pos]
  have hs := Real.abs_sin_le_abs (x := 2*π-4*π*ρ)
  rw [Real.sin_two_pi_sub, abs_neg, abs_of_nonneg h] at hs
  have hp : cos (2*(4*π)*u)*sin (4*π*ρ) ≤ 2*π-4*π*ρ := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans hs
  have hq : cos (2*(4*π)*u)*sin (4*π*ρ)/(4*π) ≤ 1/2 - ρ := by
    apply (div_le_iff₀ (by positivity : 0 < 4*π)).mpr
    linarith
  rw [sfDiag_formula (by norm_num : (4:ℝ) ≠ 0)]
  linarith

/-- The same lower bound survives offsets up to 1/10 on each axis. -/
theorem sfGram_wide {ρ u v : ℝ}
    (hl : 12/25 ≤ ρ) (hh : ρ ≤ 1/2) (hu : |u| ≤ 1/10) (hv : |v| ≤ 1/10)
    (a b : ℝ) :
    (ρ * (2*ρ - 1/2) - 361/2000) * (a^2+b^2) ≤ sfMass ρ u v a b := by
  by_cases h : |u| ≤ 1/16 ∧ |v| ≤ 1/16
  · exact sfGram_lower (by linarith) hh h.1 h.2 a b
  have aux (p q : ℝ) (h₁ : 1/16 ≤ |p|) (h₂ : |p| ≤ 1/10) :
      |sfCross ρ p * sfCross ρ q| ≤ 4/25 := by
    rw [abs_mul]
    apply (mul_le_mul (sfCross_outer h₁ h₂ ρ) (sfCross_bound ρ q)
      (abs_nonneg _) (by positivity)).trans
    rw [div_mul_div_comm]
    apply (div_le_iff₀ (by positivity : 0 < 6 * π * (3 * π))).2
    nlinarith only [Real.pi_gt_d6, sq_nonneg (π-3.141592)]
  have hcross : |sfCross ρ u * sfCross ρ v| ≤ 4/25 := by
    rcases le_or_gt (1/16) |u| with he | he
    · exact aux u v he hu
    · rw [mul_comm]
      exact aux v u (le_of_not_ge (fun hv' => h ⟨he.le,hv'⟩)) hv
  have h₀ : 0 ≤ ρ := by linarith
  have h₁ : 0 ≤ 2*ρ - 1/2 := by linarith
  have ha := mul_le_mul (sfDiag_two h₀ hh u) (sfDiag_four_any hh v)
    h₁ (h₁.trans (sfDiag_two h₀ hh u))
  have hb := mul_le_mul (sfDiag_four_any hh u) (sfDiag_two h₀ hh v)
    h₁ (h₁.trans (sfDiag_four_any hh u))
  have hleft := mul_nonneg (sub_nonneg.mpr (abs_le.mp hcross).2) (sq_nonneg (a-b))
  have hright := mul_nonneg (sub_nonneg.mpr (abs_le.mp hcross).1) (sq_nonneg (a+b))
  have loss : ρ * (2*ρ-1/2) - (2*ρ-1/2)^2 ≤ 1/100 := by
    nlinarith only [hl,sq_nonneg (ρ-12/25)]
  have hbound : ρ * (2*ρ-1/2) - 361/2000 ≤ (2*ρ-1/2)^2 - 4/25 := by linarith
  apply (mul_le_mul_of_nonneg_right hbound (add_nonneg (sq_nonneg a) (sq_nonneg b))).trans
  rw [sfMass_formula]
  linarith only [hleft, hright, mul_le_mul_of_nonneg_right ha (sq_nonneg a),
    mul_le_mul_of_nonneg_right hb (sq_nonneg b)]

/-- Instead of two separate radii, use a single affine radius. -/
def sfRadius (s : ℝ) : ℝ := (s-8)/25

def sfAlpha (s : ℝ) : ℝ := sfRadius s * (2 * sfRadius s - 1/2) - 361/2000

theorem exception_geometry {s r : ℝ} (hs : 20 ≤ s) (hr : 0 < r) (hinner : s*r^2 < 5)
    (hfill : π/4 * (s-s*r^2) ≤ 12) :
    11 < π/4 * (s-s*r^2) ∧ s < 507/25 ∧
    12/25 ≤ sfRadius s ∧ sfRadius s ≤ 1/2 ∧ sfRadius s < r ∧
    s < 20 + 5*sfAlpha s ∧ sfAlpha s ≤ 1 := by
  have hw : 11 < π/4 * (s-s*r^2) := by
    have hw' := mul_lt_mul_of_pos_left (show (15:ℝ) < s-s*r^2 by linarith) Real.pi_pos
    linarith only [Real.pi_gt_d6, hw']
  have hgap : s - s*r^2 < 382/25 := by
    by_contra! h
    linarith only [hfill, Real.pi_gt_d6, mul_le_mul_of_nonneg_left h Real.pi_pos.le]
  have hs' : s < 507/25 := by linarith
  have hl : 12/25 ≤ sfRadius s := by unfold sfRadius; linarith
  have hh : sfRadius s ≤ 1/2 := by unfold sfRadius; linarith
  have ht : sfRadius s ^ 2 ≤ (12/25)^2 + (s-20)/25 := by
    unfold sfRadius at *
    nlinarith [mul_nonneg (sub_nonneg.mpr hl)
      (show 0 ≤ 1 - ((s-8)/25 + 12/25) by linarith)]
  have hrho : sfRadius s < r := by
    have hrho2 : s*r^2 > s*sfRadius s ^ 2 := by
      have hq : sfRadius s ^ 2 ≤ 1/4 := by nlinarith
      linarith only [hgap, hs', ht, mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hs)]
    by_contra! hf
    exact hrho2.not_ge (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr.le hf 2) (by linarith))
  refine ⟨hw,hs',hl,hh,hrho,?_,?_⟩
  · unfold sfAlpha sfRadius
    nlinarith only [hs',sq_nonneg (s-20)]
  · unfold sfAlpha
    nlinarith

theorem exception_mass {s r u v : ℝ} (hs : 20 ≤ s) (hr : 0 < r)
    (hinner : s*r^2 < 5) (hfill : π/4 * (s-s*r^2) ≤ 12)
    (hu : |u| ≤ (1-r)/6) (hv : |v| ≤ (1-r)/6) (a b : ℝ) :
    sfAlpha s * (a^2+b^2) ≤ sfMass (sfRadius s) u v a b := by
  obtain ⟨_,_,hl,hh,hrho,_,_⟩ := exception_geometry hs hr hinner hfill
  exact sfGram_wide hl hh (by linarith) (by linarith) a b

/-- The 20-layer projection estimate. E is an ambient real Hilbert space;
wOut models the projection restricted to the complement of the small square. -/
theorem sfProjection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α L B : ℝ} {x wOut : E}
    (hα : α ≤ 1) (hB : α*L ≤ B)
    (hip : inner ℝ x wOut = L) (hnt : ‖wOut‖^2 = L-B) :
    L ≤ (1-α)*‖x‖^2 := by
  rcases le_or_gt L 0 with h | h
  · exact h.trans (mul_nonneg (sub_nonneg.mpr hα) (sq_nonneg _))
  have hc := real_inner_le_norm x wOut
  rw [hip] at hc
  have hc' := pow_le_pow_left₀ h.le hc 2
  rw [mul_pow, hnt] at hc'
  apply le_of_mul_le_mul_left _ h
  linarith only [hc', mul_le_mul_of_nonneg_left hB (sq_nonneg ‖x‖)]

theorem sfCoord_dim {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (f : V →ₗ[ℝ] (Fin n → ℝ)) (hf : ∀ v, f v = 0 → v = 0) :
    Module.finrank ℝ V ≤ n := by
  have hi : Function.Injective f := by
    intro x y h
    exact sub_eq_zero.mp (hf (x-y) (by rw [map_sub,h,sub_self]))
  simpa only [Module.finrank_pi, Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective hi

/-- A precise Fourier interface for the exceptional regime.
The two premises are a spectral-gap estimate and the zero-extension identities.
No energy or projection *conclusion* on the exception is assumed. -/
theorem exception_dim {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s r u v : ℝ} (hs : 20 ≤ s) (hr : 0 < r) (hinner : s*r^2 < 5)
    (hfill : π/4 * (s-s*r^2) ≤ 12)
    (hu : |u| ≤ (1-r)/6) (hv : |v| ≤ (1-r)/6)
    (emb : V →ₗ[ℝ] E) (hinj : Function.Injective emb)
    (low : V →ₗ[ℝ] (Fin 11 → ℝ))
    (hf : ∀ t : V, low t = 0 → ∃ (a b : ℝ) (z : E),
      20*(a^2+b^2) + 25*(‖emb t‖^2-(a^2+b^2)) ≤ s*‖emb t‖^2 ∧
      inner ℝ (emb t) z = a^2+b^2 ∧
      ‖z‖^2 = (a^2+b^2) - sfMass (sfRadius s) u v a b) :
    Module.finrank ℝ V ≤ 11 := by
  apply sfCoord_dim low
  intro t ht
  obtain ⟨a,b,z,hgap,hip,hnt⟩ := hf t ht
  obtain ⟨_,_,_,_,_,hα,hmax⟩ := exception_geometry hs hr hinner hfill
  have hp := sfProjection hmax (exception_mass hs hr hinner hfill hu hv a b) hip hnt
  by_contra h
  have hh : emb t ≠ 0 := fun h0 => h (hinj (by rw [h0, map_zero]))
  have hpos : 0 < ‖emb t‖^2 := pow_pos (norm_pos_iff.mpr hh) 2
  linarith only [hgap, hp, mul_lt_mul_of_pos_right hα hpos]

/-- Frequencies are ordered positive integer pairs. -/
theorem sfModes_bounded {m n : ℕ} (h : m^2+n^2 < 25) : m ≤ 4 ∧ n ≤ 4 := by
  constructor
  · by_contra! hm
    have he := Nat.pow_le_pow_left (show 5 ≤ m by omega) 2
    omega
  · by_contra! hn
    have he := Nat.pow_le_pow_left (show 5 ≤ n by omega) 2
    omega

/-- All modes below 25, and hence those below 20, lie in this finite box. -/
theorem sfLowCount :
    (((Finset.Icc 1 4 ×ˢ Finset.Icc 1 4 : Finset (ℕ × ℕ))).filter
        (fun p => p.1^2 + p.2^2 < 20)).card = 11 := by decide +kernel

theorem sfModeGap {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (h : 20 ≤ m^2+n^2) :
    (m = 2 ∧ n = 4) ∨ (m = 4 ∧ n = 2) ∨ 25 ≤ m^2+n^2 := by
  rcases le_or_gt 25 (m^2+n^2) with ha|ha
  · exact .inr (.inr ha)
  obtain ⟨hb,hc⟩ := sfModes_bounded ha
  interval_cases m <;> interval_cases n <;> norm_num at *

/-- Fill the hole. qV, qH, qQ are threshold-subtracted quadratic forms.
The data include the zero extensions and their exact energy identity. -/
theorem fill_dim {V H Q : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    [AddCommGroup H] [Module ℝ H] [Module.Finite ℝ H]
    [AddCommGroup Q] [Module ℝ Q] {n : ℕ}
    (emb : V × H →ₗ[ℝ] Q) (hinj : Function.Injective emb)
    (coeff : Q →ₗ[ℝ] (Fin n → ℝ))
    (qV : V → ℝ) (qH : H → ℝ) (qQ : Q → ℝ)
    (hV : ∀ t, qV t ≤ 0) (hH : ∀ t, qH t ≤ 0)
    (he : ∀ p : V × H, qQ (emb p) = qV p.1 + qH p.2)
    (hgap : ∀ u ≠ 0, coeff u = 0 → 0 < qQ u) :
    Module.finrank ℝ V + Module.finrank ℝ H ≤ n := by
  rw [← Module.finrank_prod]
  apply sfCoord_dim (coeff.comp emb)
  intro p hp
  by_contra h
  have hx : emb p ≠ 0 := fun h0 => h (hinj (by rw [h0, map_zero]))
  have e := hgap _ hx hp
  rw [he] at e
  exact (add_nonpos (hV p.1) (hH p.2)).not_gt e

/-- Cut into disjoint pieces. T is the restriction family, and c reads
all low mixed Fourier modes in each piece. -/
theorem cut_dim {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} [Fintype ι]
    {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (n : ι → ℕ) (T : ∀ i, V →ₗ[ℝ] E i) (c : ∀ i, E i →ₗ[ℝ] (Fin (n i) → ℝ))
    (q : ∀ i, E i → ℝ) (h0 : ∀ i, q i 0 = 0)
    (hV : ∀ t, ∑ i, q i (T i t) ≤ 0)
    (hinj : ∀ t ≠ 0, ∃ i, T i t ≠ 0)
    (hgap : ∀ i u, u ≠ 0 → c i u = 0 → 0 < q i u) :
    Module.finrank ℝ V ≤ ∑ i, n i := by
  let f := LinearMap.pi (fun i => (c i).comp (T i))
  have hk (t) (ht : f t = 0) : t = 0 := by
    have hc (i) : c i (T i t) = 0 := congrFun ht i
    by_contra h
    obtain ⟨j,hj⟩ := hinj t h
    apply (hV t).not_gt
    refine Finset.sum_pos' (fun i _ => ?_)
      ⟨j,Finset.mem_univ _,hgap j _ hj (hc j)⟩
    by_cases hi : T i t = 0
    · rw [hi,h0]
    · exact (hgap i _ hi (hc i)).le
  have hi : Function.Injective f := by
    intro x y h
    exact sub_eq_zero.mp (hk (x-y) (by rw [map_sub,h,sub_self]))
  simpa only [Module.finrank_pi_fintype, Module.finrank_pi, Fintype.card_fin,
    Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one, Nat.cast_id] using LinearMap.finrank_le_finrank_of_injective hi

end

end SF
