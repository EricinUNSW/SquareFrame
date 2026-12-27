import SquareFrame.Angles
import SquareFrame.Thin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

noncomputable section
namespace SF.Angles
open MeasureTheory Real

/-- The inverse slope parametrisation of the circular arc. -/
def location (t x : ℝ) := t*x / √(1+x^2)
def density (t x : ℝ) := t / √((1+x^2)^3)

theorem loc_deriv (t x : ℝ) : HasDerivAt (location t) (density t x) x := by
  have h : 0 < 1+x^2 := by positivity
  have hq : 0 < √(1+x^2) := by positivity
  have hc : √((1+x^2)^3) = (√(1+x^2))^3 := by
    have eq : (1+x^2)^3 = ((√(1+x^2))^3)^2 := by
      rw [← pow_mul, mul_comm (3:ℕ), pow_mul, sq_sqrt h.le]
    rw [eq, sqrt_sq (by positivity)]
  have hs := (hasDerivAt_id' x).const_mul t
  have hd := (((hasDerivAt_id' x).pow 2).const_add 1).sqrt h.ne'
  have hx := hs.div hd hq.ne'
  unfold density
  rw [hc]
  convert hx using 1 <;> try rfl
  norm_num [Pi.pow_apply]
  field_simp
  linarith only [congrArg (fun z => t*z) (sq_sqrt h.le)]

theorem loc_inv {t : ℝ} (ht : 0 < t) (x : ℝ) :
    location t x / arc t (location t x) = x := by
  have h : 0 < 1+x^2 := by positivity
  have hq : 0 < √(1+x^2) := by positivity
  have he : t^2 - (location t x)^2 = (t/√(1+x^2))^2 := by
    unfold location
    rw [div_pow, div_pow, sq_sqrt h.le]
    field_simp
    ring
  unfold arc
  rw [he, sqrt_sq (by positivity)]
  unfold location
  field_simp

theorem loc_substitution {t : ℝ} (ht : 0 < t) :
    (∫ c in (0:ℝ)..t/√2, env (c / arc t c)) =
      t * ∫ x in (0:ℝ)..1, integrand x := by
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0:ℝ)) (b := 1) (f := location t) (f' := density t)
    (g := fun c => env (c/arc t c))
    (fun x _ => (loc_deriv t x).continuousAt.continuousWithinAt)
    (fun x _ => loc_deriv t x) (fun x _ => by unfold density; positivity)
  have h0 : location t 0 = 0 := by norm_num [location]
  have h1 : location t 1 = t / √2 := by norm_num [location]
  rw [h0,h1] at h
  rw [← h,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [Function.comp_apply, loc_inv ht, density, integrand]
  ring

theorem env_integrable (t a b : ℝ) :
    IntegrableOn (fun c => env (c / arc t c)) (Set.Icc a b) volume := by
  have hm : Measurable (fun c => env (c / arc t c)) :=
    env_measurable.comp (measurable_id.div (arcCont t).measurable)
  have hi : IntegrableOn (fun _ => (1:ℝ)) (Set.Icc a b) volume :=
    integrableOn_const measure_Icc_lt_top.ne
  apply hi.integrable.mono' hm.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro c
  rw [Real.norm_eq_abs,abs_of_nonneg (env_nonneg _)]
  exact env_one _

theorem slope {t : ℝ} {k : ℕ} (ht : 0 < t) (hk : (k:ℝ) ≤ t / √2) (_hk18 : 18 ≤ k) :
    IntegrableOn (fun c => env (c / arc t c)) (winSet k) volume ∧
    (∫ c in winSet k, env (c / arc t c)) ≤ (31/200)*t := by
  refine ⟨env_integrable t _ _, ?_⟩
  have hsub : winSet k ⊆ Set.Icc (0:ℝ) (t/√2) :=
    Set.Icc_subset_Icc (by norm_num) (by linarith)
  have hpos : 0 ≤ t/√2 := by positivity
  have h := setIntegral_mono_set (env_integrable t 0 (t/√2))
    (Filter.Eventually.of_forall (fun c => env_nonneg _)) (Filter.Eventually.of_forall hsub)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpos,
      loc_substitution ht] at h
  refine h.trans ?_
  linarith [mul_le_mul_of_nonneg_left angle_integral ht.le]

theorem env_bound (u : ℝ) : EndBound u (env u) := (env_le u _).mp le_rfl

end SF.Angles
end
