import SquareFrame.Octant

noncomputable section
open Real intervalIntegral Finset MeasureTheory
namespace SF

def arcSlope (t c : ℝ) := c / arc t c
def arcLine (t c : ℝ) := arc t c + (8+Int.fract c) * arcSlope t c
def arcCurve (t c : ℝ) := t^2 / arc t (c+9)^3

structure CurveData (k : ℕ) (t : ℝ) : Prop where
  iM : IntegrableOn (arcCurve t) (winSet k) volume
  curve : (∫ c in winSet k, arcCurve t c ∂volume) ≤ 1
  positive : ∀ c ∈ winSet k, 0 ≤ arcCurve t c
  tangent : ∀ c ∈ winSet k, ∀ i ∈ range 18,
    sample (fun j => arc t (j+1)) c i ≤ arcLine t c-i*arcSlope t c
  upper : ∀ c ∈ winSet k, ∀ i ∈ range 18,
    arcLine t c-i*arcSlope t c-sample (fun j => arc t (j+1)) c i ≤ arcCurve t c * offset c i / 2
  lower : 128 ≤ t → ∀ c ∈ winSet k, ∀ i ∈ range 18,
    arcCurve t c * offset c i / 4 ≤ arcLine t c-i*arcSlope t c-sample (fun j => arc t (j+1)) c i

theorem arcSlopeDeriv {t c : ℝ} (h0 : 0 ≤ c+9) (h1 : c+9 < t) :
    HasDerivAt (fun x => arcSlope t (x+9)) (arcCurve t c) c := by
  have hp : 0 < t^2-(c+9)^2 := by nlinarith
  have hx := (hasDerivAt_id' c).add_const (9:ℝ)
  have hy := ((hx.fun_pow 2).const_sub (t^2)).sqrt hp.ne'
  have hd := hx.fun_div hy (sqrt_pos.mpr hp).ne'
  unfold arcCurve arcSlope arc
  convert! hd using 1
  norm_num
  have hs := sqrt_pos.mpr hp
  field_simp
  nlinarith [sq_sqrt hp.le]

theorem arcAboveDiag {t x : ℝ} (_hx : 0 ≤ x) (hxt : 2*x^2 ≤ t^2) : x ≤ arc t x := by
  exact le_sqrt_of_sq_le (by linarith)

theorem curveInt {k : ℕ} {t : ℝ} (ht : 0<t) (hk : 18 ≤ k) (hkt : 2*(k:ℝ)^2 ≤ t^2) :
    IntegrableOn (arcCurve t) (winSet k) volume ∧ (∫ c in winSet k, arcCurve t c ∂volume) ≤ 1 := by
  have hkp : (18:ℝ) ≤ k := by exact_mod_cast hk
  have hab : (9:ℝ) ≤ k-9 := by linarith
  have hpos : ∀ c ∈ winSet k, 0 < arc t (c+9) := by
    intro c hc
    have hc₁ : 0 < c+9 := by linarith [hc.1]
    have hc₂ : c+9 ≤ k := by linarith [hc.2]
    exact hc₁.trans_le (arcAboveDiag hc₁.le (by nlinarith))
  have hcont : ContinuousOn (arcCurve t) (winSet k) := by
    apply ContinuousOn.div continuousOn_const
      ((show Continuous (fun c : ℝ => arc t (c+9)) from (arcCont t).comp (by fun_prop)).pow 3).continuousOn
    exact fun c hc => (pow_pos (hpos c hc) 3).ne'
  have hi : IntegrableOn (arcCurve t) (winSet k) volume := hcont.integrableOn_Icc
  refine ⟨hi, ?_⟩
  have hd : ∀ c ∈ Set.uIcc 9 ((k:ℝ)-9),
      HasDerivAt (fun x => arcSlope t (x+9)) (arcCurve t c) c := by
    rw [Set.uIcc_of_le hab]
    intro c hc
    apply arcSlopeDeriv (by linarith [hc.1])
    have : (k:ℝ)<t := by nlinarith
    linarith [hc.2]
  have he := integral_eq_sub_of_hasDerivAt hd
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hi)
  unfold winSet
  rw [integral_Icc_eq_integral_Ioc, ← integral_of_le hab, he, sub_add_cancel]
  have hl : 0 ≤ arcSlope t (9+9) := by unfold arcSlope arc; positivity
  have hb := arcAboveDiag (show (0:ℝ)≤k by positivity) hkt
  have hu : arcSlope t k ≤ 1 :=
    (div_le_one (show 0 < arc t k by linarith)).mpr hb
  linarith

private theorem arcMono {t a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    arc t b ≤ arc t a := by
  apply sqrt_le_sqrt
  linarith only [pow_le_pow_left₀ ha hab 2]

theorem arcRatio {t c : ℝ} (ht : 128 ≤ t) (hc : 9 ≤ c) (hct : 2*(c+9)^2 ≤ t^2) :
    arc t (c-9)^3 ≤ 2*arc t (c+9)^3 := by
  have hc0 : 0 ≤ c+9 := by linarith
  have hc1 : c+9 ≤ t := by nlinarith
  have hl := arcSq (show 0 ≤ c-9 by linarith) (show c-9 ≤ t by linarith)
  have hr := arcSq hc0 hc1
  have hd := arcAboveDiag hc0 hct
  have h80 : 80 ≤ arc t (c+9) := by nlinarith
  have hs : arc t (c-9)^2 ≤ (3/2)*arc t (c+9)^2 := by nlinarith
  have h4 : arc t (c-9) ≤ (4/3)*arc t (c+9) := by
    apply le_of_sq_le_sq _ (by unfold arc; positivity)
    nlinarith
  linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ arc t (c-9) by unfold arc; positivity),
    mul_le_mul_of_nonneg_right h4 (sq_nonneg (arc t (c+9)))]

private theorem tangentIdentity {t c x : ℝ} (hc : 0 ≤ c) (hct : c<t)
    (hx : 0 ≤ x) (hxt : x≤t) :
    (arc t c-(x-c)*arcSlope t c-arc t x) *
    (arc t c*(t^2-c*x+arc t c*arc t x)) = t^2*(x-c)^2 := by
  have hp : 0 < arc t c := sqrt_pos.mpr (by nlinarith)
  have he : (arc t c-(x-c)*arcSlope t c-arc t x) * arc t c =
      t^2-c*x-arc t c*arc t x := by
    unfold arcSlope
    field_simp
    linarith only [arcSq hc hct.le]
  rw [← mul_assoc,he,show (t^2-c*x-arc t c*arc t x)*(t^2-c*x+arc t c*arc t x) =
    (t^2-c*x)^2-(arc t c)^2*(arc t x)^2 by ring,arcSq hc hct.le,arcSq hx hxt]
  ring

private theorem tangentDen {t c x a b : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (hax : a ≤ x)
    (hcb : c ≤ b) (hxb : x ≤ b) (hbt : b ≤ t) :
    2*arc t b^3 ≤ arc t c*(t^2-c*x+arc t c*arc t x) ∧
    arc t c*(t^2-c*x+arc t c*arc t x) ≤ 2*arc t a^3 := by
  have hc := ha.trans hac
  have hx := ha.trans hax
  have hb := hc.trans hcb
  have hA := arcMono (t:=t) ha hac
  have hB := arcMono (t:=t) ha hax
  have hC := arcMono (t:=t) hc hcb
  have hD := arcMono (t:=t) hx hxb
  have z : ∀ u, 0 ≤ arc t u := fun _ => sqrt_nonneg _
  have hu : t^2 - c*x + arc t c*arc t x ≤ 2*arc t a^2 := by
    linarith only [arcSq ha ((hac.trans hcb).trans hbt),
      mul_le_mul hac hax ha hc, mul_le_mul hA hB (z _) (z _)]
  have hl : 2*arc t b^2 ≤ t^2 - c*x + arc t c*arc t x := by
    linarith only [arcSq hb hbt, mul_le_mul hcb hxb hx hb, mul_le_mul hC hD (z _) (z _)]
  have hn := (show 0 ≤ 2*arc t b^2 by positivity).trans hl
  constructor
  · linarith only [mul_le_mul hC hl (by positivity) (z _)]
  · linarith only [mul_le_mul hA hu hn (z _)]

theorem tangentNorm {t c x : ℝ} (ht : 0<t) (hc : 9 ≤ c) (hct : 2*(c+9)^2 ≤ t^2)
    (hx : c-9 ≤ x) (hx' : x ≤ c+9) :
    0 ≤ arc t c-(x-c)*arcSlope t c-arc t x ∧
    arc t c-(x-c)*arcSlope t c-arc t x ≤ arcCurve t c*(x-c)^2/2 ∧
    (128 ≤ t → arcCurve t c*(x-c)^2/4 ≤ arc t c-(x-c)*arcSlope t c-arc t x) := by
  have hz : 0 ≤ c+9 := by linarith
  have h9 : c+9 ≤ t := by nlinarith
  have hp := arcAboveDiag hz hct
  have hpos : 0 < arc t (c+9) := by linarith
  have he := tangentIdentity (show 0 ≤ c by linarith) (show c<t by linarith)
    (show 0 ≤ x by linarith) (hx'.trans h9)
  have hden := tangentDen (show 0 ≤ c-9 by linarith) (by linarith) hx
    (show c ≤ c+9 by linarith) hx' h9
  have ht0 := lt_of_lt_of_le (show 0 < 2*arc t (c+9)^3 by positivity) hden.1
  have hne : 0 ≤ arc t c-(x-c)*arcSlope t c-arc t x := by
    exact nonneg_of_mul_nonneg_left (he.symm ▸ (by positivity)) ht0
  refine ⟨hne,?_,?_⟩
  · unfold arcCurve
    rw [div_mul_eq_mul_div,div_div,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hden.1 hne, he]
  · intro h
    have hlim := hden.2.trans (mul_le_mul_of_nonneg_left (arcRatio h hc hct)
      (show (0:ℝ)≤2 by norm_num))
    unfold arcCurve
    rw [div_mul_eq_mul_div,div_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hlim hne,he]

theorem sampledCurve {k i : ℕ} {t c : ℝ} (ht : 0<t) (hkt : 2*(k:ℝ)^2 ≤ t^2)
    (hc : c ∈ winSet k) (hi : i ∈ range 18) :
    let R := arcLine t c-i*arcSlope t c-sample (fun j => arc t (j+1)) c i
    0 ≤ R ∧ R ≤ arcCurve t c * offset c i / 2 ∧
    (128 ≤ t → arcCurve t c * offset c i / 4 ≤ R) := by
  let x : ℝ := (↑(⌊c⌋₊-9+i : ℕ) : ℝ)+1
  have hp : 0 ≤ c := by linarith [hc.1]
  have hl : 9 ≤ ⌊c⌋₊ := Nat.le_floor (by norm_num; exact hc.1)
  have he : x-c = i-(8+Int.fract c) := by
    unfold x
    rw [Nat.cast_add, Nat.cast_sub hl]
    have hh := Int.fract_add_floor c
    rw [← Int.natCast_floor_eq_floor hp] at hh
    push_cast at hh ⊢
    linarith
  have ix : (i:ℝ) ≤ 17 := by exact_mod_cast (show i ≤ 17 by
    have hi' := mem_range.mp hi
    omega)
  have hx : c-9 ≤ x := by
    linarith [Int.fract_lt_one c,show 0 ≤ (i:ℝ) by positivity]
  have hx' : x ≤ c+9 := by linarith [Int.fract_nonneg c]
  have hct : 2*(c+9)^2 ≤ t^2 := by
    have hc' : 0 ≤ c+9 := by positivity
    have hc'' : c+9 ≤ k := by linarith [hc.2]
    linarith only [hkt,pow_le_pow_left₀ hc' hc'' 2]
  have h := tangentNorm ht hc.1 hct hx hx'
  have hv : arcLine t c-i*arcSlope t c = arc t c-(x-c)*arcSlope t c := by
    unfold arcLine
    rw [he]
    ring
  dsimp only
  rw [hv, offset, ← he]
  exact h

theorem curvature_data {k : ℕ} {t : ℝ} (ht : 0<t) (hk : 18 ≤ k)
    (hkt : 2*(k:ℝ)^2 ≤ t^2) : CurveData k t := by
  obtain ⟨hi,hc⟩ := curveInt ht hk hkt
  refine ⟨hi,hc,?_,?_,?_,?_⟩
  · intro c _
    unfold arcCurve arc
    positivity
  · intro c h i hi
    exact sub_nonneg.mp (sampledCurve ht hkt h hi).1
  · intro c h i hi
    exact (sampledCurve ht hkt h hi).2.1
  · intro h128 c h i hi
    exact (sampledCurve ht hkt h hi).2.2 h128

end SF
