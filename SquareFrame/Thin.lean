import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
open Real intervalIntegral
namespace SF

/-! Scalar statements for the thin/overlap regions. All lengths in this file are
    scaled, and the threshold is π². No assumption on an eigenvalue is hidden. -/

/-- The normalized B1 estimate, after multiplication by 4a. -/
theorem bOne {a y N W : ℝ} (ha : 8 ≤ a) (hy : 4*a ≤ y)
    (bound : N-W ≤ 6*a-2*y+1+(a+y)/Real.sqrt a) : N < W := by
  have hs : 11/4 ≤ √a := le_sqrt_of_sq_le (by linarith)
  have hr := div_le_div_of_nonneg_left (show 0 ≤ a+y by linarith)
    (show (0:ℝ) < 11/4 by norm_num) hs
  linarith

theorem bTwo {a y N W : ℝ} (ha : 1000/6 ≤ a) (hy : 16*a ≤ 5*y)
    (bound : N-W ≤ 6*a-2*y+1+(a+y)/Real.sqrt a) : N < W := by
  have hs : 12 ≤ √a := le_sqrt_of_sq_le (by linarith)
  have hr := div_le_div_of_nonneg_left (show 0 ≤ a+y by linarith)
    (show (0:ℝ) < 12 by norm_num) hs
  linarith

/-- The affine dependence on y is established at the true widths, before
    relaxing the anchor value V at y=4a. Here k,T stand for cast integers. -/
theorem thinStep {a y N W V slope k T : ℝ} (ha : 0 < a) (hy : 4*a ≤ y)
    (area : W = Real.pi*a*(a+y)) (cut : N ≤ V+slope*(y-4*a))
    (hs : slope ≤ Real.pi*a) (endpt : 1000*V ≤ T)
    (test : T ≤ 1570*(k-1)) (bin : k-1 ≤ 10*a^2) : N < W := by
  have hd := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hy)
  have hp := mul_lt_mul_of_pos_right (show (3.14:ℝ) < π by linarith [pi_gt_d4])
    (pow_pos ha 2)
  linarith

def arc (u x : ℝ) := √(u^2-x^2)
def arcErr (u : ℝ) := √(2*u)/6
def arcRate (u : ℝ) := arcErr u / u

theorem arcCont (u : ℝ) : Continuous (arc u) := by unfold arc; fun_prop

theorem arcArea {u : ℝ} (hu : 0 < u) :
    (∫ x in (0:ℝ)..u, arc u x) = π*u^2/4 := by
  have hc : Continuous (fun x : ℝ => √(1-x^2)) := by fun_prop
  have hd := integral_add_adjacent_intervals
    (hc.intervalIntegrable (-1) 0 (μ := MeasureTheory.volume))
    (hc.intervalIntegrable 0 1)
  have he := integral_comp_neg (a:=0) (b:=1) (fun x : ℝ => √(1-x^2))
  simp only [neg_sq, neg_zero] at he
  rw [integral_sqrt_one_sub_sq, ← he] at hd
  have h : (∫ x in (0:ℝ)..1, √(1-x^2)) = π/4 := by linarith
  have hscale : (fun x => arc u (u*x)) = fun x : ℝ => u*√(1-x^2) := by
    funext x
    unfold arc
    rw [show u^2 - (u*x)^2 = u^2*(1-x^2) by ring, sqrt_mul (sq_nonneg _), sqrt_sq hu.le]
  have hi := smul_integral_comp_mul_left (a:=0) (b:=1) (arc u) u
  simp only [mul_zero, mul_one, smul_eq_mul] at hi
  rw [← hi, hscale, integral_const_mul, h]
  ring

theorem arcSq {u x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ u) :
    arc u x ^ 2 = u^2-x^2 := sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ hx hx' 2))

theorem arcUnit {u x : ℝ} (hx : 0 ≤ x) (hx' : x+1 ≤ u) :
    (arc u x + arc u (x+1))/2 ≤ ∫ s in x..x+1, arc u s := by
  have hc : Continuous (fun t : ℝ => arc u x + (arc u (x+1)-arc u x)*t) := by fun_prop
  have hd : Continuous (fun t : ℝ => arc u (x+t)) := (arcCont u).comp (by fun_prop)
  have hi := integral_mono_on (μ := MeasureTheory.volume) (show (0:ℝ) ≤ 1 by norm_num)
    (hc.intervalIntegrable _ _) (hd.intervalIntegrable _ _) (by
      intro t ht
      apply le_sqrt_of_sq_le
      have h₁ := arcSq hx (show x ≤ u by linarith)
      have h₂ := arcSq (show 0 ≤ x+1 by linarith) hx'
      have hp := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
        (show 0 ≤ 1+(arc u x-arc u (x+1))^2 by positivity)
      linarith only [hp, congrArg (fun z => (1-t)*z) h₁, congrArg (fun z => t*z) h₂])
  rw [integral_add (continuous_const.intervalIntegrable _ _)
        ((show Continuous (fun t : ℝ => (arc u (x+1)-arc u x)*t) by fun_prop).intervalIntegrable _ _),
      integral_const, smul_eq_mul, integral_const_mul, integral_id,
      integral_comp_add_left, add_zero] at hi
  linarith

theorem arcTail {u x : ℝ} (hx : 0 ≤ x) (hxu : x ≤ u) :
    (2/3)*(u-x)*arc u x ≤ ∫ s in x..u, arc u s := by
  have hs : (∫ t in (0:ℝ)..1, √t) = 2/3 := by
    simp_rw [sqrt_eq_rpow]
    rw [integral_rpow (Or.inl (by norm_num)), one_rpow,
        zero_rpow (by norm_num)]
    norm_num
  have hc : Continuous (fun t : ℝ => arc u x * √t) := by fun_prop
  have hd : Continuous (fun t : ℝ => arc u (u-(u-x)*t)) :=
    (arcCont u).comp (by fun_prop)
  have hi := integral_mono_on (μ := MeasureTheory.volume) (show (0:ℝ) ≤ 1 by norm_num)
    (hc.intervalIntegrable _ _) (hd.intervalIntegrable _ _) (by
      intro t ht
      apply le_sqrt_of_sq_le
      rw [mul_pow, arcSq hx hxu, sq_sqrt ht.1]
      linarith only [mul_nonneg (sq_nonneg (u-x))
        (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))])
  rw [integral_const_mul, hs] at hi
  have hh := smul_integral_comp_sub_mul (a:=0) (b:=1) (arc u) (u-x) u
  simp only [mul_one, mul_zero, sub_zero, sub_sub_cancel, smul_eq_mul] at hh
  rw [← hh]
  linarith only [mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hxu)]

theorem arcTailErr {u x : ℝ} (hx : 0 ≤ x) (hxu : x ≤ u) :
    arc u x/2 ≤ (∫ s in x..u, arc u s) + arcErr u := by
  have he := arcTail hx hxu
  have hu : 0 ≤ u := hx.trans hxu
  have hd := sub_nonneg.mpr hxu
  have hsq := sq_sqrt hd
  have hn := sqrt_nonneg (u-x)
  have hp : (1/2-2/3*(u-x))*√(u-x) ≤ 1/6 := by
    have hm := mul_nonneg (show 0 ≤ √(u-x)+1 by positivity)
      (sq_nonneg (2*√(u-x)-1))
    linarith only [hm, congrArg (fun z => z * √(u-x)) hsq]
  have hs : arc u x ≤ √(2*u)*√(u-x) := by
    rw [← sqrt_mul (by positivity)]
    apply sqrt_le_sqrt
    linarith [sq_nonneg (u-x)]
  unfold arcErr
  rcases le_total (0:ℝ) (1/2-2/3*(u-x)) with h|h
  · linarith only [he, mul_le_mul_of_nonneg_left hs h,
      mul_le_mul_of_nonneg_left hp (sqrt_nonneg (2*u))]
  · have h0 : 0 ≤ arc u x := sqrt_nonneg _
    linarith only [he, mul_nonpos_of_nonpos_of_nonneg h h0, sqrt_nonneg (2*u)]

/-- Full grid, including both endpoints, followed by the tail estimate. -/
theorem arcGrid {u x : ℝ} (hx : 0 ≤ x) (n : ℕ) (hn : x+n ≤ u) :
    (∑ i ∈ Finset.range (n+1), arc u (x+i)) ≤
    (∫ s in x..u, arc u s) + arc u x/2 + arcErr u := by
  have trap : (∑ i ∈ Finset.range (n+1), arc u (x+i)) ≤
      (∫ s in x..x+n, arc u s) + arc u x/2 + arc u (x+n)/2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      simp only [Nat.cast_succ, ← add_assoc] at hn ⊢
      have h := arcUnit (show 0 ≤ x+n by positivity) hn
      have hadd := integral_add_adjacent_intervals
        ((arcCont u).intervalIntegrable x (x+n) (μ:=MeasureTheory.volume))
        ((arcCont u).intervalIntegrable _ (x+n+1))
      linarith only [ih (by linarith), h, hadd]
  have hadd := integral_add_adjacent_intervals
    ((arcCont u).intervalIntegrable x (x+n) (μ:=MeasureTheory.volume))
    ((arcCont u).intervalIntegrable _ u)
  linarith only [trap, hadd, arcTailErr (show 0 ≤ x+n by positivity) hn]

def arcSum (u : ℝ) := ∑ i ∈ Finset.range ⌊u⌋₊, arc u (i+1)
def halfSum (u : ℝ) := ∑ i ∈ Finset.range (⌊u-1/2⌋₊+1), arc u (1/2+i)

theorem rInt {u : ℝ} (hu : 0 < u) :
    arcSum u ≤ π*u^2/4 - u/2 + arcErr u := by
  have h := arcGrid (le_refl (0:ℝ)) ⌊u⌋₊ (by simpa using Nat.floor_le hu.le)
  rw [Finset.sum_range_succ', arcArea hu] at h
  have h0 : arc u 0 = u := by simp [arc, sqrt_sq hu.le]
  simp only [Nat.cast_succ, Nat.cast_zero, zero_add, h0] at h
  unfold arcSum
  linarith

theorem rHalf {u : ℝ} (hu : 1/2 ≤ u) :
    halfSum u ≤ π*u^2/4 + arcErr u := by
  have hp : 0 < u := by linarith
  have h := arcGrid (u:=u) (show (0:ℝ) ≤ 1/2 by norm_num) ⌊u-1/2⌋₊
    (by linarith [Nat.floor_le (sub_nonneg.mpr hu)])
  have hi := integral_mono_on (μ := MeasureTheory.volume) (show (0:ℝ) ≤ 1/2 by norm_num)
    ((continuous_const (y:=arc u (1/2))).intervalIntegrable _ _)
    ((arcCont u).intervalIntegrable _ _) (by
      intro t ht
      apply sqrt_le_sqrt
      linarith only [pow_le_pow_left₀ ht.1 ht.2 2])
  rw [integral_const, smul_eq_mul] at hi
  have hadd := integral_add_adjacent_intervals
    ((arcCont u).intervalIntegrable 0 (1/2) (μ:=MeasureTheory.volume))
    ((arcCont u).intervalIntegrable _ u)
  rw [arcArea hp] at hadd
  unfold halfSum
  linarith

theorem rateSq {u : ℝ} (hu : 0 < u) : arcRate u ^ 2 = 1/(18*u) := by
  unfold arcRate arcErr
  rw [div_pow, div_pow, sq_sqrt (by positivity)]
  field_simp
  ring

/-- Cauchy and uv ≥ (8/9)a² suffice, without differentiating a mean. -/
theorem pairRate {u v a : ℝ} (ha : 0 < a) (hu : 2*a/3 ≤ u) (hv : 2*a/3 ≤ v)
    (hm : u+v = 2*a) : arcRate u + arcRate v ≤ 1/(2*√a) := by
  have up : 0 < u := by linarith
  have vp : 0 < v := by linarith
  have hprod : 8*a^2/9 ≤ u*v := by
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv),
      congrArg (fun z => a*z) hm]
  have rr : 2*(1/(18*u)+1/(18*v)) ≤ 1/(4*a) := by
    field_simp
    nlinarith [congrArg (fun z => a*z) hm]
  have h : (arcRate u+arcRate v)^2 ≤ (1/(2*√a))^2 := by
    rw [div_pow, one_pow, mul_pow, sq_sqrt ha.le]
    linarith only [rr, rateSq up, rateSq vp, sq_nonneg (arcRate u-arcRate v)]
  apply (sq_le_sq₀ _ (by positivity : (0:ℝ) ≤ 1/(2*√a))).mp h
  unfold arcRate arcErr
  positivity

def stripRate (u : ℝ) := arcSum u / u

theorem stripRateLarge {u : ℝ} (hu : 1 ≤ u) :
    stripRate u ≤ π*u/4 - 1/2 + arcRate u := by
  have up : 0 < u := by linarith
  unfold stripRate arcRate
  have hr := rInt up
  field_simp
  linarith

theorem stripRateLt {u : ℝ} (hu : 0 < u) : stripRate u < π*u/4 := by
  rcases lt_or_ge u 1 with h|h
  · have h0 : ⌊u⌋₊ = 0 := Nat.floor_eq_zero.mpr h
    simp only [stripRate, arcSum, h0, Finset.range_zero, Finset.sum_empty, zero_div]
    positivity
  · have hr : arcRate u < 1/2 := by
      have hq : 1/(18*u) ≤ (1:ℝ)/18 := by
        apply one_div_le_one_div_of_le (by norm_num)
        linarith
      nlinarith [rateSq hu]
    linarith [stripRateLarge h]

/-- C(u,v) and M(u,y) written in rows. The index i in cornerRow corresponds to
    the odd frequency 2i+1. The index in stripRow starts from transverse mode 1. -/
def cornerRows (u v : ℝ) : ℝ :=
  ∑ i ∈ Finset.range ⌊u+1/2⌋₊, (⌊v/u * arc u (1/2+i) + 1/2⌋₊ : ℝ)
def stripRows (u y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range ⌊u⌋₊, (1 + (⌊y/u * arc u (i+1)⌋₊ : ℝ))

theorem cornerRowsLe {u v : ℝ} (hu : 1 ≤ u) (hv : 0 ≤ v) :
    cornerRows u v ≤ π*u*v/4 + v*arcRate u + u/2 + 1/4 := by
  have up : 0 < u := by linarith
  have hfloor : ⌊u+1/2⌋₊ = ⌊u-1/2⌋₊+1 := by
    rw [show u+1/2 = (u-1/2)+1 by ring, Nat.floor_add_one (by linarith : 0 ≤ u-1/2)]
  calc
    cornerRows u v ≤ ∑ i ∈ Finset.range ⌊u+1/2⌋₊, (v/u * arc u (1/2+i) + 1/2) := by
      exact Finset.sum_le_sum (fun i _ => Nat.floor_le (by unfold arc; positivity))
    _ = v/u * halfSum u + ⌊u+1/2⌋₊ * (1/2 : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, hfloor]
      rfl
    _ ≤ v/u * (π*u^2/4 + arcErr u) + (u+1/2) * (1/2) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (rHalf (by linarith)) (by positivity))
        (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by norm_num))
    _ = _ := by unfold arcRate; field_simp; ring

theorem stripRowsLe {u y : ℝ} (hu : 0 < u) (hy : 0 ≤ y) :
    stripRows u y ≤ (⌊u⌋₊ : ℝ) + stripRate u * y := by
  calc
    stripRows u y ≤ ∑ i ∈ Finset.range ⌊u⌋₊, (1 + y/u * arc u (i+1)) := by
      apply Finset.sum_le_sum
      intro i _
      exact add_le_add le_rfl (Nat.floor_le (by unfold arc; positivity))
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum]
      unfold stripRate arcSum
      ring

theorem stripRowsLarge {u y : ℝ} (hu : 1 ≤ u) (hy : 0 ≤ y) :
    stripRows u y ≤ π*u*y/4 - y/2 + arcRate u*y + u := by
  have up : 0 < u := by linarith
  linarith only [stripRowsLe up hy, Nat.floor_le up.le,
    mul_le_mul_of_nonneg_right (stripRateLarge hu) hy]

def corners4 (u v r s : ℝ) : ℝ :=
  cornerRows u r + cornerRows u s + cornerRows v r + cornerRows v s
def strips4 (u v r s y : ℝ) : ℝ :=
  stripRows u y + stripRows v y + stripRows r y + stripRows s y

theorem bOneBound {a u v r s y N W : ℝ} (ha : 8 ≤ a) (hy : 0 ≤ y)
    (hu : 2*a/3 ≤ u) (hv : 2*a/3 ≤ v) (hr : 2*a/3 ≤ r) (hs : 2*a/3 ≤ s)
    (huv : u+v = 2*a) (hrs : r+s = 2*a) (area : W = π*a*(a+y))
    (cut : N ≤ corners4 u v r s + strips4 u v r s y) :
    N-W ≤ 6*a-2*y+1+(a+y)/√a := by
  have ap : 0 < a := by linarith
  have up : 1 ≤ u := by linarith
  have vp : 1 ≤ v := by linarith
  have rp : 1 ≤ r := by linarith
  have sp : 1 ≤ s := by linarith
  have pc := pairRate ap hu hv huv
  have pd := pairRate ap hr hs hrs
  have hc : corners4 u v r s ≤
      π*(u+v)*(r+s)/4 + (r+s)*(arcRate u+arcRate v) + (u+v) + 1 := by
    have rp' : 0 ≤ r := by linarith
    have sp' : 0 ≤ s := by linarith
    unfold corners4
    linarith only [cornerRowsLe up rp', cornerRowsLe up sp', cornerRowsLe vp rp',
      cornerRowsLe vp sp']
  have ht : strips4 u v r s y ≤ π*((u+v)+(r+s))*y/4 - 2*y +
      ((arcRate u+arcRate v)+(arcRate r+arcRate s))*y + ((u+v)+(r+s)) := by
    unfold strips4
    linarith only [stripRowsLarge up hy, stripRowsLarge vp hy,
      stripRowsLarge rp hy, stripRowsLarge sp hy]
  rw [huv,hrs] at hc ht
  have he : (a+y)/√a = 2*a*(1/(2*√a)) + (1/(2*√a)+1/(2*√a))*y := by
    field_simp
    ring
  rw [he]
  linarith only [cut, area, hc, ht, mul_le_mul_of_nonneg_left pc (show 0 ≤ 2*a by positivity),
    mul_le_mul_of_nonneg_right (add_le_add pc pd) hy]

def relaxedStrip (u a : ℝ) : ℝ := (⌊u⌋₊ : ℝ) + stripRate u * (4*a)
def trueAnchor (a u v r s : ℝ) : ℝ := corners4 u v r s +
  (relaxedStrip u a + relaxedStrip v a + relaxedStrip r a + relaxedStrip s a)

theorem thinAnchor {a u v r s y N W k T : ℝ} (ha : 0 < a) (hy : 4*a ≤ y)
    (hu : 0 < u) (hv : 0 < v) (hr : 0 < r) (hs : 0 < s)
    (huv : u+v = 2*a) (hrs : r+s = 2*a) (area : W = π*a*(a+y))
    (cut : N ≤ corners4 u v r s + strips4 u v r s y)
    (endpt : 1000*trueAnchor a u v r s ≤ T)
    (test : T ≤ 1570*(k-1)) (bin : k-1 ≤ 10*a^2) : N < W := by
  have yp : 0 ≤ y := by linarith
  apply thinStep (slope:=stripRate u+stripRate v+stripRate r+stripRate s)
    ha hy area _ _ endpt test bin
  · unfold trueAnchor relaxedStrip
    unfold strips4 at cut
    linarith only [cut, stripRowsLe hu yp, stripRowsLe hv yp, stripRowsLe hr yp, stripRowsLe hs yp]
  · linarith only [stripRateLt hu, stripRateLt hv, stripRateLt hr, stripRateLt hs,
      congrArg (fun z => π*z) huv, congrArg (fun z => π*z) hrs]

end SF
