import SquareFrame.Thin
import SquareFrame.High
import SquareFrame.Floor

noncomputable section
open Real intervalIntegral Finset
namespace SF

/-- The positive ordered lattice count split at the diagonal. -/
def octCells (t : ℝ) (k : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (range k).sigma fun i => range ⌊arc t (i+1)⌋₊

private def octFlip : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ)
  | ⟨i,j⟩ => ⟨j,i⟩

private theorem flip2 (p : Σ _ : ℕ, ℕ) : octFlip (octFlip p) = p := by cases p; rfl

theorem octCellsCard (t : ℝ) (k : ℕ) :
    ((octCells t k).card:ℝ) = floors k (fun i => arc t (i+1)) := by
  unfold octCells floors
  rw [card_sigma, Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [card_range, ← Int.natCast_floor_eq_floor (show 0 ≤ arc t (i+1) by unfold arc; positivity)]
  push_cast
  rfl

theorem memRealPts {i j : ℕ} {t : ℝ} :
    (⟨i,j⟩ : Σ _ : ℕ, ℕ) ∈ pts ⌊t^2⌋₊ ↔
      ((i:ℝ)+1)^2 + ((j:ℝ)+1)^2 ≤ t^2 := by
  rw [mem_pts, Nat.le_floor_iff (sq_nonneg _)]
  push_cast
  rfl

theorem memOctCells {i j k : ℕ} {t : ℝ} (ht : 0 < t) (hk : 2*(k:ℝ)^2 ≤ t^2) :
    (⟨i,j⟩ : Σ _ : ℕ, ℕ) ∈ octCells t k ↔
    i < k ∧ ((i:ℝ)+1)^2 + ((j:ℝ)+1)^2 ≤ t^2 := by
  have hp : 0 ≤ arc t (i+1) := sqrt_nonneg _
  simp only [octCells, mem_sigma, mem_range]
  rw [show j < ⌊arc t (i+1)⌋₊ ↔ j+1 ≤ ⌊arc t (i+1)⌋₊ from Nat.lt_iff_add_one_le, Nat.le_floor_iff hp, Nat.cast_add, Nat.cast_one]
  apply and_congr_right
  intro hi
  have hi' : (i:ℝ)+1 ≤ k := by exact_mod_cast hi
  have hit : (i:ℝ)+1 ≤ t := by nlinarith
  rw [← sq_le_sq₀ (by positivity) hp, arcSq (by positivity) hit]
  constructor <;> intro h <;> linarith

private theorem memFlipOct {i j k : ℕ} {t : ℝ} (ht : 0 < t) (hk : 2*(k:ℝ)^2 ≤ t^2) :
    (⟨i,j⟩ : Σ _ : ℕ, ℕ) ∈ (octCells t k).image octFlip ↔
    j < k ∧ ((i:ℝ)+1)^2 + ((j:ℝ)+1)^2 ≤ t^2 := by
  rw [mem_image, add_comm, ← memOctCells ht hk]
  constructor
  · rintro ⟨a, ha, h⟩
    have h' := congrArg octFlip h
    rw [flip2] at h'
    rw [h'] at ha
    exact ha
  · intro h
    exact ⟨⟨j,i⟩,h,rfl⟩

theorem octCount {t : ℝ} {k : ℕ} (ht : 0 < t) (hk : 2*(k:ℝ)^2 ≤ t^2)
    (hk' : t^2 < 2*((k:ℝ)+1)^2) :
    D t = 2*floors k (fun i => arc t (i+1)) - (k:ℝ)^2 := by
  have hu : octCells t k ∪ (octCells t k).image octFlip = pts ⌊t^2⌋₊ := by
    ext ⟨i,j⟩
    rw [mem_union,memOctCells ht hk,memFlipOct ht hk,memRealPts]
    constructor
    · rintro (⟨_,h⟩|⟨_,h⟩) <;> exact h
    intro h
    rcases lt_or_ge i k with hi|hi
    · exact Or.inl ⟨hi,h⟩
    rcases lt_or_ge j k with hj|hj
    · exact Or.inr ⟨hj,h⟩
    have hu : (k:ℝ) ≤ i := by exact_mod_cast hi
    have hv : (k:ℝ) ≤ j := by exact_mod_cast hj
    exfalso
    nlinarith
  have hi : octCells t k ∩ (octCells t k).image octFlip =
      (range k).sigma (fun _ => range k) := by
    ext ⟨i,j⟩
    rw [mem_inter,memOctCells ht hk,memFlipOct ht hk,mem_sigma,mem_range,mem_range]
    constructor
    · rintro ⟨⟨h,_⟩,⟨h',_⟩⟩
      exact ⟨h,h'⟩
    rintro ⟨hi,hj⟩
    have hu : (i:ℝ)+1 ≤ k := by exact_mod_cast hi
    have hv : (j:ℝ)+1 ≤ k := by exact_mod_cast hj
    have h : ((i:ℝ)+1)^2 + ((j:ℝ)+1)^2 ≤ t^2 := by nlinarith
    exact ⟨⟨hi,h⟩,⟨hj,h⟩⟩
  have hinj : Function.Injective octFlip := Function.LeftInverse.injective flip2
  have hc := card_union_add_card_inter (octCells t k) ((octCells t k).image octFlip)
  rw [hu,hi,card_image_of_injective _ hinj,card_pts,card_sigma] at hc
  simp only [card_range, sum_const, smul_eq_mul] at hc
  have hd := congrArg (fun n : ℕ => (n:ℝ)) hc
  push_cast at hd
  rw [← octCellsCard]
  unfold D
  linarith

theorem octArea {t : ℝ} (ht : 0<t) :
    π*t^2/4 = 2*(∫ x in (0:ℝ)..t/√2, arc t x) - (t/√2)^2 := by
  have hπ : 0 < π := pi_pos
  have hs : (∫ x in (0:ℝ)..√2/2, √(1-x^2)) = (1/2 + π/4)/2 := by
    have hu := integral_comp_mul_deriv (a:=0) (b:=π/4)
      (fun x _ => hasDerivAt_sin x) continuousOn_cos
      (show Continuous (fun x : ℝ => √(1-x^2)) by fun_prop)
    rw [sin_zero, sin_pi_div_four] at hu
    rw [← hu]
    have hv : (∫ x in (0:ℝ)..π/4, ((fun y : ℝ => √(1-y^2)) ∘ sin) x * cos x) =
        ∫ x in (0:ℝ)..π/4, cos x ^ 2 := by
      apply integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by positivity : (0:ℝ) ≤ π/4)] at hx
      have he := cos_eq_sqrt_one_sub_sin_sq (show -(π/2) ≤ x by linarith [hx.1])
        (show x ≤ π/2 by linarith [hx.2])
      simp only [Function.comp_apply, ← he]
      rw [sq]
    rw [hv,integral_cos_sq,sin_zero,cos_zero,cos_pi_div_four,sin_pi_div_four]
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hscale : (fun x => arc t (t*x)) = fun x : ℝ => t*√(1-x^2) := by
    funext x
    unfold arc
    rw [show t^2 - (t*x)^2 = t^2*(1-x^2) by ring, sqrt_mul (sq_nonneg _), sqrt_sq ht.le]
  have hi := smul_integral_comp_mul_left (a:=0) (b:=√2/2) (arc t) t
  have hh : t*(√2/2) = t/√2 := by
    field_simp
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  rw [mul_zero,hh,smul_eq_mul,hscale,integral_const_mul,hs] at hi
  rw [← hi,div_pow,sq_sqrt (by norm_num)]
  ring

private theorem arcMajor {t x y : ℝ} (hx : 0 ≤ x) (hx' : x < t)
    (hy : 0 ≤ y) (hy' : y ≤ t) :
    arc t y ≤ arc t x - (x/arc t x)*(y-x) := by
  have hp : 0 < arc t x := sqrt_pos.mpr (by nlinarith)
  rw [div_mul_eq_mul_div, le_sub_comm, div_le_iff₀ hp]
  linarith only [sq_nonneg (x-y), sq_nonneg (arc t x-arc t y),
    arcSq hx hx'.le, arcSq hy hy']

private theorem octTrapUnit {t x : ℝ} (hx : 0 ≤ x) (hx' : x+1 < t) :
    2*(∫ s in x..x+1, arc t s) - (arc t x + arc t (x+1)) ≤
    (x+1)/arc t (x+1) - x/arc t x := by
  have hc : Continuous (fun z : ℝ => arc t x - (x/arc t x)*z) := by fun_prop
  have hd : Continuous (fun z : ℝ => arc t (x+z)) := (arcCont t).comp (by fun_prop)
  have hi := integral_mono_on (μ := MeasureTheory.volume) (show (0:ℝ) ≤ 1 by norm_num)
    (hd.intervalIntegrable _ _) (hc.intervalIntegrable _ _) (by
      intro z hz
      have h := arcMajor hx (show x<t by linarith) (show 0 ≤ x+z by linarith [hz.1])
        (show x+z ≤ t by linarith [hz.2])
      linarith only [h])
  rw [integral_sub (continuous_const.intervalIntegrable _ _)
        ((show Continuous (fun z : ℝ => (x/arc t x)*z) by fun_prop).intervalIntegrable _ _),
      integral_const, smul_eq_mul, integral_const_mul, integral_id,
      integral_comp_add_left, add_zero] at hi
  have hj := arcMajor (show 0≤x+1 by positivity) hx' hx (by linarith)
  linarith only [hi,hj]

def octTrap (t : ℝ) (k : ℕ) : ℝ :=
  t/2 + (∑ i ∈ range k, arc t (i+1)) - arc t k/2

theorem octTrapBound {t : ℝ} {k : ℕ} (ht : 0 < t) (hk : (k:ℝ)<t) :
    0 ≤ 2*((∫ s in (0:ℝ)..k, arc t s)-octTrap t k) ∧
    2*((∫ s in (0:ℝ)..k, arc t s)-octTrap t k) ≤ (k:ℝ)/arc t k := by
  induction k with
  | zero =>
    have h0 : arc t 0 = t := by simp [arc, sqrt_sq ht.le]
    simp [octTrap,h0]

  | succ k ih =>
    have hk' : (k:ℝ)+1 < t := by exact_mod_cast hk
    have hj := ih (by linarith)
    have hc := integral_add_adjacent_intervals
      ((arcCont t).intervalIntegrable 0 k (μ:=MeasureTheory.volume))
      ((arcCont t).intervalIntegrable _ ((k:ℝ)+1))
    have hs : octTrap t (k+1) = octTrap t k +
        (arc t k + arc t (k+1))/2 := by
      unfold octTrap
      rw [sum_range_succ]
      push_cast
      ring
    have h1 := arcUnit (show 0 ≤ (k:ℝ) by positivity) hk'.le
    have h2 := octTrapUnit (show 0 ≤ (k:ℝ) by positivity) hk'
    rw [hs]
    push_cast
    constructor
    · linarith only [hc,hj.1,h1]
    · linarith only [hc,hj.2,h2]

private theorem octAbove {t z x : ℝ} (hz : 2*z^2 = t^2)
    (hx : 0≤x) (hx' : x≤z) : 0 ≤ arc t x-x ∧ arc t x-x ≤ 2*(z-x) := by
  have lo : x ≤ arc t x := by
    apply le_sqrt_of_sq_le
    linarith only [pow_le_pow_left₀ hx hx' 2, hz]
  have hi : arc t x ≤ 2*z-x := by
    apply sqrt_le_iff.mpr
    exact ⟨by linarith, by linarith only [hz, sq_nonneg (x-z)]⟩
  constructor <;> linarith

theorem octTailBound {t z x : ℝ} (hz : 2*z^2 = t^2)
    (hx : 0≤x) (hx' : x≤z) (hx'' : z < x+1) :
    0 ≤ 2*(∫ s in x..z, arc t s-s) ∧ 2*(∫ s in x..z, arc t s-s) ≤ 2 := by
  have hc : Continuous (fun s => arc t s-s) := (arcCont t).sub continuous_id
  have hd : Continuous (fun s => 2*(z-s)) := by fun_prop
  have hi := integral_mono_on (μ := MeasureTheory.volume) hx'
    (hc.intervalIntegrable _ _) (hd.intervalIntegrable _ _) (by
      intro s hs
      exact (octAbove hz (hx.trans hs.1) hs.2).2)
  have hj := integral_mono_on (μ := MeasureTheory.volume) hx'
    ((continuous_const (y:=(0:ℝ))).intervalIntegrable _ _) (hc.intervalIntegrable _ _) (by
      intro s hs
      exact (octAbove hz (hx.trans hs.1) hs.2).1)
  rw [integral_const_mul,integral_sub (g:=fun s : ℝ => s) (continuous_const.intervalIntegrable _ _)
    (continuous_id.intervalIntegrable _ _),integral_const,smul_eq_mul,integral_id] at hi
  rw [integral_const, smul_eq_mul] at hj
  constructor
  · linarith only [hj]
  · linarith only [hi, pow_le_pow_left₀ (sub_nonneg.mpr hx') (show z-x ≤ 1 by linarith) 2]

theorem high_arc {t : ℝ} (ht : 0 < t)
    (hw : 18 ≤ ⌊t / Real.sqrt 2⌋₊ →
      Nonempty (WindowData ⌊t / Real.sqrt 2⌋₊ t (fun i => arc t (i+1)))) :
    (169/200)*t-37 ≤ defect t ∧ defect t ≤ (231/200)*t+95 := by
  let z := t/√2
  let k := ⌊z⌋₊
  have hp : 0 < z := by unfold z; positivity
  have hz : 2*z^2 = t^2 := by
    unfold z
    rw [div_pow,sq_sqrt (by norm_num)]
    ring
  have hz' : z < t := by nlinarith
  have hk : (k:ℝ) ≤ z := Nat.floor_le hp.le
  have hk' : z < (k:ℝ)+1 := Nat.lt_floor_add_one z
  have kn : 0 ≤ (k:ℝ) := by positivity
  have hk2 : 2*(k:ℝ)^2 ≤ t^2 := by nlinarith
  have hk3 : t^2 < 2*((k:ℝ)+1)^2 := by nlinarith
  have he := octTrapBound ht (hk.trans_lt hz')
  have hf := octAbove hz kn hk
  have hs : 0 < arc t k := sqrt_pos.mpr (by nlinarith)
  have hb : (k:ℝ)/arc t k ≤ 1 := (div_le_one hs).mpr (by linarith only [hf.1])
  unfold defect
  apply high_from_geometry (k:=k) (f:=fun i => arc t (i+1)) (trap:=octTrap t k)
    (fk:=arc t k) (err:=2*((∫ s in (0:ℝ)..k, arc t s)-octTrap t k))
    (tail:=2*(∫ s in (k:ℝ)..z, arc t s-s)) ht hk2 rfl _ (octCount ht hk2 hk3)
    ⟨he.1,he.2.trans hb⟩ (octTailBound hz kn hk hk') ⟨hf.1,by linarith [hf.2]⟩
    (fun h => Classical.choice (hw h))
  rw [integral_sub (g:=fun s : ℝ => s) ((arcCont t).intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),
    integral_id]
  have him := integral_add_adjacent_intervals
    ((arcCont t).intervalIntegrable 0 k (μ:=MeasureTheory.volume))
    ((arcCont t).intervalIntegrable _ z)
  have ho : π*t^2/4 = 2*(∫ x in (0:ℝ)..z, arc t x) - z^2 := octArea ht
  linarith only [him,ho]

end SF
