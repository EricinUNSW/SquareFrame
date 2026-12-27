import SquareFrame.High
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Order.Lattice

/-!
A kernel certificate and an integrated chord inequality for the 18 samples.
For each slope, the certificate supplies a lower bound on all 18 residue sums.
Each left endpoint carries the toll of its interval in units of 10⁻⁶.
-/
namespace SF.Angles
open Finset MeasureTheory

structure Node where
  a : ℕ
  b : ℕ
  m : ℕ
  toll : ℕ

def Node.num (p : Node) := 90*p.b-2*p.m
noncomputable def Node.val (p : Node) : ℝ := (p.a : ℝ) / p.b
noncomputable def Node.ht (p : Node) : ℝ := (p.num : ℝ) / (90*p.b)

def subtotal (p : Node) (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => subtotal p j i + min (i+1) (18-i) * ((i*p.a+18*p.b-j*p.a)%p.b)
def minCheck (p : Node) : ℕ → Bool
  | 0 => true
  | j+1 => minCheck p j && decide (p.m ≤ subtotal p j 18)

def valid (p : Node) : Bool :=
  decide (0 < p.b ∧ p.a ≤ p.b) && minCheck p 18

def adjacent (p q : Node) : Bool :=
  decide (p.b*q.a = p.a*q.b + 1 ∧ 17 < p.b+q.b ∧
    1000000*(q.b*p.num+p.b*q.num) ≤ p.toll*(90*q.b^2*(2*p.b^2+3*p.a^2)))

def check (p : Node) : List Node → Bool
  | [] => valid p && decide (p.a = p.b)
  | q :: qs => valid p && adjacent p q && check q qs

def total (p : Node) : List Node → ℕ
  | [] => 0
  | q :: qs => p.toll + total q qs

def first : Node := ⟨0,1,0,36909⟩
def rest : List Node := [
  ⟨1,17,570,886⟩, ⟨1,16,555,889⟩, ⟨1,15,540,890⟩, ⟨1,14,519,886⟩,
  ⟨1,13,498,879⟩, ⟨1,12,471,888⟩, ⟨1,11,441,939⟩, ⟨1,10,405,1156⟩,
  ⟨1,9,360,693⟩, ⟨2,17,685,887⟩, ⟨1,8,309,1030⟩, ⟨2,15,600,1311⟩,
  ⟨1,7,261,1534⟩, ⟨2,13,517,1889⟩, ⟨1,6,219,1431⟩, ⟨3,17,677,568⟩,
  ⟨2,11,442,565⟩, ⟨3,16,647,1790⟩, ⟨1,5,180,2043⟩, ⟨3,14,565,796⟩,
  ⟨2,9,360,851⟩, ⟨3,13,525,454⟩, ⟨4,17,678,2545⟩, ⟨1,4,133,2836⟩,
  ⟨4,15,600,592⟩, ⟨3,11,443,1541⟩, ⟨2,7,265,991⟩, ⟨5,17,684,536⟩,
  ⟨3,10,405,704⟩, ⟨4,13,522,482⟩, ⟨5,16,633,4127⟩, ⟨1,3,90,3889⟩,
  ⟨6,17,666,423⟩, ⟨5,14,561,580⟩, ⟨4,11,444,1134⟩, ⟨3,8,311,955⟩,
  ⟨5,13,524,1916⟩, ⟨2,5,180,1427⟩, ⟨7,17,688,403⟩, ⟨5,12,483,1264⟩,
  ⟨3,7,264,932⟩, ⟨7,16,645,581⟩, ⟨4,9,360,827⟩, ⟨5,11,445,585⟩,
  ⟨6,13,516,489⟩, ⟨7,15,585,435⟩, ⟨8,17,642,7295⟩, ⟨1,2,45,7068⟩,
  ⟨9,17,642,407⟩, ⟨8,15,585,452⟩, ⟨7,13,516,534⟩, ⟨6,11,445,741⟩,
  ⟨5,9,360,511⟩, ⟨9,16,645,806⟩, ⟨4,7,264,1069⟩, ⟨7,12,483,335⟩,
  ⟨10,17,688,1165⟩, ⟨3,5,180,1520⟩, ⟨8,13,524,738⟩, ⟨5,8,311,857⟩,
  ⟨7,11,444,430⟩, ⟨9,14,561,310⟩, ⟨11,17,666,2787⟩, ⟨2,3,90,2839⟩,
  ⟨11,16,633,322⟩, ⟨9,13,522,465⟩, ⟨7,10,405,350⟩, ⟨12,17,684,637⟩,
  ⟨5,7,265,971⟩, ⟨8,11,443,366⟩, ⟨11,15,600,1717⟩, ⟨3,4,133,1495⟩,
  ⟨13,17,678,261⟩, ⟨10,13,525,484⟩, ⟨7,9,360,446⟩, ⟨11,14,565,1125⟩,
  ⟨4,5,180,962⟩, ⟨13,16,647,298⟩, ⟨9,11,442,297⟩, ⟨14,17,677,739⟩,
  ⟨5,6,219,959⟩, ⟨11,13,517,763⟩, ⟨6,7,261,641⟩, ⟨13,15,600,496⟩,
  ⟨7,8,309,422⟩, ⟨15,17,685,326⟩, ⟨8,9,360,537⟩, ⟨9,10,405,430⟩,
  ⟨10,11,441,401⟩, ⟨11,12,471,393⟩, ⟨12,13,498,392⟩, ⟨13,14,519,391⟩,
  ⟨14,15,540,388⟩, ⟨15,16,555,384⟩, ⟨16,17,570,15850⟩, ⟨1,1,0,0⟩ ]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem certificate : check first rest = true ∧ total first rest = 153930 ∧ rest.length = 96 := by
  decide +kernel

theorem subtotal_spec (p : Node) (j n : ℕ) :
    subtotal p j n = ∑ i ∈ range n,
      min (i+1) (18-i) * ((i*p.a+18*p.b-j*p.a)%p.b) := by
  induction n with
  | zero => simp [subtotal]
  | succ n ih => rw [subtotal, ih, sum_range_succ]

theorem minCheck_spec (p : Node) (n : ℕ) (h : minCheck p n = true) :
    ∀ j < n, p.m ≤ subtotal p j 18 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [minCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    intro j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with k|k
    · exact ih h.1 j k
    · exact k.symm ▸ h.2

theorem valid_spec {p : Node} (hp : valid p = true) :
    0 < (p.b:ℝ) ∧ p.val ∈ Set.Icc (0:ℝ) 1 ∧ EndBound p.val p.ht := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hp
  have hb : 0 < (p.b:ℝ) := by exact_mod_cast hp.1.1
  refine ⟨hb, ⟨by unfold Node.val; positivity, ?_⟩, ?_⟩
  · apply (div_le_iff₀ hb).mpr
    rw [one_mul]
    exact_mod_cast hp.1.2
  · apply endpoint_sound hp.1.2 hp.1.1 (m := p.m)
    intro j hj
    have h := minCheck_spec p 18 hp.2 j (mem_range.mp hj)
    rw [subtotal_spec] at h
    exact h

theorem adj_spec {p q : Node} (hp : valid p = true) (hq : valid q = true)
    (hpq : adjacent p q = true) :
    p.val < q.val ∧ Gap p.val q.val ∧
    (q.val-p.val)*((p.ht+q.ht)/2)/(1+3*p.val^2/2) ≤ (p.toll:ℝ)/1000000 := by
  simp only [adjacent, decide_eq_true_eq] at hpq
  obtain ⟨hd,hdn,hbound⟩ := hpq
  have hb := (valid_spec hp).1
  have hd' := (valid_spec hq).1
  have de : (p.b:ℝ)*q.a = p.a*q.b+1 := by exact_mod_cast hd
  have hwidth : q.val-p.val = 1/((p.b:ℝ)*q.b) := by
    unfold Node.val
    field_simp
    linarith only [de]
  refine ⟨?_,?_,?_⟩
  · apply sub_pos.mp
    rw [hwidth]
    positivity
  · have hgap := farey_gap (a := p.a) (b := p.b) (c := q.a) (d := q.b)
      (by exact_mod_cast hb) (by exact_mod_cast hd')
      (by omega) (by omega)
    push_cast at hgap
    exact hgap
  · have hi : (1000000:ℝ)*(q.b*p.num+p.b*q.num) ≤
        p.toll*(90*q.b^2*(2*p.b^2+3*p.a^2)) := by exact_mod_cast hbound
    rw [hwidth]
    calc
      _ = ((q.b:ℝ)*p.num+p.b*q.num) / (90*q.b^2*(2*p.b^2+3*p.a^2)) := by
        unfold Node.ht Node.val
        field_simp
      _ ≤ _ := by
        apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
        linarith only [hi]

noncomputable def env (x : ℝ) := (range 18).sup' (by exact ⟨0,mem_range.mpr (by decide)⟩)
  (fun j => 1 - 2 * win (fun i => Int.fract (((i:ℝ)-j)*x)))

theorem env_le (x y : ℝ) : env x ≤ y ↔ EndBound x y := by
  unfold env EndBound
  exact sup'_le_iff _ _

theorem env_nonneg (x : ℝ) : 0 ≤ env x :=
  endBound_nonneg ((env_le x _).mp le_rfl)

theorem linear_majorant {A B L R x : ℝ} (hab : A < B) (hg : Gap A B)
    (hL : EndBound A L) (hR : EndBound B R) (hx : x ∈ Set.Icc A B) :
    env x ≤ L+(R-L)/(B-A)*(x-A) := by
  have hd : 0 < B-A := sub_pos.mpr hab
  rcases hx.1.eq_or_lt with e|h1
  · subst x
    simpa using (env_le A L).mpr hL
  rcases hx.2.eq_or_lt with e|h2
  · subst x
    rw [div_mul_cancel₀ _ hd.ne']
    simpa using (env_le B R).mpr hR
  let r := (x-A)/(B-A)
  have hr : 0 < r := div_pos (sub_pos.mpr h1) hd
  have hr' : r < 1 := (div_lt_one hd).mpr (by linarith)
  have h := envelope_chord hab hg hr hr' hL hR
  have h0 : (1-r)*A+r*B = x := by
    dsimp [r]
    field_simp
    ring
  rw [h0] at h
  apply (env_le x _).mpr
  convert h using 1
  dsimp [r]
  ring

theorem area_chord {A B L R : ℝ} {g : ℝ → ℝ}
    (ha : 0 ≤ A) (hab : A < B) (hg : Gap A B)
    (hL : EndBound A L) (hR : EndBound B R)
    (hint : IntervalIntegrable g volume A B)
    (h : ∀ x ∈ Set.Icc A B, g x ≤ env x/(1+3*x^2/2)) :
    (∫ x in A..B, g x) ≤ (B-A)*((L+R)/2)/(1+3*A^2/2) := by
  let p := L/(1+3*A^2/2)
  let q := (R-L)/(B-A)/(1+3*A^2/2)
  let r := p-q*A
  have hi : IntervalIntegrable (fun x => q*x) volume A B :=
    (continuous_const.mul continuous_id').intervalIntegrable _ _
  have hj : IntervalIntegrable (fun _ => r) volume A B := intervalIntegrable_const
  have hs : IntervalIntegrable (fun x => r+q*x) volume A B := hj.add hi
  refine le_trans (intervalIntegral.integral_mono_on hab.le hint hs ?_) (le_of_eq ?_)
  · intro x hx
    have hden : 1+3*A^2/2 ≤ 1+3*x^2/2 := by nlinarith [hx.1]
    calc
      g x ≤ env x/(1+3*x^2/2) := h x hx
      _ ≤ env x/(1+3*A^2/2) :=
        div_le_div_of_nonneg_left (env_nonneg x) (by positivity) hden
      _ ≤ (L+(R-L)/(B-A)*(x-A))/(1+3*A^2/2) :=
        div_le_div_of_nonneg_right (linear_majorant hab hg hL hR hx) (by positivity)
      _ = r+q*x := by dsimp [p,q,r]; ring
  · rw [intervalIntegral.integral_add hj hi, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,integral_id,smul_eq_mul]
    have hd : 0 < B-A := sub_pos.mpr hab
    dsimp [p,q,r]
    field_simp
    ring

theorem chain_valid {p : Node} {ps : List Node} (h : check p ps = true) : valid p = true := by
  cases ps with
  | nil =>
    simp only [check, Bool.and_eq_true] at h
    exact h.1
  | cons q qs =>
    simp only [check, Bool.and_eq_true] at h
    exact h.1.1

theorem chain {g : ℝ → ℝ} (hint : IntervalIntegrable g volume 0 1)
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, g x ≤ env x/(1+3*x^2/2))
    (p : Node) (ps : List Node) (hc : check p ps = true) :
    (∫ x in p.val..1, g x) ≤ (total p ps:ℝ)/1000000 := by
  induction ps generalizing p with
  | nil =>
    have hb := (valid_spec (chain_valid hc)).1
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hv : p.val = 1 := by
      unfold Node.val
      rw [hc.2,div_self hb.ne']
    rw [hv,intervalIntegral.integral_same]
    simp [total]
  | cons q qs ih =>
    simp only [check, Bool.and_eq_true] at hc
    have hp := hc.1.1
    have hq := chain_valid hc.2
    obtain ⟨hlt,hgap,htoll⟩ := adj_spec hp hq hc.1.2
    obtain ⟨_,hap,he⟩ := valid_spec hp
    obtain ⟨_,haq,hf⟩ := valid_spec hq
    have hi : IntervalIntegrable g volume p.val q.val := by
      apply hint.mono_set
      rw [Set.uIcc_of_le hlt.le,Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc hap.1 haq.2
    have hj : IntervalIntegrable g volume q.val 1 := by
      apply hint.mono_set
      rw [Set.uIcc_of_le haq.2,Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc haq.1 le_rfl
    have hb := area_chord hap.1 hlt hgap he hf hi
      (fun x hx => h x (Set.Icc_subset_Icc hap.1 haq.2 hx))
    rw [← intervalIntegral.integral_add_adjacent_intervals hi hj, total, Nat.cast_add, add_div]
    exact add_le_add (hb.trans htoll) (ih q hc.2)

/-- Every integrable minorant, including the desired density times the
    18-point envelope, satisfies the fully checked integral estimate. -/
theorem E {g : ℝ → ℝ} (hint : IntervalIntegrable g volume 0 1)
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, g x ≤ env x/(1+3*x^2/2)) :
    (∫ x in (0:ℝ)..1, g x) ≤ 153930/1000000 := by
  have H := chain hint h first rest certificate.1
  have hf : first.val = 0 := by norm_num [first,Node.val]
  rw [hf,certificate.2.1] at H
  norm_num at H ⊢
  exact H

theorem env_measurable : Measurable env := by
  let F : ℕ → ℝ → ℝ :=
    fun j x => 1 - 2 * win (fun i => Int.fract (((i:ℝ)-j)*x))
  have hs : (range 18).Nonempty := ⟨0, mem_range.mpr (by decide)⟩
  have h : env = (range 18).sup' hs F := by
    ext x
    rw [Finset.sup'_apply]
    rfl
  rw [h]
  apply Finset.measurable_sup'
  intro j _
  dsimp only [F,win]
  fun_prop

theorem env_one (x : ℝ) : env x ≤ 1 := by
  apply (env_le x 1).mpr
  intro j _
  have h : 0 ≤ win (fun i => Int.fract (((i:ℝ)-j)*x)) :=
    sum_nonneg (fun i _ => mul_nonneg (wt_nonneg i) (Int.fract_nonneg _))
  linarith

noncomputable def integrand (x : ℝ) := env x / Real.sqrt ((1+x^2)^3)

theorem integrand_le (x : ℝ) : integrand x ≤ env x/(1+3*x^2/2) := by
  apply div_le_div_of_nonneg_left (env_nonneg x) (by positivity)
  rw [Real.le_sqrt (by positivity) (by positivity)]
  nlinarith [pow_nonneg (sq_nonneg x) 3, sq_nonneg (x^2)]

theorem integrand_nonneg (x : ℝ) : 0 ≤ integrand x :=
  div_nonneg (env_nonneg x) (Real.sqrt_nonneg _)

theorem integrand_int : IntervalIntegrable integrand volume 0 1 := by
  have h : Measurable integrand := by
    unfold integrand
    exact env_measurable.div (by fun_prop)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  have hi : IntegrableOn (fun _ => (1:ℝ)) (Set.Icc (0:ℝ) 1) volume :=
    integrableOn_const measure_Icc_lt_top.ne
  apply hi.integrable.mono' h.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (integrand_nonneg x)]
  refine (integrand_le x).trans ?_
  rw [div_le_iff₀ (by positivity),one_mul]
  nlinarith [env_one x]

theorem angle_integral : (∫ x in (0:ℝ)..1, integrand x) ≤ 153930/1000000 :=
  E integrand_int (fun x _ => integrand_le x)

end SF.Angles
