import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals

/-
SquareFrame. High-frequency arithmetic of the 18-point window.
All inequalities are over the reals. No floating point or native_decide.
The integration and spectral steps are specified separately in High.md.
-/
namespace SF
open Finset
noncomputable section

def psi (x : ℝ) := 2 * Int.fract x - 1

theorem psi_bounds (x : ℝ) : -1 ≤ psi x ∧ psi x ≤ 1 := by
  unfold psi
  constructor <;> linarith [Int.fract_nonneg x, Int.fract_lt_one x]

theorem psi_jump {v w : ℝ} (h : w ≤ v) : psi v - psi w ≤ 2 * (v-w) := by
  have hf : (⌊w⌋ : ℝ) ≤ (⌊v⌋ : ℝ) := Int.cast_le.mpr (Int.floor_mono h)
  unfold psi
  linarith [Int.fract_add_floor w, Int.fract_add_floor v]

def wt (i : ℕ) : ℝ := (min (i+1) (18-i) : ℕ) / (90 : ℝ)
def win (f : ℕ → ℝ) : ℝ := ∑ i ∈ range 18, wt i * f i

theorem wt_nonneg (i : ℕ) : 0 ≤ wt i := by unfold wt; positivity

theorem wt_sum : ∑ i ∈ range 18, wt i = 1 := by
  norm_num [sum_range_succ, wt]

theorem win_const (r : ℝ) : win (fun _ => r) = r := by
  unfold win
  rw [← sum_mul, wt_sum, one_mul]

theorem win_mono {f g : ℕ → ℝ} (h : ∀ i ∈ range 18, f i ≤ g i) : win f ≤ win g :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (wt_nonneg i)

theorem win_add (f g : ℕ → ℝ) :
    win (fun i => f i + g i) = win f + win g := by
  simp only [win, mul_add, sum_add_distrib]

theorem win_sub (f g : ℕ → ℝ) :
    win (fun i => f i - g i) = win f - win g := by
  simp only [win, mul_sub, sum_sub_distrib]

theorem win_scale (r : ℝ) (f : ℕ → ℝ) :
    win (fun i => r * f i) = r * win f := by
  unfold win
  rw [mul_sum]
  exact sum_congr rfl (fun i _ => mul_left_comm _ _ _)

theorem win_rev (f : ℕ → ℝ) : win (fun i => f (17-i)) = win f := by
  unfold win
  refine Eq.trans (b := ∑ i ∈ range 18, wt (17-i) * f (17-i)) ?_
    (sum_range_reflect (fun i => wt i * f i) 18)
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have eq : wt i = wt (17-i) := by
    unfold wt
    rw [show 17-i+1 = 18-i by omega, show 18-(17-i) = i+1 by omega, min_comm]
  rw [eq]

/-- At slope u, an upper bound on 1 minus twice the average at *each*
    phase for which one of the samples is an integer. -/
def EndBound (u E : ℝ) : Prop :=
  ∀ j ∈ range 18, 1 - 2 * win (fun i => Int.fract (((i:ℝ)-j)*u)) ≤ E

/-- Translate a sample of smallest fractional part to an integer.
    No assumption of continuity at the jump is used. -/
theorem phase_min {u E : ℝ} (he : EndBound u E) (v : ℝ) :
    1 - 2 * win (fun i => Int.fract (v+i*u)) ≤ E := by
  let g : ℕ → ℝ := fun i => v+i*u
  obtain ⟨j,hj,hmin⟩ := exists_min_image (range 18) (fun i => Int.fract (g i))
    (by exact ⟨0, mem_range.mpr (by decide)⟩)
  have h : win (fun i => Int.fract (((i:ℝ)-j)*u)) ≤
      win (fun i => Int.fract (v+i*u)) := by
    apply win_mono
    intro i hi
    have h0 := Int.fract_nonneg (g j)
    have h1 := Int.fract_lt_one (g i)
    have hf : Int.fract (((i:ℝ)-j)*u) = Int.fract (g i) - Int.fract (g j) := by
      apply Int.fract_eq_iff.mpr
      refine ⟨sub_nonneg.mpr (hmin i hi), by linarith, ⌊g i⌋ - ⌊g j⌋, ?_⟩
      rw [Int.cast_sub]
      have h2 := Int.fract_add_floor (g i)
      have h3 := Int.fract_add_floor (g j)
      dsimp [g] at *
      linarith
    rw [hf]
    exact sub_le_self _ h0
  linarith only [he j hj,h]

theorem phase_min_neg {u E : ℝ} (he : EndBound u E) (v : ℝ) :
    1 - 2 * win (fun i => Int.fract (v-i*u)) ≤ E := by
  rw [← win_rev (fun i => Int.fract (v-i*u))]
  have h : win (fun i : ℕ => Int.fract (v-((17-i : ℕ):ℝ)*u)) =
      win (fun i => Int.fract ((v-17*u)+i*u)) := by
    unfold win
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    dsimp only
    rw [Nat.cast_sub (by omega : i ≤ 17)]
    norm_num
    ring_nf
    exact Or.inl trivial
  rw [h]
  exact phase_min he _

theorem phase_abs {u E : ℝ} (he : EndBound u E) (v : ℝ) :
    |win (fun i => psi (v-i*u))| ≤ E := by
  let f : ℕ → ℝ := fun i => Int.fract (v-i*u)
  let g : ℕ → ℝ := fun i => Int.fract (-v+i*u)
  have hs : win f + win g ≤ 1 := by
    rw [← win_add, ← win_const 1]
    apply win_mono
    intro i _
    have h := Int.fract_add_fract_le (v-i*u) (-v+i*u)
    rw [show v-i*u+(-v+i*u) = 0 by ring, Int.fract_zero, zero_add] at h
    exact h
  have h1 : 1-2*win f ≤ E := phase_min_neg he v
  have h2 : 1-2*win g ≤ E := phase_min he (-v)
  change |win (fun i => 2*f i-1)| ≤ E
  rw [win_sub (fun i => 2*f i) (fun _ => 1), win_const, win_scale 2 f]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem endBound_nonneg {u E : ℝ} (he : EndBound u E) : 0 ≤ E :=
  le_trans (abs_nonneg _) (phase_abs he 0)

/-- Exact residue bound at a rational slope. Variable m is any common lower
    bound on the 18 sums from the endpoint checker. -/
def residueSum (a b j : ℕ) : ℕ :=
  ∑ i ∈ range 18, min (i+1) (18-i) * ((i*a+18*b-j*a)%b)

theorem endpoint_sound {a b m : ℕ} (ha : a ≤ b) (hb : 0 < b)
    (hm : ∀ j ∈ range 18, m ≤ residueSum a b j) :
    EndBound ((a:ℝ)/b) ((↑(90*b-2*m : ℕ) : ℝ)/(90*b)) := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  intro j hj
  have hj' : j ≤ 18 := (mem_range.mp hj).le
  have le : j*a ≤ 18*b := Nat.mul_le_mul hj' ha
  have hr (i : ℕ) : Int.fract (((i:ℝ)-j)*((a:ℝ)/b)) =
      (↑((i*a+18*b-j*a)%b) : ℝ)/b := by
    rw [← Int.fract_div_natCast_eq_div_natCast_mod]
    rw [Nat.cast_sub (le.trans (Nat.le_add_left _ _))]
    push_cast
    have eq : ((i:ℝ)*a+18*b-j*a)/b = ((i:ℝ)-j)*((a:ℝ)/b)+(↑(18:ℤ) : ℝ) := by
      push_cast
      field_simp
      ring
    rw [eq,Int.fract_add_intCast]
  have hw : win (fun i => Int.fract (((i:ℝ)-j)*((a:ℝ)/b))) =
      (residueSum a b j : ℝ)/(90*b) := by
    unfold win residueSum
    rw [Nat.cast_sum, div_eq_mul_inv _ (90*(b:ℝ)), Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    dsimp only
    rw [hr, Nat.cast_mul]
    unfold wt
    ring
  rw [hw]
  have hex : 90*(b:ℝ) ≤ (↑(90*b-2*m : ℕ) : ℝ) + 2*m := by
    exact_mod_cast (show 90*b ≤ 90*b-2*m+2*m by omega)
  have hx : (m:ℝ) ≤ residueSum a b j := by exact_mod_cast hm j hj
  field_simp
  linarith

/-- The only slope discontinuities come from denominators 1 through 17. -/
def Gap (A B : ℝ) : Prop :=
  ∀ p q : ℤ, 0 < q → q ≤ 17 → A * q < p → (p:ℝ) < B * q → False

theorem farey_gap {a b c d : ℤ} (hb : 0 < b) (hd : 0 < d)
    (hdet : b*c-a*d = 1) (hden : 17 < b+d) :
    Gap ((a:ℝ)/b) ((c:ℝ)/d) := by
  intro p q _ hq hp hr
  have hbr : 0 < (b:ℝ) := by exact_mod_cast hb
  have hdr : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [div_mul_eq_mul_div, div_lt_iff₀ hbr] at hp
  rw [div_mul_eq_mul_div, lt_div_iff₀ hdr] at hr
  have hx : a*q < p*b := by exact_mod_cast hp
  have hy : p*d < c*q := by exact_mod_cast hr
  have ex : 1 ≤ p*b-a*q := by omega
  have ey : 1 ≤ c*q-p*d := by omega
  have t1 := mul_le_mul_of_nonneg_left ex hd.le
  have t2 := mul_le_mul_of_nonneg_left ey hb.le
  linarith only [hden,hq,t1,t2,congrArg (fun z => q*z) hdet]

theorem gap_order {A B : ℝ} (hab : A < B) (hg : Gap A B)
    {q p : ℤ} (_hql : -17 ≤ q) (hqu : q ≤ 17)
    (h : A*q < p) (k : (p:ℝ) < B*q) : False := by
  have hpos : 0 < (q:ℝ) := by
    by_contra! hh
    linarith only [h,k,mul_le_mul_of_nonpos_right hab.le hh]
  exact hg p q (by exact_mod_cast hpos) hqu h k

/-- For the fractional part, a jump at an endpoint can only lower its
    endpoint value. Hence chords using actual endpoints are safe. -/
theorem gap_chord {A B r : ℝ} (hab : A < B) (hg : Gap A B)
    (hr : 0 < r) (hr' : r < 1) {q : ℤ} (hl : -17 ≤ q) (hu : q ≤ 17) :
    (1-r) * Int.fract (q*A) + r * Int.fract (q*B) ≤
      Int.fract (q*((1-r)*A+r*B)) := by
  let u := (1-r)*A+r*B
  let p := ⌊(q:ℝ)*u⌋
  have hp : (p:ℝ) ≤ (q:ℝ)*u := Int.floor_le _
  have ha : (p:ℝ) ≤ (q:ℝ)*A := by
    by_contra! h
    have k : (p:ℝ) < B*q := by
      by_contra! h'
      dsimp [u] at hp
      linarith only [hp,mul_lt_mul_of_pos_left h (sub_pos.mpr hr'),mul_le_mul_of_nonneg_left h' hr.le]
    exact gap_order hab hg hl hu (by rw [mul_comm]; exact h) k
  have hb : (p:ℝ) ≤ (q:ℝ)*B := by
    by_contra! h
    have k : (p:ℝ) < A*q := by
      by_contra! h'
      dsimp [u] at hp
      linarith only [hp,mul_lt_mul_of_pos_left h hr,mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr hr'.le)]
    exact gap_order hab hg (q := -q) (p := -p) (by omega) (by omega)
      (by push_cast; linarith) (by push_cast; linarith)
  have ha' : Int.fract (q*A) ≤ (q:ℝ)*A-p := by
    have hh : (p:ℝ) ≤ (⌊(q:ℝ)*A⌋:ℝ) := Int.cast_le.mpr (Int.le_floor.mpr ha)
    linarith only [hh,Int.fract_add_floor (q*A)]
  have hb' : Int.fract (q*B) ≤ (q:ℝ)*B-p := by
    have hh : (p:ℝ) ≤ (⌊(q:ℝ)*B⌋:ℝ) := Int.cast_le.mpr (Int.le_floor.mpr hb)
    linarith only [hh,Int.fract_add_floor (q*B)]
  change _ ≤ Int.fract ((q:ℝ)*u)
  have key : Int.fract ((q:ℝ)*u) + p = (q:ℝ)*u := Int.fract_add_floor _
  dsimp [u] at key ⊢
  linarith only [key, mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr hr'.le),
    mul_le_mul_of_nonneg_left hb' hr.le]

theorem envelope_chord {A B r L R : ℝ} (hab : A < B) (hg : Gap A B)
    (hr : 0 < r) (hr' : r < 1) (hL : EndBound A L) (hR : EndBound B R) :
    EndBound ((1-r)*A+r*B) ((1-r)*L+r*R) := by
  intro j hj
  let F : ℝ → ℕ → ℝ := fun u i => Int.fract (((i:ℝ)-j)*u)
  have h : (1-r) * win (F A) + r * win (F B) ≤ win (F ((1-r)*A+r*B)) := by
    rw [← win_scale, ← win_scale, ← win_add]
    apply win_mono
    intro i hi
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have ht := gap_chord hab hg hr hr' (q := (i:ℤ)-j) (by omega) (by omega)
    push_cast at ht
    exact ht
  have l : 1-2*win (F A) ≤ L := hL j hj
  have b : 1-2*win (F B) ≤ R := hR j hj
  change 1-2*win (F _) ≤ _
  linarith only [h,mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hr'.le),
    mul_le_mul_of_nonneg_left b hr.le]

/-- The window centre relative to floor c - 8 is 8 + fract c. -/
theorem window_moment (z : ℝ) :
    win (fun i => ((i:ℝ)-z)^2) = 179/12 + (17/2-z)^2 := by
  have h1 : win (fun i => (i:ℝ)) = 17/2 := by
    norm_num [win, wt, sum_range_succ]
  have h2 : win (fun i => (i:ℝ)^2) = 523/6 := by
    norm_num [win, wt, sum_range_succ]
  have heq : (fun i : ℕ => ((i:ℝ)-z)^2) =
      (fun i : ℕ => (i:ℝ)^2 - (2*z)*(i:ℝ) + z^2) := by ext i; ring
  rw [heq, win_add (fun i => (i:ℝ)^2 - (2*z)*(i:ℝ)) (fun _ => z^2),
    win_const, win_sub (fun i => (i:ℝ)^2) (fun i => (2*z)*(i:ℝ)),
    win_scale (2*z) (fun i => (i:ℝ)), h1, h2]
  ring

theorem window_moment_bounds {z : ℝ} (hl : 8 ≤ z) (hr : z ≤ 9) :
    14 ≤ win (fun i => ((i:ℝ)-z)^2) ∧ win (fun i => ((i:ℝ)-z)^2) ≤ 16 := by
  rw [window_moment]
  constructor
  · linarith [sq_nonneg (17/2-z)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]

/-- H1, valid even when some of the samples are integers. Here v-i*u is
    the tangent value and z=c-floor(c)+8 is the centred sample location. -/
theorem window_lower {z v u E M : ℝ} {f : ℕ → ℝ}
    (hl : 8 ≤ z) (hr : z ≤ 9) (hm : 0 ≤ M) (he : EndBound u E)
    (ht : ∀ i ∈ range 18, f i ≤ v-i*u)
    (hc : ∀ i ∈ range 18, v-i*u-f i ≤ M*((i:ℝ)-z)^2/2) :
    -E-16*M ≤ win (fun i => psi (f i)) := by
  let d : ℕ → ℝ := fun i => ((i:ℝ)-z)^2
  have h : win (fun i => psi (v-i*u)) - win (fun i => psi (f i)) ≤ M * win d := by
    rw [← win_sub, ← win_scale]
    apply win_mono
    intro i hi
    dsimp [d]
    linarith only [psi_jump (ht i hi),hc i hi]
  have hu : win d ≤ 16 := (window_moment_bounds hl hr).2
  linarith only [h,(abs_le.mp (phase_abs he v)).1,mul_le_mul_of_nonneg_left hu hm]

theorem window_upper {z v u E M : ℝ} {f : ℕ → ℝ}
    (hl : 8 ≤ z) (hr : z ≤ 9) (hm : 0 ≤ M) (he : EndBound u E)
    (hmin : ∀ i ∈ range 18, M*((i:ℝ)-z)^2/4 ≤ v-i*u-f i)
    (hc : ∀ i ∈ range 18, v-i*u-f i ≤ M*((i:ℝ)-z)^2/2) :
    win (fun i => psi (f i)) ≤ E+74*M := by
  let d : ℕ → ℝ := fun i => ((i:ℝ)-z)^2
  let a := v-81*M/2
  have h : win (fun i => psi (f i)) - win (fun i => psi (a-i*u)) ≤ 81*M-(M/2)*win d := by
    rw [← win_sub, ← win_scale, ← win_const (81*M), ← win_sub]
    apply win_mono
    intro i hi
    have hi' : i < 18 := mem_range.mp hi
    have hi0 : 0 ≤ (i:ℝ) := by positivity
    have hi17 : (i:ℝ) ≤ 17 := by exact_mod_cast (by omega : i ≤ 17)
    have hs : ((i:ℝ)-z)^2 ≤ 81 := by
      have h1 : 0 ≤ 9-((i:ℝ)-z) := by linarith
      have h2 : 0 ≤ 9+((i:ℝ)-z) := by linarith
      nlinarith only [mul_nonneg h1 h2]
    have hg : a-i*u ≤ f i := by
      dsimp [a]
      linarith only [mul_le_mul_of_nonneg_left hs hm,hc i hi]
    have hj := psi_jump hg
    dsimp [a,d] at hj ⊢
    linarith only [hj,hmin i hi]
  have hu : 14 ≤ win d := (window_moment_bounds hl hr).1
  linarith only [h,(abs_le.mp (phase_abs he a)).2,mul_le_mul_of_nonneg_left hu hm]

/-- If mj is the integrated coefficient of the j-th sample, the remaining
    mass controls the entire error, without a sign hypothesis on the sample. -/
theorem missing_mass {k : ℕ} {m f : ℕ → ℝ}
    (hm : ∀ i ∈ range k, m i ≤ 1)
    (hmass : (∑ i ∈ range k, m i) = (k:ℝ)-18) :
    |(∑ i ∈ range k, psi (f i)) - ∑ i ∈ range k, m i * psi (f i)| ≤ 18 := by
  have h : (∑ i ∈ range k, (1-m i)) = 18 := by
    rw [sum_sub_distrib,hmass]
    simp
  rw [← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) (h ▸ ?_)
  apply sum_le_sum
  intro i hi
  rw [← one_sub_mul,abs_mul, abs_of_nonneg (sub_nonneg.mpr (hm i hi))]
  exact mul_le_of_le_one_right (sub_nonneg.mpr (hm i hi)) (abs_le.mpr (psi_bounds _))

def psum (k : ℕ) (f : ℕ → ℝ) : ℝ := ∑ i ∈ range k, psi (f i)
def floors (k : ℕ) (f : ℕ → ℝ) : ℝ := ∑ i ∈ range k, (⌊f i⌋ : ℝ)

/-- f i stands for sqrt(t²-(i+1)²). The total trapezoidal error is twice
    the error in integrating from zero to k, and tail is twice the integral
    of f(s)-s from k to t/sqrt 2. -/
theorem disk_remainder {k : ℕ} {f : ℕ → ℝ}
    {t area D trap err tail fk : ℝ}
    (htrap : trap = t/2 + (∑ i ∈ range k, f i) - fk/2)
    (harea : area = 2*trap + err - (k:ℝ)^2 + tail)
    (hcount : D = 2*floors k f - (k:ℝ)^2)
    (he : 0 ≤ err ∧ err ≤ 1)
    (ht : 0 ≤ tail ∧ tail ≤ 2)
    (hf : 0 ≤ fk-k ∧ fk-k ≤ 2) :
    |area-D-t-psum k f| ≤ 3 := by
  have hp : psum k f = 2 * (∑ i ∈ range k, f i) - 2 * floors k f - k := by
    have h : (k:ℝ) = ∑ _i ∈ range k, (1:ℝ) := by simp
    unfold psum floors
    rw [mul_sum, mul_sum, ← sum_sub_distrib, h, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold psi
    linarith [Int.fract_add_floor (f i)]
  apply abs_le.mpr
  constructor <;> linarith

theorem psum_bound (k : ℕ) (f : ℕ → ℝ) : |psum k f| ≤ (k:ℝ) := by
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ _i ∈ range k, (1:ℝ) := sum_le_sum fun _ _ => abs_le.mpr (psi_bounds _)
    _ = _ := by simp

/-- Last step of H. hWin packages the outcome of integrating the
    pointwise bounds. The two sides need different starting thresholds. -/
theorem high_from_windows {k : ℕ} {f : ℕ → ℝ} {t d : ℝ}
    (ht : 0 < t) (hk : 2*(k:ℝ)^2 ≤ t^2)
    (hd : |d-t-psum k f| ≤ 3)
    (hWin : 18 ≤ k → ∃ I A C : ℝ,
      |psum k f-I| ≤ 18 ∧ A ≤ (31/200)*t ∧ C ≤ 1 ∧
      -A-16*C ≤ I ∧ (128 ≤ t → I ≤ A+74*C)) :
    (169/200)*t-37 ≤ d ∧ d ≤ (231/200)*t+95 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hd
  obtain ⟨sl,su⟩ := abs_le.mp (psum_bound k f)
  by_cases h : 18 ≤ k
  · obtain ⟨I,A,C,hI,hA,hC,hlo,hhi⟩ := hWin h
    obtain ⟨hi1,hi2⟩ := abs_le.mp hI
    constructor
    · linarith only [hl,hi1,hA,hC,hlo]
    · by_cases h128 : 128 ≤ t
      · linarith only [hu,hi2,hA,hC,hhi h128]
      · have hk' : (k:ℝ) < 91 := by
          by_contra! h91
          nlinarith only [hk,ht,h128,h91]
        linarith only [ht,hu,su,hk']
  · have hk' : (k:ℝ) < 18 := by exact_mod_cast (not_le.mp h)
    constructor <;> linarith

open MeasureTheory
def sample (f : ℕ → ℝ) (c : ℝ) (i : ℕ) := f (⌊c⌋₊-9+i)
def traceWin (f : ℕ → ℝ) (c : ℝ) := win (fun i => psi (sample f c i))
def winSet (k : ℕ) : Set ℝ := Set.Icc 9 ((k:ℝ)-9)
def offset (c : ℝ) (i : ℕ) : ℝ := ((i:ℝ) - (8 + Int.fract c))^2

/-- Analytic input to the integrated window argument. In the application μ
    is Lebesgue measure. Its use is localised here to make the exact inputs
    (including the overlap and density bounds) explicit. -/
structure WindowData (k : ℕ) (t : ℝ) (f : ℕ → ℝ) where
  μ : Measure ℝ
  u : ℝ → ℝ
  v : ℝ → ℝ
  E : ℝ → ℝ
  M : ℝ → ℝ
  m : ℕ → ℝ
  iE : IntegrableOn E (winSet k) μ
  iM : IntegrableOn M (winSet k) μ
  iS : IntegrableOn (traceWin f) (winSet k) μ
  slope : (∫ c in winSet k, E c ∂μ) ≤ (31/200)*t
  curve : (∫ c in winSet k, M c ∂μ) ≤ 1
  positive : ∀ c ∈ winSet k, 0 ≤ M c
  phase : ∀ c ∈ winSet k, EndBound (u c) (E c)
  tangent : ∀ c ∈ winSet k, ∀ i ∈ range 18, sample f c i ≤ v c-i*u c
  upper : ∀ c ∈ winSet k, ∀ i ∈ range 18,
    v c-i*u c-sample f c i ≤ M c * offset c i / 2
  lower : 128 ≤ t → ∀ c ∈ winSet k, ∀ i ∈ range 18,
    M c * offset c i / 4 ≤ v c-i*u c-sample f c i
  expansion : (∫ c in winSet k, traceWin f c ∂μ) = ∑ i ∈ range k, m i * psi (f i)
  coverage : ∀ i ∈ range k, m i ≤ 1
  mass : (∑ i ∈ range k, m i) = (k:ℝ)-18

theorem high_from_geometry {k : ℕ} {f : ℕ → ℝ}
    {t area D trap err tail fk : ℝ}
    (ht : 0 < t) (hk : 2*(k:ℝ)^2 ≤ t^2)
    (htrap : trap = t/2 + (∑ i ∈ range k, f i) - fk/2)
    (harea : area = 2*trap + err - (k:ℝ)^2 + tail)
    (hcount : D = 2*floors k f - (k:ℝ)^2)
    (he : 0 ≤ err ∧ err ≤ 1)
    (htail : 0 ≤ tail ∧ tail ≤ 2)
    (hf : 0 ≤ fk-k ∧ fk-k ≤ 2)
    (hw : 18 ≤ k → WindowData k t f) :
    (169/200)*t-37 ≤ area-D ∧ area-D ≤ (231/200)*t+95 := by
  apply high_from_windows ht hk (disk_remainder htrap harea hcount he htail hf)
  intro h
  let w := hw h
  refine ⟨∫ c in winSet k, traceWin f c ∂w.μ, _, _, ?_, w.slope, w.curve, ?_, ?_⟩
  · rw [w.expansion]
    exact missing_mass w.coverage w.mass
  · have hm : IntegrableOn (fun c => -w.E c - 16*w.M c) (winSet k) w.μ :=
      w.iE.integrable.neg.sub (w.iM.integrable.const_mul 16)
    have hs : MeasurableSet (winSet k) := measurableSet_Icc
    have hv : ∀ c ∈ winSet k, -w.E c - 16*w.M c ≤ traceWin f c := by
      intro c hc
      apply window_lower (z := 8+Int.fract c) (v := w.v c) (u := w.u c)
        (f := sample f c) (by linarith [Int.fract_nonneg c]) (by linarith [Int.fract_lt_one c])
        (w.positive c hc) (w.phase c hc) (w.tangent c hc) (w.upper c hc)
    have hi := setIntegral_mono_on hm w.iS hs hv
    rw [integral_sub (f := fun c => -w.E c) w.iE.integrable.neg (w.iM.integrable.const_mul 16),
      integral_neg,integral_const_mul] at hi
    exact hi
  · intro h128
    have hm : IntegrableOn (fun c => w.E c + 74*w.M c) (winSet k) w.μ :=
      w.iE.integrable.add (w.iM.integrable.const_mul 74)
    have hs : MeasurableSet (winSet k) := measurableSet_Icc
    have hv : ∀ c ∈ winSet k, traceWin f c ≤ w.E c + 74*w.M c := by
      intro c hc
      apply window_upper (z := 8+Int.fract c) (v := w.v c) (u := w.u c)
        (f := sample f c) (by linarith [Int.fract_nonneg c]) (by linarith [Int.fract_lt_one c])
        (w.positive c hc) (w.phase c hc) (w.lower h128 c hc) (w.upper c hc)
    have hi := setIntegral_mono_on w.iS hm hs hv
    rw [integral_add w.iE.integrable (w.iM.integrable.const_mul 74),integral_const_mul] at hi
    exact hi

end
end SF
