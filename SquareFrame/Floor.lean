import SquareFrame.Grid
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace SF
noncomputable section
open Real
def Weyl (x y : ℝ) := π * (x^2-y^2)/4
def D (x : ℝ) : ℝ := F ⌊x^2⌋₊
def defect (x : ℝ) := π*x^2/4 - D x

theorem p_under {x y : ℝ} (hy : 0 ≤ y) (h : y < x) :
    314159*(x^2-y^2) < 400000*Weyl x y := by
  have hπ : (314159:ℝ) < 100000*π := by linarith [Real.pi_gt_d6]
  unfold Weyl
  linarith only [mul_lt_mul_of_pos_right hπ (show 0 < x^2-y^2 by nlinarith)]

theorem middle_bound {x y N : ℝ} (ok : MidOK)
    (hy : 0 ≤ y) (h : y < x) (hr : 3*y ≤ 2*x)
    (hx : 21 ≤ x) (hu : x < 1000) (A : N ≤ D x - D y) :
    N < Weyl x y := by
  let n := ⌊x^2⌋₊
  let b := ⌊y^2⌋₊
  have hn : (n : ℝ) ≤ x^2 := Nat.floor_le (sq_nonneg x)
  have hb : (b : ℝ) ≤ y^2 := Nat.floor_le (sq_nonneg y)
  have hnx : x^2 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hby : y^2 < (b:ℝ)+1 := Nat.lt_floor_add_one _
  have nl : 441 ≤ n := Nat.le_floor (by push_cast; nlinarith [sq_nonneg (x-21)])
  have nu : n < 1000000 := by exact_mod_cast (show (n:ℝ) < 1000000 by nlinarith)
  have bj : 9*b ≤ 4*(n+1) := by
    have hsq := pow_le_pow_left₀ (show 0 ≤ 3*y by positivity) hr 2
    exact_mod_cast (show 9*(b:ℝ) ≤ 4*((n:ℝ)+1) by linarith)
  have u : 400000*(F n:ℝ)+314159*((b:ℝ)+1) ≤ 314159*(n:ℝ)+400000*(F b:ℝ) := by
    exact_mod_cast ok n b nl nu bj
  change N ≤ (F n:ℝ) - (F b:ℝ) at A
  linarith only [A, u, hn, hby, p_under hy h]

theorem low_area {n b : ℕ} {x y : ℝ} (hy : 0 ≤ y) (h : y < x) (hr : 3*y ≤ 2*x)
    (hn : (n:ℝ) ≤ x^2) (hb : y^2 < (b:ℝ)+1) (hbn : b<n) :
    (lowArea n (b+1) : ℝ) < 3600000 * Weyl x y := by
  have hsq := pow_le_pow_left₀ (show 0 ≤ 3*y by positivity) hr 2
  have ha := p_under hy h
  unfold lowArea
  rw [Nat.cast_mul, Nat.cast_max, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (show b+1 ≤ n by omega)]
  push_cast
  rcases le_total (9*((n:ℝ)-(b+1))) (5*(n:ℝ)) with ht|ht
  · rw [max_eq_right ht]; linarith
  · rw [max_eq_left ht]; linarith

/-- We check the squared inequality itself. No monotonicity of a square-root
difference or correctness of the algorithm for selecting d is needed. -/
theorem width_bound {x y : ℝ} {n d U : ℕ} (hy : 0 ≤ y) (h : y < x)
    (hn : (n:ℝ) ≤ x^2) (hm : 400000 * Weyl x y ≤ (U:ℝ))
    (hc : (10000*U+314159*d^2)^2 ≤ 40000*n*(314159*d)^2) :
    100*(x-y) ≤ d := by
  have hx : 0 < x := lt_of_le_of_lt hy h
  have cert : (10000*(U:ℝ)+314159*(d:ℝ)^2)^2 ≤ 40000*(n:ℝ)*(314159*(d:ℝ))^2 :=
    by exact_mod_cast hc
  have sq : (10000*(U:ℝ)+314159*(d:ℝ)^2)^2 ≤ (200*x*(314159*(d:ℝ)))^2 := by
    linarith only [cert, mul_le_mul_of_nonneg_right hn (sq_nonneg (314159*(d:ℝ)))]
  have unsq : 10000*(U:ℝ)+314159*(d:ℝ)^2 ≤ 200*x*(314159*(d:ℝ)) := by
    exact le_of_sq_le_sq sq (by positivity)
  by_contra! contra
  have prod : 0 < (100*(x-y)-d)*(100*(x+y)-d) :=
    mul_pos (by linarith) (by linarith)
  linarith only [prod, unsq, p_under hy h, hm]

def Exceptional (x y N : ℝ) : Prop :=
  20 ≤ x^2 → y^2 < 5 → Weyl x y ≤ 12 → N ≤ 11

def NarrowCut (x y N : ℝ) : Prop :=
  ∀ d b : ℕ, d ≤ 859 → 100*(x-y) ≤ d → y^2 < (b:ℝ)+1 →
    ∃ h g : ℕ, h < 10 ∧ g < 10 ∧ N ≤ (boxI (d^2) 40000 (b+1) h g : ℝ)

theorem low_bound {x y N : ℝ} (ok : lowTest = true) (hy : 0 ≤ y) (h : y < x)
    (hr : 3*y ≤ 2*x) (hx : x < 21) (A : N ≤ D x - D y)
    (B : NarrowCut x y N) (G : Exceptional x y N) :
    N < Weyl x y := by
  let n := ⌊x^2⌋₊
  let b := ⌊y^2⌋₊
  have hn : (n : ℝ) ≤ x^2 := Nat.floor_le (sq_nonneg x)
  have hb : y^2 < (b:ℝ)+1 := Nat.lt_floor_add_one _
  have small : n < 441 := by exact_mod_cast (show (n:ℝ) < 441 by nlinarith)
  change N ≤ (F n:ℝ) - (F b:ℝ) at A
  by_contra! contra
  have hpos : 0 < Weyl x y := by
    unfold Weyl
    have hxy : 0 < x^2-y^2 := by nlinarith
    positivity
  have hbn : b < n := by
    by_contra! e
    have v : (F n:ℝ) ≤ F b := by exact_mod_cast monoF e
    linarith
  have area := low_area hy h hr hn hb hbn
  have hm : 400000 * Weyl x y ≤ (mass n b:ℝ) := by
    unfold mass
    rw [Nat.cast_mul, Nat.cast_sub (monoF hbn.le)]
    push_cast
    linarith
  rcases low_sound ok small hbn with one | ⟨en,eb,em⟩ | ⟨⟨hd,cert⟩,c⟩
  · have d : 9*(mass n b:ℝ) ≤ lowArea n (b+1) := by exact_mod_cast one
    linarith
  · have en' : (n:ℝ) = 20 := by exact_mod_cast en
    have eb' : (b:ℝ) = 4 := by exact_mod_cast eb
    have em' : (mass n b : ℝ) = 4800000 := by exact_mod_cast em
    have g := G (by linarith) (by linarith) (by linarith)
    linarith [p_under hy h]
  · obtain ⟨i,j,hi,hj,Nle⟩ := B _ b hd (width_bound hy h hn hm cert) hb
    have pass : 3600000*(boxI (width n b^2) 40000 (b+1) i j:ℝ) ≤ lowArea n (b+1) :=
      by exact_mod_cast cells_sound c hi hj
    linarith only [pass,Nle,contra,area]

end
end SF
