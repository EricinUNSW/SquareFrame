import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The square frame in the plane with product Lebesgue measure.
The product metric on ℝ × ℝ is the maximum of the coordinate distances,
so its balls are axis-parallel squares. -/
noncomputable section
namespace SF
open MeasureTheory Metric

/-- A closed translated hole, relative to the open unit square. -/
def frame (r δ₁ δ₂ : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.1| < 1/2 ∧ |p.2| < 1/2 ∧ ¬ (|p.1-δ₁| ≤ r/2 ∧ |p.2-δ₂| ≤ r/2)}

def outerSquare : Set (ℝ × ℝ) := ball (0, 0) (1/2)

def closedHole (r δ₁ δ₂ : ℝ) : Set (ℝ × ℝ) := closedBall (δ₁, δ₂) (r/2)

theorem frame_eq_sdiff (r δ₁ δ₂ : ℝ) :
    frame r δ₁ δ₂ = outerSquare \ closedHole r δ₁ δ₂ := by
  ext p
  simp [frame, outerSquare, closedHole, Prod.dist_eq, Real.dist_eq, and_assoc]

theorem frame_open (r δ₁ δ₂ : ℝ) : IsOpen (frame r δ₁ δ₂) := by
  rw [frame_eq_sdiff]
  exact isOpen_ball.sdiff isClosed_closedBall

theorem hole_closed (r δ₁ δ₂ : ℝ) : IsClosed (closedHole r δ₁ δ₂) :=
  isClosed_closedBall

theorem hole_radius_bound {r δ₁ δ₂ : ℝ} {p : ℝ × ℝ}
    (h₁ : |δ₁| ≤ (1-r)/6) (h₂ : |δ₂| ≤ (1-r)/6)
    (hp : p ∈ closedHole r δ₁ δ₂) :
    dist p (0, 0) ≤ 1/2 - (1-r)/3 := by
  have hc : dist (δ₁, δ₂) (0, 0) ≤ (1-r)/6 := by
    simpa only [Prod.dist_eq, Real.dist_eq, sub_zero, max_le_iff] using And.intro h₁ h₂
  have hd : dist p (δ₁, δ₂) ≤ r/2 := hp
  linarith only [dist_triangle p (δ₁, δ₂) (0, 0), hc, hd]

theorem hole_subset_outer {r δ₁ δ₂ : ℝ} (hr1 : r < 1)
    (h₁ : |δ₁| ≤ (1-r)/6) (h₂ : |δ₂| ≤ (1-r)/6) :
    closedHole r δ₁ δ₂ ⊆ outerSquare := by
  intro p hp
  exact mem_ball.mpr ((hole_radius_bound h₁ h₂ hp).trans_lt (by linarith))

/-- The clearance bound holds for every point of the closed hole. -/
theorem hole_boundary_gap {r δ₁ δ₂ : ℝ} {p q : ℝ × ℝ}
    (h₁ : |δ₁| ≤ (1-r)/6) (h₂ : |δ₂| ≤ (1-r)/6)
    (hp : p ∈ closedHole r δ₁ δ₂) (hq : q ∈ frontier outerSquare) :
    (1-r)/3 ≤ dist p q := by
  rw [(show IsOpen outerSquare from isOpen_ball).frontier_eq] at hq
  have hd : 1/2 ≤ dist q (0, 0) := le_of_not_gt hq.2
  have ht := dist_triangle q p (0, 0)
  rw [dist_comm q p] at ht
  linarith only [hd, ht, hole_radius_bound h₁ h₂ hp]

/-- In particular the same lower bound holds for Euclidean distance. -/
theorem hole_euclidean_gap {r δ₁ δ₂ : ℝ} {p q : ℝ × ℝ}
    (h₁ : |δ₁| ≤ (1-r)/6) (h₂ : |δ₂| ≤ (1-r)/6)
    (hp : p ∈ closedHole r δ₁ δ₂) (hq : q ∈ frontier outerSquare) :
    (1-r)/3 ≤ Real.sqrt ((p.1-q.1)^2 + (p.2-q.2)^2) := by
  apply (hole_boundary_gap h₁ h₂ hp hq).trans
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
  constructor <;> apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  · rw [sq_abs, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [sq_abs, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact le_add_of_nonneg_left (sq_nonneg _)

theorem outerSquare_area : volume.real outerSquare = 1 := by
  rw [outerSquare, ← ball_prod_same, Measure.volume_eq_prod, measureReal_prod_prod,
    Real.volume_real_ball (by norm_num)]
  norm_num

theorem hole_area {r : ℝ} (hr : 0 < r) (δ₁ δ₂ : ℝ) :
    volume.real (closedHole r δ₁ δ₂) = r^2 := by
  have h : 0 ≤ r/2 := by linarith
  rw [closedHole, ← closedBall_prod_same, Measure.volume_eq_prod, measureReal_prod_prod,
    Real.volume_real_closedBall h, Real.volume_real_closedBall h]
  ring

theorem hole_ssubset_outer {r δ₁ δ₂ : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (h₁ : |δ₁| ≤ (1-r)/6) (h₂ : |δ₂| ≤ (1-r)/6) :
    closedHole r δ₁ δ₂ ⊂ outerSquare := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨hole_subset_outer hr1 h₁ h₂, ?_⟩
  intro heq
  have he := congrArg volume.real heq
  rw [hole_area hr, outerSquare_area] at he
  nlinarith

theorem frame_area {r δ₁ δ₂ : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (h₁ : |δ₁| ≤ (1-r)/6) (h₂ : |δ₂| ≤ (1-r)/6) :
    volume.real (frame r δ₁ δ₂) = 1-r^2 := by
  have hfin : volume outerSquare ≠ ⊤ := measure_ball_ne_top
  rw [frame_eq_sdiff, measureReal_sdiff (hole_subset_outer hr1 h₁ h₂)
    (hole_closed r δ₁ δ₂).measurableSet hfin,
    outerSquare_area, hole_area hr]

end SF
end
