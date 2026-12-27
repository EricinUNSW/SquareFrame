import SquareFrame.Scalar
import SquareFrame.WindowMass
import SquareFrame.Slope
import SquareFrame.Curvature

/-! Disk discrepancy for every positive real radius. -/
noncomputable section
namespace SF
open Real MeasureTheory

theorem disk_estimate {t : ℝ} (ht : 0 < t) :
    (169/200)*t-37 ≤ defect t ∧ defect t ≤ (231/200)*t+95 := by
  apply high_arc ht
  intro h
  let k := ⌊t/√2⌋₊
  have hk : (k:ℝ) ≤ t/√2 := Nat.floor_le (by positivity)
  have hk' : 2*(k:ℝ)^2 ≤ t^2 := by
    have s := pow_le_pow_left₀ (Nat.cast_nonneg k) hk 2
    rw [div_pow,Real.sq_sqrt (by norm_num)] at s
    linarith
  have c := curvature_data ht h hk'
  obtain ⟨hI,hE⟩ := Angles.slope ht hk h
  obtain ⟨iS,m,expansion,coverage,mass⟩ :=
    window_mass h (fun i => arc t (i+1))
  exact ⟨{ μ := volume, u := arcSlope t, v := arcLine t,
           E := fun s => Angles.env (arcSlope t s), M := arcCurve t, m := m,
           iE := hI, iM := c.iM, iS := iS, slope := hE, curve := c.curve,
           positive := c.positive, phase := fun s _ => Angles.env_bound _,
           tangent := c.tangent, upper := c.upper, lower := c.lower,
           expansion := expansion, coverage := coverage, mass := mass }⟩

theorem discRange {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : DiskRange x y :=
  fun _ _ => ⟨(disk_estimate hx).1, (disk_estimate hy).2⟩

end SF
end
