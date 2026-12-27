import SquareFrame.High
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
Lebesgue mass of the moving window. Index j in the Lean array represents
the j+1-th positive mode. On [9+l,10+l) the sample indices are l+i.
-/

namespace SF
noncomputable section
open MeasureTheory Finset

private def rowWin (f : ℕ → ℝ) (l : ℕ) : ℝ := win (fun i => psi (f (l+i)))

theorem window_row (f : ℕ → ℝ) (l : ℕ) :
    IntegrableOn (traceWin f) (Set.Ico (9+(l:ℝ)) (9+l+1)) volume ∧
    (∫ c in Set.Ico (9+(l:ℝ)) (9+l+1), traceWin f c ∂volume) =
      win (fun i => psi (f (l+i))) := by
  have hs : Set.EqOn (traceWin f) (fun _ => rowWin f l)
      (Set.Ico (9+(l:ℝ)) (9+l+1)) := by
    intro c hc
    have hp : 0 ≤ 9+(l:ℝ) := by positivity
    have he : ⌊c⌋₊ = 9+l := by
      rw [Nat.floor_eq_iff (hp.trans hc.1)]
      push_cast
      exact hc
    simp only [traceWin, sample, he, Nat.add_sub_cancel_left, rowWin]
  constructor
  · have hf : IntegrableOn (fun _ : ℝ => rowWin f l)
        (Set.Ico (9+(l:ℝ)) (9+l+1)) volume :=
      integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    exact hf.congr_fun hs.symm measurableSet_Ico
  · rw [setIntegral_congr_fun measurableSet_Ico hs, setIntegral_const, Real.volume_real_Ico]
    norm_num [rowWin]

theorem window_rows (f : ℕ → ℝ) (n : ℕ) :
    IntegrableOn (traceWin f) (Set.Ico 9 (9+(n:ℝ))) volume ∧
    (∫ c in Set.Ico 9 (9+(n:ℝ)), traceWin f c ∂volume) =
      ∑ l ∈ range n, win (fun i => psi (f (l+i))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, sum_range_succ,
      ← Set.Ico_union_Ico_eq_Ico (show (9:ℝ) ≤ 9+n by simp) (by linarith : 9+(n:ℝ) ≤ 9+n+1)]
    have hd : Disjoint (Set.Ico (9:ℝ) (9+n)) (Set.Ico (9+(n:ℝ)) (9+n+1)) := by
      exact Set.disjoint_left.mpr (fun _ ha hb => ha.2.not_ge hb.1)
    obtain ⟨h1,h2⟩ := window_row f n
    refine ⟨integrableOn_union.mpr ⟨ih.1,h1⟩,?_⟩
    rw [setIntegral_union hd measurableSet_Ico ih.1 h1, ih.2, h2]

/-- A single center l and slot i contribute to the sample j=l+i. -/
def winMass (n j : ℕ) : ℝ :=
  ∑ i ∈ range 18, ∑ l ∈ range n, if l+i = j then wt i else 0

theorem winMass_le (n j : ℕ) : winMass n j ≤ 1 := by
  rw [← wt_sum]
  refine sum_le_sum (fun i _ => ?_)
  by_cases h : j-i ∈ range n
  · rw [sum_eq_single_of_mem (j-i) h]
    · split
      · exact le_rfl
      · exact wt_nonneg _
    · intro l _ hl
      exact if_neg (by omega)
  · rw [sum_eq_zero]
    · exact wt_nonneg _
    · intro l hl
      have hne : l + i ≠ j := by
        intro he
        apply h
        rw [show j-i = l by omega]
        exact hl
      exact if_neg hne

theorem winMass_apply {n k : ℕ} (h : n+18 ≤ k) (g : ℕ → ℝ) :
    (∑ j ∈ range k, winMass n j * g j) =
    ∑ l ∈ range n, win (fun i => g (l+i)) := by
  simp only [winMass, sum_mul, ite_mul, zero_mul,win]
  rw [sum_comm, sum_comm (s := range n) (t := range 18)]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  apply sum_congr rfl
  intro l hl
  have hle : l+i ∈ range k := mem_range.mpr (by
    have hu := mem_range.mp hi
    have hv := mem_range.mp hl
    omega)
  rw [sum_ite_eq, if_pos hle]

theorem window_mass {k : ℕ} (hk : 18 ≤ k) (f : ℕ → ℝ) :
    IntegrableOn (traceWin f) (winSet k) volume ∧
    ∃ m : ℕ → ℝ,
      (∫ c in winSet k, traceWin f c ∂volume) =
        ∑ i ∈ Finset.range k, m i * psi (f i) ∧
      (∀ i ∈ Finset.range k, m i ≤ 1) ∧
      (∑ i ∈ Finset.range k, m i) = (k:ℝ)-18 := by
  let n := k-18
  have hk' : n+18 ≤ k := by omega
  have hn : (n:ℝ) = k-18 := by simp [n, Nat.cast_sub hk]
  have htop : (k:ℝ)-9 = 9+n := by linarith
  unfold winSet
  rw [htop]
  obtain ⟨hi,hs⟩ := window_rows f n
  refine ⟨?_,winMass n,?_,fun i _ => winMass_le n i,?_⟩
  · unfold IntegrableOn
    rw [← restrict_Ico_eq_restrict_Icc]
    exact hi
  · rw [integral_Icc_eq_integral_Ico,hs]
    exact (winMass_apply hk' (fun i => psi (f i))).symm
  · have hmass := winMass_apply hk' (fun _ => 1)
    simpa only [mul_one,win_const, sum_const,card_range,nsmul_eq_mul,hn] using hmass

end
end SF
