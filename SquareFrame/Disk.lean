import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.Linarith

/-! The row count and a certified block scan with a moving inner radius.
All statements in this file are proved without a compiled decision procedure. -/
namespace SF

def F (n : ℕ) : ℕ := ∑ i ∈ Finset.range n.sqrt, (n - (i+1)^2).sqrt

def pts (n : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range n.sqrt).sigma fun i ↦ Finset.range (n - (i+1)^2).sqrt

theorem mem_pts {i j n : ℕ} : (⟨i,j⟩ : Σ _ : ℕ, ℕ) ∈ pts n ↔
    (i+1)^2 + (j+1)^2 ≤ n := by
  simp only [pts, Finset.mem_sigma, Finset.mem_range, Nat.lt_iff_add_one_le, Nat.le_sqrt']
  omega

theorem card_pts (n : ℕ) : (pts n).card = F n := by
  simp [pts, Finset.card_sigma, F]

theorem monoF : Monotone F := by
  intro n m h
  rw [← card_pts, ← card_pts]
  apply Finset.card_le_card
  rintro ⟨i,j⟩ hij
  exact mem_pts.mpr ((mem_pts.mp hij).trans h)

theorem Fzero : F 0 = 0 := by simp [F]

/-- The quotient test used for scaled strip counts. -/
theorem sqrtQuot {a b k : ℕ} (hb : 0 < b) :
    Nat.sqrt (a / b) = k ↔ k^2*b ≤ a ∧ a < (k+1)^2*b := by
  rw [eq_comm, Nat.eq_sqrt', Nat.le_div_iff_mul_le hb, Nat.div_lt_iff_lt_mul hb]

def stepEnd (lo : ℕ) := min 1000000 (lo + max 1 ((lo.sqrt - 45) / 5))

def update (lo hi peak : ℕ) :=
  let first := 4*lo/9 + 1
  let last := 4*hi/9
  if first ≤ last then max peak (314159*(last+1) - 400000*F first) else peak

def walk : ℕ → ℕ → ℕ → Bool
  | 0, lo, _ => decide (1000000 ≤ lo)
  | s+1, lo, peak =>
    if 1000000 ≤ lo then true else
      let hi := stepEnd lo
      let peak' := update lo hi peak
      if 441 < hi ∧ 314159 * lo < 400000*F (hi-1) + peak' then false
      else walk s hi peak'

def Peak (lo peak : ℕ) : Prop :=
  ∀ j : ℕ, j ≤ 4*lo/9 → 314159*(j+1) ≤ peak + 400000*F j

theorem update_good {lo hi peak : ℕ} (h : Peak lo peak) :
    Peak hi (update lo hi peak) := by
  intro j hj
  by_cases h0 : j ≤ 4*lo/9
  · have u := h j h0
    unfold update
    dsimp only
    split <;> omega
  · have hh : 4*lo/9+1 ≤ 4*hi/9 := by omega
    have u := monoF (show 4*lo/9+1 ≤ j by omega)
    simp only [update, if_pos hh]
    omega

theorem walk_sound {s lo peak : ℕ} (ok : walk s lo peak = true) (h : Peak lo peak)
    {n j : ℕ} (hl : lo ≤ n) (hn : 441 ≤ n) (hu : n < 1000000) (hj : 9*j ≤ 4*(n+1)) :
    400000 * F n + 314159 * (j+1) ≤ 314159 * n + 400000 * F j := by
  induction s generalizing lo peak with
  | zero => simp only [walk, decide_eq_true_eq] at ok; exact (hu.not_ge (ok.trans hl)).elim
  | succ s ih =>
    rw [walk, if_neg (show ¬1000000 ≤ lo by omega)] at ok
    dsimp only at ok
    split at ok
    · contradiction
    rename_i bound
    have h' := update_good (hi:=stepEnd lo) h
    rcases lt_or_ge n (stepEnd lo) with lt | ge
    · have inb := h' j (by omega)
      have fn := monoF (show n ≤ stepEnd lo - 1 by omega)
      have hge : 400000*F (stepEnd lo-1) + update lo (stepEnd lo) peak ≤ 314159 * lo := le_of_not_gt (fun bad ↦ bound ⟨by omega,bad⟩)
      linarith only [hl, hge, inb, fn]
    · exact ih ok h' ge

def MidOK : Prop := ∀ n j : ℕ, 441 ≤ n → n < 1000000 → 9*j ≤ 4*(n+1) →
    400000 * F n + 314159 * (j+1) ≤ 314159 * n + 400000 * F j

theorem mid_of_check (h : walk 15000 0 314159 = true) : MidOK := by
  intro n j hn hu hj
  exact walk_sound h (by intro i hi; omega) (Nat.zero_le n) hn hu hj

end SF
