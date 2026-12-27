import SquareFrame.Exception
import SquareFrame.Floor
import SquareFrame.Thin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-!
Trial data at one threshold. The analytic inputs are coordinate maps,
energy decompositions and support identities. Numbers of admissible modes
are fixed by the geometry, not arbitrary fields of the data.
-/
namespace SF
noncomputable section
open Real

abbrev Amplitudes (k : ℕ) := Fin k → ℝ
abbrev HoleModes (y : ℝ) := ↥(pts ⌊y^2⌋₊) → ℝ

/-- μᵢ = λᵢ / π². The basis for the frame is L²-normalized. -/
def trialQ {k : ℕ} (μ : Amplitudes k) (x : ℝ) (t : Amplitudes k) : ℝ :=
  ∑ i, (μ i - x^2) * (t i)^2

/-- The hole basis is pulled back from the unit square without rescaling
its amplitude. Energy is scale invariant in dimension two and mass picks
up a factor r². Thus its excess in units π² is (m²+n²−y²) times amplitude². -/
def holeQ (y : ℝ) (t : HoleModes y) : ℝ :=
  ∑ i : ↥(pts ⌊y^2⌋₊),
    (((((i.val.1+1)^2 + (i.val.2+1)^2 : ℕ) : ℝ)) - y^2) * (t i)^2

theorem trialQ_nonpos {k : ℕ} {μ : Amplitudes k} {x : ℝ} (h : ∀ i, μ i ≤ x^2)
    (t : Amplitudes k) : trialQ μ x t ≤ 0 := by
  exact Finset.sum_nonpos (fun i _ =>
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h i)) (sq_nonneg _))

theorem holeQ_nonpos (y : ℝ) (t : HoleModes y) : holeQ y t ≤ 0 := by
  apply Finset.sum_nonpos
  intro i _
  apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  apply sub_nonpos.mpr
  exact (Nat.cast_le.mpr (mem_pts.mp i.property)).trans (Nat.floor_le (sq_nonneg y))

def trialCorner (u v : ℝ) : ℕ :=
  ∑ i ∈ Finset.range ⌊u+1/2⌋₊, ⌊v/u * arc u (1/2+i) + 1/2⌋₊

def trialStrip (u y : ℝ) : ℕ :=
  ∑ i ∈ Finset.range ⌊u⌋₊, (1 + ⌊y/u * arc u (i+1)⌋₊)

def trialPieces (u v w z y : ℝ) : Fin 8 → ℕ :=
  ![trialCorner u w, trialCorner u z, trialCorner v w, trialCorner v z,
    trialStrip u y, trialStrip v y, trialStrip w y, trialStrip z y]

theorem trialPieces_total (u v w z y : ℝ) :
    ((∑ i, trialPieces u v w z y i : ℕ) : ℝ) =
      corners4 u v w z + strips4 u v w z y := by
  have hc (a b : ℝ) : (trialCorner a b : ℝ) = cornerRows a b := by
    simp [trialCorner, cornerRows]
  have hs (a b : ℝ) : (trialStrip a b : ℝ) = stripRows a b := by
    simp [trialStrip, stripRows]
  simp [trialPieces, Fin.sum_univ_succ, hc, hs, corners4, strips4]
  ring

/-- Fourier comparison data for zero extension of the frame and hole.
The final implication is the outer-square Fourier gap, with equality
frequencies retained among the low modes. -/
def TrialFill {k : ℕ} (μ : Amplitudes k) (x y : ℝ) : Prop :=
  ∃ (Q : Type) (_a : AddCommGroup Q) (_m : Module ℝ Q)
    (emb : Amplitudes k × HoleModes y →ₗ[ℝ] Q)
    (coeff : Q →ₗ[ℝ] Amplitudes (F ⌊x^2⌋₊)) (q : Q → ℝ),
    Function.Injective emb ∧
    (∀ p, q (emb p) = trialQ μ x p.1 + holeQ y p.2) ∧
    (∀ t ≠ 0, coeff t = 0 → 0 < q t)

theorem trial_fill {k : ℕ} {μ : Amplitudes k} {x y : ℝ} (hμ : ∀ i, μ i ≤ x^2)
    (h : TrialFill μ x y) : (k : ℝ) ≤ D x - D y := by
  obtain ⟨Q,ag,md,emb,coeff,q,hi,he,hg⟩ := h
  have hdim := fill_dim emb hi coeff (trialQ μ x) (holeQ y) q
    (trialQ_nonpos hμ) (holeQ_nonpos y) he hg
  simp only [Amplitudes, HoleModes, Module.finrank_pi, Fintype.card_fin,
    Fintype.card_coe, card_pts] at hdim
  apply le_sub_iff_add_le.mpr
  unfold D
  exact_mod_cast hdim

/-- Restriction to the eight pieces, with local excess energies in the same
units as the global trial form. T is jointly injective. -/
def TrialCut {k : ℕ} (μ : Amplitudes k) (x y u v w z : ℝ) : Prop :=
  ∃ (E : Fin 8 → Type) (_a : ∀ i, AddCommGroup (E i)) (_m : ∀ i, Module ℝ (E i))
    (T : ∀ i, Amplitudes k →ₗ[ℝ] E i)
    (c : ∀ i, E i →ₗ[ℝ] Amplitudes (trialPieces u v w z y i))
    (q : ∀ i, E i → ℝ),
    (∀ i, q i 0 = 0) ∧
    (∀ t, ∑ i, q i (T i t) = trialQ μ x t) ∧
    (∀ t ≠ 0, ∃ i, T i t ≠ 0) ∧
    (∀ i t, t ≠ 0 → c i t = 0 → 0 < q i t)

theorem trial_cut {k : ℕ} {μ : Amplitudes k} {x y u v w z : ℝ} (hμ : ∀ i, μ i ≤ x^2)
    (h : TrialCut μ x y u v w z) :
    (k : ℝ) ≤ corners4 u v w z + strips4 u v w z y := by
  obtain ⟨E,ag,md,T,c,q,hq,hv,hi,hg⟩ := h
  have hdim := cut_dim (trialPieces u v w z y) T c q hq
    (fun t => (hv t).trans_le (trialQ_nonpos hμ t)) hi hg
  simp only [Amplitudes, Module.finrank_pi, Fintype.card_fin] at hdim
  rw [← trialPieces_total]
  exact_mod_cast hdim

/-- The zero extension into L² and the two outer-square eigenvectors.
The operator mask selects the part inside a sub-square, not its complement.
No bound on the mass or Gram matrix is assumed. -/
def TrialProjection {k : ℕ} (μ : Amplitudes k) (x y δ₁ δ₂ : ℝ) : Prop :=
  ∃ (E : Type) (_n : NormedAddCommGroup E) (_i : InnerProductSpace ℝ E)
    (emb : Amplitudes k →ₗ[ℝ] E) (low : Amplitudes k →ₗ[ℝ] Amplitudes 11)
    (p q : E),
    Function.Injective emb ∧
    (∀ a b : ℝ, ‖a • p + b • q‖^2 = a^2 + b^2) ∧
    (∀ t, low t = 0 →
      let L := (inner ℝ (emb t) p)^2 + (inner ℝ (emb t) q)^2
      20*L + 25*(‖emb t‖^2-L) ≤ trialQ μ x t + x^2*‖emb t‖^2) ∧
    (∀ ρ : ℝ, 0 < ρ → x^2*ρ^2 ≤ y^2 → ∃ mask : E →ₗ[ℝ] E,
      (∀ t w, inner ℝ (emb t) (mask w) = 0) ∧
      (∀ w, inner ℝ w (mask w) = ‖mask w‖^2) ∧
      (∀ a b : ℝ, ‖mask (a • p + b • q)‖^2 = sfMass ρ δ₁ δ₂ a b))

theorem trial_exception {k : ℕ} {μ : Amplitudes k} {x y r δ₁ δ₂ : ℝ}
    (hr : 0 < r) (hy : y = r*x)
    (hδ₁ : |δ₁| ≤ (1-r)/6) (hδ₂ : |δ₂| ≤ (1-r)/6)
    (hμ : ∀ i, μ i ≤ x^2) (h : TrialProjection μ x y δ₁ δ₂) :
    Exceptional x y (k : ℝ) := by
  intro hs hinner hw
  have hid : x^2*r^2 = y^2 := by rw [hy]; ring
  have hi : x^2*r^2 < 5 := hid.trans_lt hinner
  have hf : π/4 * (x^2 - x^2*r^2) ≤ 12 := by
    rw [hid]
    unfold Weyl at hw
    linarith only [hw]
  obtain ⟨_,_,hl,_,hρ,_,_⟩ := exception_geometry hs hr hi hf
  have hpos : 0 < sfRadius (x^2) := by linarith
  have hsmall : x^2 * sfRadius (x^2)^2 ≤ y^2 := by
    rw [← hid]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le hρ.le 2) (sq_nonneg _)
  obtain ⟨E,ne,ip,emb,low,p,q,hemb,hn,hgap,hm⟩ := h
  obtain ⟨mask,hzero,hmass,hG⟩ := hm _ hpos hsmall
  have hdim : Module.finrank ℝ (Amplitudes k) ≤ 11 := by
    apply exception_dim hs hr hi hf hδ₁ hδ₂ emb hemb low
    intro t ht
    let a := inner ℝ (emb t) p
    let b := inner ℝ (emb t) q
    let w := a • p + b • q
    refine ⟨a,b,w - mask w,?_,?_,?_⟩
    · exact (hgap t ht).trans (add_le_of_nonpos_left (trialQ_nonpos hμ t))
    · rw [inner_sub_right, hzero, sub_zero]
      unfold w
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      unfold a b
      ring
    · rw [norm_sub_sq_real, hmass]
      unfold w
      rw [hn, hG]
      ring
  simp only [Amplitudes, Module.finrank_pi, Fintype.card_fin] at hdim
  exact_mod_cast hdim

/-- Raw variational input on k amplitudes of the frame. Threshold is π²x²,
and u,v,w,z are the four scaled wall thicknesses. -/
def Trial (k : ℕ) (x y δ₁ δ₂ u v w z : ℝ) : Prop :=
  ∃ μ : Amplitudes k, (∀ i, μ i ≤ x^2) ∧ TrialFill μ x y ∧
    TrialCut μ x y u v w z ∧ TrialProjection μ x y δ₁ δ₂

theorem trial_bounds {k : ℕ} {x y r δ₁ δ₂ u v w z : ℝ}
    (hr : 0 < r) (hy : y = r*x)
    (hδ₁ : |δ₁| ≤ (1-r)/6) (hδ₂ : |δ₂| ≤ (1-r)/6)
    (T : Trial k x y δ₁ δ₂ u v w z) :
    (k:ℝ) ≤ D x - D y ∧
    (k:ℝ) ≤ corners4 u v w z + strips4 u v w z y ∧
    Exceptional x y (k:ℝ) := by
  obtain ⟨μ,hμ,hA,hB,hG⟩ := T
  exact ⟨trial_fill hμ hA, trial_cut hμ hB, trial_exception hr hy hδ₁ hδ₂ hμ hG⟩

end
end SF
