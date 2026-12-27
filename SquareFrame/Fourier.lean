import SquareFrame.Trial
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
From countably infinite Hilbert bases and energy identities to the finite
trial maps. Each pair of mode indices is zero-based. Only the restrictions
of actual trial functions need to have finite energy.
-/
noncomputable section
namespace SF
open Real

abbrev FourierMode := Σ _ : ℕ, ℕ

def squareFreq (j : FourierMode) : ℝ :=
  (((j.1+1)^2 + (j.2+1)^2 : ℕ) : ℝ)

def mode24 : FourierMode := ⟨1,3⟩
def mode42 : FourierMode := ⟨3,1⟩

section Hilbert
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Parseval's identity in the real Hilbert space. -/
theorem fourier_mass (B : HilbertBasis FourierMode ℝ E) (t : E) :
    HasSum (fun j => (inner ℝ t (B j))^2) (‖t‖^2) := by
  have h := B.hasSum_inner_mul_inner t t
  simp_rw [real_inner_self_eq_norm_sq, real_inner_comm t, ← sq] at h
  exact h

def fourierCoord (B : HilbertBasis FourierMode ℝ E)
    {n : ℕ} {s : Finset FourierMode} (hs : s.card = n) : E →ₗ[ℝ] Amplitudes n :=
  let e : ↥s ≃ Fin n := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hs])
  { toFun := fun t j => inner ℝ t (B (e.symm j).val)
    map_add' := by intro a b; funext j; exact inner_add_left _ _ _
    map_smul' := by intro r a; funext j; exact real_inner_smul_left _ _ _ }

theorem fourierCoord_zero (B : HilbertBasis FourierMode ℝ E)
    {n : ℕ} {s : Finset FourierMode} (hs : s.card = n) {t : E}
    (ht : fourierCoord B hs t = 0) {j : FourierMode} (hj : j ∈ s) :
    inner ℝ t (B j) = 0 := by
  let e : ↥s ≃ Fin n := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hs])
  have h := congrFun ht (e ⟨j,hj⟩)
  change inner ℝ t (B (e.symm (e ⟨j,hj⟩)).val) = 0 at h
  rwa [e.symm_apply_apply] at h

/-- The weighted series identity is required only on the form domain.
A finite list containing every mode at or below threshold suffices. -/
theorem fourier_positive (B : HilbertBasis FourierMode ℝ E)
    {n : ℕ} {s : Finset FourierMode} (hs : s.card = n)
    {ω : FourierMode → ℝ} {a Q : ℝ}
    (cover : ∀ j, ω j ≤ a → j ∈ s) {t : E} (ht : t ≠ 0)
    (hlo : fourierCoord B hs t = 0)
    (energy : HasSum (fun j => ω j * (inner ℝ t (B j))^2) Q) :
    0 < Q - a * ‖t‖^2 := by
  have hm := fourier_mass B t
  obtain ⟨i,hi⟩ : ∃ i, inner ℝ t (B i) ≠ 0 := by
    by_contra! h
    have eq := hm.tsum_eq
    simp [h] at eq
    exact (pow_pos (norm_pos_iff.mpr ht) 2).ne eq
  have hdiff := energy.sub (hm.mul_left a)
  rw [← hdiff.tsum_eq]
  refine hdiff.summable.tsum_pos ?_ i ?_
  · intro j
    by_cases hj : ω j ≤ a
    · simp [fourierCoord_zero B hs hlo (cover j hj)]
    · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (le_of_not_ge hj) (sq_nonneg _))
  · have hj : a < ω i := lt_of_not_ge fun h => hi (fourierCoord_zero B hs hlo (cover i h))
    exact sub_pos.mpr (mul_lt_mul_of_pos_right hj (sq_pos_of_ne_zero hi))

theorem fourier_low : (pts 19).card = 11 := by
  rw [card_pts]
  decide +kernel

/-- The only two modes that must be charged at 20 instead of 25
after removing the first eleven modes are (2,4) and (4,2). -/
theorem fourier_gap (B : HilbertBasis FourierMode ℝ E)
    {t : E} {Q : ℝ} (hlo : fourierCoord B fourier_low t = 0)
    (energy : HasSum (fun j => squareFreq j * (inner ℝ t (B j))^2) Q) :
    let L := (inner ℝ t (B mode24))^2 + (inner ℝ t (B mode42))^2
    20*L + 25*(‖t‖^2-L) ≤ Q := by
  let c := fun j => (inner ℝ t (B j))^2
  have d := (hasSum_ite_eq mode24 (c mode24)).add (hasSum_ite_eq mode42 (c mode42))
  have gap := (energy.add (d.mul_left 5)).sub ((fourier_mass B t).mul_left 25)
  have h : 0 ≤ Q + 5*(c mode24+c mode42) - 25*‖t‖^2 := by
    apply gap.nonneg
    intro j
    change 0 ≤ squareFreq j * c j + 5*((if j = mode24 then c mode24 else 0) +
      (if j = mode42 then c mode42 else 0)) - 25*c j
    by_cases h₁ : j = mode24
    · subst j; norm_num [mode24,mode42,squareFreq]; linarith
    by_cases h₂ : j = mode42
    · subst j; norm_num [mode24,mode42,squareFreq]; linarith
    rw [if_neg h₁,if_neg h₂,add_zero,mul_zero,add_zero]
    obtain ⟨m,n⟩ := j
    rcases lt_or_ge ((m+1)^2+(n+1)^2) 20 with hlt|hge
    · have h0 := fourierCoord_zero B fourier_low hlo (mem_pts.mpr
        (show (m+1)^2+(n+1)^2 ≤ 19 by omega))
      simp [c,h0]
    rcases sfModeGap (Nat.succ_pos m) (Nat.succ_pos n) hge with ha|hb|hc
    · exact (h₁ (by rw [show m=1 by omega,show n=3 by omega]; rfl)).elim
    · exact (h₂ (by rw [show m=3 by omega,show n=1 by omega]; rfl)).elim
    · have hj : 25 ≤ squareFreq ⟨m,n⟩ := by unfold squareFreq; exact_mod_cast hc
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hj (sq_nonneg _))
  dsimp only [c] at h ⊢
  linarith only [h]

theorem fourier_pair (B : HilbertBasis FourierMode ℝ E) (a b : ℝ) :
    ‖a • B mode24 + b • B mode42‖^2 = a^2+b^2 := by
  have hn : mode24 ≠ mode42 := by decide
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    B.orthonormal.inner_eq_zero hn, norm_smul, norm_smul,
    B.orthonormal.norm_eq_one, B.orthonormal.norm_eq_one]
  simp

end Hilbert

/-- Exact low-mode ellipse, including threshold modes. -/
theorem fourier_ellipse {u v a b : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a/u)^2 + (b/v)^2 ≤ 1 ↔ a ≤ u ∧ b ≤ v/u * arc u a := by
  have aux (h : a ≤ u) : (a/u)^2 + (arc u a / u)^2 = 1 := by
    rw [div_pow, div_pow, arcSq ha h]
    field_simp
    ring
  have pos : 0 ≤ arc u a / u := by unfold arc; positivity
  have rel : b/v ≤ arc u a / u ↔ b ≤ v/u * arc u a := by
    rw [div_le_div_iff₀ hv hu, div_mul_eq_mul_div, le_div_iff₀ hu, mul_comm v]
  constructor
  · intro h
    have ha' : a ≤ u := by
      have : a/u ≤ 1 := le_of_sq_le_sq (by linarith [sq_nonneg (b/v)]) (by norm_num)
      simpa using (div_le_iff₀ hu).mp this
    exact ⟨ha', rel.mp (le_of_sq_le_sq (by linarith [aux ha']) pos)⟩
  · rintro ⟨h,h'⟩
    exact (add_le_add le_rfl (pow_le_pow_left₀ (by positivity) (rel.mpr h') 2)).trans_eq (aux h)

def cornerFreq (u v : ℝ) (j : FourierMode) : ℝ :=
  ((1/2+(j.1:ℝ))/u)^2 + ((1/2+(j.2:ℝ))/v)^2

def stripFreq (u y : ℝ) (j : FourierMode) : ℝ :=
  (((j.1:ℝ)+1)/u)^2 + ((j.2:ℝ)/y)^2

theorem fourier_corner {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∃ s : Finset FourierMode, s.card = trialCorner u v ∧
      ∀ j, cornerFreq u v j ≤ 1 ↔ j ∈ s := by
  refine ⟨(Finset.range ⌊u+1/2⌋₊).sigma
    (fun i => Finset.range ⌊v/u * arc u (1/2+i) + 1/2⌋₊), ?_, ?_⟩
  · simp [trialCorner,Finset.card_sigma]
  · rintro ⟨i,j⟩
    have hh (m : ℕ) (a : ℝ) : m < ⌊a+1/2⌋₊ ↔ (1/2:ℝ)+m ≤ a := by
      rw [Nat.lt_iff_add_one_le,Nat.le_floor_iff' (by omega)]
      push_cast
      constructor <;> intro h <;> linarith
    simp only [cornerFreq, Finset.mem_sigma, Finset.mem_range, hh]
    exact fourier_ellipse hu hv (by positivity) (by positivity)

theorem fourier_strip {u y : ℝ} (hu : 0 < u) (hy : 0 < y) :
    ∃ s : Finset FourierMode, s.card = trialStrip u y ∧
      ∀ j, stripFreq u y j ≤ 1 ↔ j ∈ s := by
  refine ⟨(Finset.range ⌊u⌋₊).sigma
    (fun i => Finset.range (1 + ⌊y/u * arc u (i+1)⌋₊)), ?_, ?_⟩
  · simp [trialStrip, Finset.card_sigma]
  · rintro ⟨i,j⟩
    have h : j < 1 + ⌊y/u * arc u (i+1)⌋₊ ↔ j ≤ ⌊y/u * arc u (i+1)⌋₊ := by omega
    simp only [stripFreq, Finset.mem_sigma, Finset.mem_range, h]
    rw [Nat.lt_iff_add_one_le, Nat.le_floor_iff hu.le, Nat.le_floor_iff (by unfold arc; positivity)]
    push_cast
    exact fourier_ellipse hu hy (by positivity) (by positivity)

def pieceFreq (u v w z y : ℝ) : Fin 8 → FourierMode → ℝ :=
  ![cornerFreq u w, cornerFreq u z, cornerFreq v w, cornerFreq v z,
    stripFreq u y, stripFreq v y, stripFreq w y, stripFreq z y]

theorem fourier_pieces {u v w z y : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hz : 0 < z) (hy : 0 < y) (i : Fin 8) :
    ∃ s : Finset FourierMode, s.card = trialPieces u v w z y i ∧
      ∀ j, pieceFreq u v w z y i j ≤ 1 ↔ j ∈ s := by
  fin_cases i
  · exact fourier_corner hu hw
  · exact fourier_corner hu hz
  · exact fourier_corner hv hw
  · exact fourier_corner hv hz
  · exact fourier_strip hu hy
  · exact fourier_strip hv hy
  · exact fourier_strip hw hy
  · exact fourier_strip hz hy

/-- Squared mass of a finite list of amplitudes. -/
def ampMass {ι : Type} [Fintype ι] (t : ι → ℝ) : ℝ := ∑ i, (t i)^2

theorem ampMass_pos {ι : Type} [Fintype ι] {t : ι → ℝ} (ht : t ≠ 0) :
    0 < ampMass t := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ht
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

theorem ampMass_nonneg {ι : Type} [Fintype ι] (t : ι → ℝ) :
    0 ≤ ampMass t :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

def ampEnergy {k : ℕ} (μ t : Amplitudes k) : ℝ := ∑ i, μ i * (t i)^2

def holeEnergy (y : ℝ) (t : HoleModes y) : ℝ :=
  ∑ i : ↥(pts ⌊y^2⌋₊), squareFreq i.val * (t i)^2

theorem amp_sub {k : ℕ} (μ t : Amplitudes k) (x : ℝ) :
    ampEnergy μ t - x^2 * ampMass t = trialQ μ x t := by
  simp [trialQ, ampEnergy, ampMass, Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]

theorem hole_sub (y : ℝ) (t : HoleModes y) :
    holeEnergy y t - y^2 * ampMass t = holeQ y t := by
  simp [holeQ, holeEnergy, squareFreq, ampMass, Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]

/-- The unit square contains the zero extensions of frame and hole jointly.
No frequency cutoff or spectral gap is part of the input. -/
def FourierOuter {k : ℕ} (μ : Amplitudes k) (x y δ₁ δ₂ : ℝ) : Prop :=
  ∃ (E : Type) (_n : NormedAddCommGroup E) (_i : InnerProductSpace ℝ E)
    (B : HilbertBasis FourierMode ℝ E)
    (J : Amplitudes k × HoleModes y →ₗ[ℝ] E),
    (∀ p, ‖J p‖^2 = ampMass p.1 + (y/x)^2 * ampMass p.2) ∧
    (∀ p, HasSum (fun j => squareFreq j * (inner ℝ (J p) (B j))^2)
        (ampEnergy μ p.1 + holeEnergy y p.2)) ∧
    (∀ ρ : ℝ, 0 < ρ → x^2*ρ^2 ≤ y^2 → ∃ mask : E →ₗ[ℝ] E,
      (∀ t w, inner ℝ (J (t,0)) (mask w) = 0) ∧
      (∀ w, inner ℝ w (mask w) = ‖mask w‖^2) ∧
      (∀ a b : ℝ, ‖mask (a • B mode24 + b • B mode42)‖^2 = sfMass ρ δ₁ δ₂ a b))

theorem fourier_outer {k : ℕ} {μ : Amplitudes k} {x y δ₁ δ₂ : ℝ}
    (hx : 0 < x) (hy : 0 < y) (h : FourierOuter μ x y δ₁ δ₂) :
    TrialFill μ x y ∧ TrialProjection μ x y δ₁ δ₂ := by
  obtain ⟨E, ng, ip, B, J, mass, energy, mask⟩ := h
  have hi : Function.Injective J := by
    intro p q h
    have h0 := mass (p-q)
    rw [map_sub,h,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at h0
    apply sub_eq_zero.mp
    apply Prod.ext
    · change (p-q).1 = 0
      by_contra bad
      exact (add_pos_of_pos_of_nonneg (ampMass_pos bad)
        (mul_nonneg (sq_nonneg _) (ampMass_nonneg (p-q).2))).ne h0
    · change (p-q).2 = 0
      by_contra bad
      exact (add_pos_of_nonneg_of_pos (ampMass_nonneg (p-q).1)
        (mul_pos (pow_pos (div_pos hy hx) 2) (ampMass_pos bad))).ne h0
  constructor
  · let q := fun p : Amplitudes k × HoleModes y => trialQ μ x p.1 + holeQ y p.2
    refine ⟨Amplitudes k × HoleModes y, inferInstance, inferInstance,
      LinearMap.id, (fourierCoord B (card_pts ⌊x^2⌋₊)).comp J, q,
      Function.injective_id, fun _ => rfl, ?_⟩
    intro p hp hlo
    have hpos := fourier_positive B (card_pts ⌊x^2⌋₊) (ω := squareFreq) (a := x^2)
      (fun _ hj => mem_pts.mpr (Nat.le_floor hj)) (fun h => hp (hi (h.trans J.map_zero.symm)))
      hlo (energy p)
    rw [mass] at hpos
    unfold q
    rw [← amp_sub, ← hole_sub]
    have hr : x^2 * (y / x)^2 = y^2 := by field_simp
    linarith only [hpos, congrArg (fun z => z * ampMass p.2) hr]
  · let e := J.comp (LinearMap.inl ℝ (Amplitudes k) (HoleModes y))
    refine ⟨E, ng, ip, e, (fourierCoord B fourier_low).comp e,
      B mode24, B mode42, ?_, fourier_pair B, ?_, mask⟩
    · intro p q hpq
      exact congrArg Prod.fst (hi (show J (p,0) = J (q,0) from hpq))
    · intro t ht
      have gap := fourier_gap B (t := J (t,0)) ht (energy (t,0))
      have hm : ‖J (t,0)‖^2 = ampMass t := by simp [mass,ampMass]
      have he : holeEnergy y 0 = 0 := by simp [holeEnergy]
      apply gap.trans
      change ampEnergy μ t + holeEnergy y 0 ≤ trialQ μ x t + x^2*‖J (t,0)‖^2
      rw [he,hm,← amp_sub]
      linarith

/-- On the dilated rectangles, the restrictions have total squared mass
x² times the original mass, while the total energy is unchanged. Each
local frequency is measured in units of π². -/
def FourierCut {k : ℕ} (μ : Amplitudes k) (x y u v w z : ℝ) : Prop :=
  ∃ (E : Fin 8 → Type) (_n : ∀ i, NormedAddCommGroup (E i))
    (_p : ∀ i, InnerProductSpace ℝ (E i))
    (B : ∀ i, HilbertBasis FourierMode ℝ (E i))
    (T : ∀ i, Amplitudes k →ₗ[ℝ] E i)
    (Q : Fin 8 → Amplitudes k → ℝ),
    (∀ t, ∑ i, ‖T i t‖^2 = x^2 * ampMass t) ∧
    (∀ t, ∑ i, Q i t = ampEnergy μ t) ∧
    (∀ i t, HasSum (fun j => pieceFreq u v w z y i j *
        (inner ℝ (T i t) (B i j))^2) (Q i t))

theorem fourier_cut {k : ℕ} {μ : Amplitudes k} {x y u v w z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (hw : 0 < w) (hz : 0 < z) (h : FourierCut μ x y u v w z) :
    TrialCut μ x y u v w z := by
  obtain ⟨E,ng,ip,B,T,Q,mass,total,energy⟩ := h
  choose s hs exactRows using fourier_pieces hu hv hw hz hy
  let q := fun i (t : (T i).range) =>
    (∑' j, pieceFreq u v w z y i j * (inner ℝ t.val (B i j))^2) - ‖t.val‖^2
  refine ⟨fun i => ↥(T i).range, fun _ => inferInstance, fun _ => inferInstance,
    fun i => (T i).rangeRestrict,
    fun i => (fourierCoord (B i) (hs i)).comp (T i).range.subtype, q,
    ?_, ?_, ?_, ?_⟩
  · intro i
    simp [q]
  · intro t
    have hq (i : Fin 8) : q i ((T i).rangeRestrict t) = Q i t - ‖T i t‖^2 :=
      congrArg (fun a => a - ‖T i t‖^2) (energy i t).tsum_eq
    simp only [hq,Finset.sum_sub_distrib,total,mass,amp_sub]
  · intro t ht
    by_contra! bad
    have hzero (i : Fin 8) : T i t = 0 := congrArg Subtype.val (bad i)
    have eq := mass t
    simp only [hzero,norm_zero,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero] at eq
    exact (mul_pos (pow_pos hx 2) (ampMass_pos ht)).ne eq
  · intro i t ht hlo
    have hne : t.val ≠ 0 := fun bad => ht (Subtype.ext bad)
    obtain ⟨a,ha⟩ := t.property
    have e := energy i a
    rw [ha] at e
    have pos := fourier_positive (B i) (hs i) (ω := pieceFreq u v w z y i)
      (a := 1) (fun j hj => (exactRows i j).mp hj) hne hlo e
    unfold q
    rw [e.tsum_eq]
    simpa only [one_mul] using pos

/-- Analytic data at a single threshold. All finite low-mode dimensions,
strict positivity on high frequencies and the 20-to-25 gap are derived. -/
def FourierTrial (k : ℕ) (x y δ₁ δ₂ u v w z : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < z ∧
  ∃ μ : Amplitudes k, (∀ i, μ i ≤ x^2) ∧ FourierOuter μ x y δ₁ δ₂ ∧
    FourierCut μ x y u v w z

theorem FourierTrial.toTrial {k : ℕ} {x y δ₁ δ₂ u v w z : ℝ}
    (h : FourierTrial k x y δ₁ δ₂ u v w z) : Trial k x y δ₁ δ₂ u v w z := by
  obtain ⟨hx,hy,hu,hv,hw,hz,μ,hμ,outer,cut⟩ := h
  obtain ⟨A,G⟩ := fourier_outer hx hy outer
  exact ⟨μ,hμ,A,fourier_cut hx hy hu hv hw hz cut,G⟩

end SF
end
