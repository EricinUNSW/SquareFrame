import SquareFrame.Fourier

/-!
A weak eigenvalue equation in a complete form space gives an energy
expansion. H has the inner product "L² + scaled Dirichlet form".
The inclusion into E is assumed linear and injective. Its contraction
bound follows from the energy identity.
-/
noncomputable section
namespace SF
open Real
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : HilbertBasis FourierMode ℝ E} {ω : FourierMode → ℝ}

section FormSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : H →ₗ[ℝ] E} {b : FourierMode → H}

/-- The eigenmodes, normalized in the stronger form norm, constitute
a Hilbert basis of H. Its coefficients are the original coefficients
multiplied by the square root of the shifted eigenvalue. -/
theorem weak_form_basis (hω : ∀ j, 0 ≤ ω j) (hi : Function.Injective ι)
    (hb : ∀ j, ι (b j) = B j)
    (hw : ∀ v j, inner ℝ v (b j) = (1 + ω j) * inner ℝ (ι v) (B j)) :
    ∃ C : HilbertBasis FourierMode ℝ H, ∀ v j,
      inner ℝ v (C j) = √(1 + ω j) * inner ℝ (ι v) (B j) := by
  let d := fun j => (√(1 + ω j))⁻¹ • b j
  have hp (j : FourierMode) : 0 < 1 + ω j := add_pos_of_pos_of_nonneg one_pos (hω j)
  have hs (j : FourierMode) : √(1 + ω j) ≠ 0 := sqrt_ne_zero'.mpr (hp j)
  have cd (v : H) (j : FourierMode) :
      inner ℝ v (d j) = √(1 + ω j) * inner ℝ (ι v) (B j) := by
    unfold d
    rw [real_inner_smul_right, hw, ← mul_assoc]
    have h : (√(1 + ω j))⁻¹ * (1 + ω j) = √(1 + ω j) := by
      calc
        _ = (√(1 + ω j))⁻¹ * (√(1 + ω j) * √(1 + ω j)) := by
          rw [← sq, sq_sqrt (hp j).le]
        _ = _ := inv_mul_cancel_left₀ (hs j) _
    rw [h]
  have hd : Orthonormal ℝ d := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [cd]
    unfold d
    rw [map_smul,hb,real_inner_smul_left,orthonormal_iff_ite.mp B.orthonormal i j]
    split
    · rename_i h
      subst i
      rw [mul_one, mul_inv_cancel₀ (hs j)]
    · simp
  have hspan : (Submodule.span ℝ (Set.range d))ᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    have hzero (j : FourierMode) : inner ℝ (ι v) (B j) = 0 := by
      have h : inner ℝ v (d j) = 0 :=
        Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (s := Set.range d) ⟨j,rfl⟩) hv
      rw [cd] at h
      exact (mul_eq_zero.mp h).resolve_left (hs j)
    apply hi
    rw [map_zero]
    by_contra h
    have e := (fourier_mass B (ι v)).tsum_eq
    simp [hzero] at e
    exact (pow_pos (norm_pos_iff.mpr h) 2).ne e
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot hd hspan, ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact cd

/-- Subtract the mass Parseval identity from the form Parseval identity. -/
theorem weak_form_energy (hω : ∀ j, 0 ≤ ω j) (hi : Function.Injective ι)
    (hb : ∀ j, ι (b j) = B j)
    (hw : ∀ v j, inner ℝ v (b j) = (1 + ω j) * inner ℝ (ι v) (B j)) (v : H) :
    HasSum (fun j => ω j * (inner ℝ (ι v) (B j))^2) (‖v‖^2 - ‖ι v‖^2) := by
  obtain ⟨C, hc⟩ := weak_form_basis hω hi hb hw
  apply ((fourier_mass C v).sub (fourier_mass B (ι v))).congr_fun
  intro j
  rw [hc, mul_pow, sq_sqrt (add_nonneg zero_le_one (hω j))]
  ring

theorem weak_form_contraction (hω : ∀ j, 0 ≤ ω j) (hi : Function.Injective ι)
    (hb : ∀ j, ι (b j) = B j)
    (hw : ∀ v j, inner ℝ v (b j) = (1 + ω j) * inner ℝ (ι v) (B j)) (v : H) :
    ‖ι v‖ ≤ ‖v‖ := by
  have he := weak_form_energy hω hi hb hw v
  exact le_of_sq_le_sq (sub_nonneg.mp (he.nonneg fun j => mul_nonneg (hω j) (sq_nonneg _)))
    (norm_nonneg _)

end FormSpace

/-- A vector f in the form domain, together with its energy Q.
No infinite-sum or high-frequency assertion is assumed. -/
def FormExpansion (B : HilbertBasis FourierMode ℝ E) (ω : FourierMode → ℝ)
    (f : E) (Q : ℝ) : Prop :=
  (∀ j, 0 ≤ ω j) ∧
    ∃ (H : Type) (_n : NormedAddCommGroup H) (_i : InnerProductSpace ℝ H)
      (_c : CompleteSpace H) (ι : H →ₗ[ℝ] E) (b : FourierMode → H) (v : H),
      Function.Injective ι ∧ (∀ j, ι (b j) = B j) ∧
      (∀ w j, inner ℝ w (b j) = (1 + ω j) * inner ℝ (ι w) (B j)) ∧
      ι v = f ∧ ‖v‖^2 = Q + ‖f‖^2

theorem FormExpansion.energy {f : E} {Q : ℝ} (h : FormExpansion B ω f Q) :
    HasSum (fun j => ω j * (inner ℝ f (B j))^2) Q := by
  obtain ⟨hω,H,ng,ip,cs,ι,b,v,hi,hb,hw,hf,hQ⟩ := h
  have he := weak_form_energy hω hi hb hw v
  rwa [hf,hQ,add_sub_cancel_right] at he

end SF
end
