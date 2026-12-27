import SquareFrame.Form
import SquareFrame.Spectrum
import SquareFrame.Estimates

/-! Weak form input for rectangles. The form expansion asks for lifted
basis vectors and a weak eigenvector equation in the graph inner product.
It makes no assumption on convergence of the energy series. -/
noncomputable section
namespace SF
open Real

def WeakOuter {k : ℕ} (μ : Amplitudes k) (x y δ₁ δ₂ : ℝ) : Prop :=
  ∃ (E : Type) (_n : NormedAddCommGroup E) (_i : InnerProductSpace ℝ E)
    (B : HilbertBasis FourierMode ℝ E)
    (J : Amplitudes k × HoleModes y →ₗ[ℝ] E),
    (∀ p, ‖J p‖^2 = ampMass p.1 + (y/x)^2 * ampMass p.2) ∧
    (∀ p, FormExpansion B squareFreq (J p)
        (ampEnergy μ p.1 + holeEnergy y p.2)) ∧
    (∀ ρ : ℝ, 0 < ρ → x^2*ρ^2 ≤ y^2 → ∃ mask : E →ₗ[ℝ] E,
      (∀ t w, inner ℝ (J (t,0)) (mask w) = 0) ∧
      (∀ w, inner ℝ w (mask w) = ‖mask w‖^2) ∧
      (∀ a b : ℝ, ‖mask (a • B mode24 + b • B mode42)‖^2 = sfMass ρ δ₁ δ₂ a b))

def WeakCut {k : ℕ} (μ : Amplitudes k) (x y u v w z : ℝ) : Prop :=
  ∃ (E : Fin 8 → Type) (_n : ∀ i, NormedAddCommGroup (E i))
    (_p : ∀ i, InnerProductSpace ℝ (E i))
    (B : ∀ i, HilbertBasis FourierMode ℝ (E i))
    (T : ∀ i, Amplitudes k →ₗ[ℝ] E i)
    (Q : Fin 8 → Amplitudes k → ℝ),
    (∀ t, ∑ i, ‖T i t‖^2 = x^2 * ampMass t) ∧
    (∀ t, ∑ i, Q i t = ampEnergy μ t) ∧
    (∀ i t, FormExpansion (B i) (pieceFreq u v w z y i) (T i t) (Q i t))

theorem WeakOuter.fourier {k : ℕ} {μ : Amplitudes k} {x y δ₁ δ₂ : ℝ}
    (h : WeakOuter μ x y δ₁ δ₂) : FourierOuter μ x y δ₁ δ₂ := by
  obtain ⟨E,n,i,B,J,mass,form,mask⟩ := h
  exact ⟨E,n,i,B,J,mass,fun p => (form p).energy,mask⟩

theorem WeakCut.fourier {k : ℕ} {μ : Amplitudes k} {x y u v w z : ℝ}
    (h : WeakCut μ x y u v w z) : FourierCut μ x y u v w z := by
  obtain ⟨E,n,p,B,T,Q,mass,total,form⟩ := h
  exact ⟨E,n,p,B,T,Q,mass,total,fun i t => (form i t).energy⟩

def WeakData {k : ℕ} (μ : Amplitudes k) (r δ₁ δ₂ x : ℝ) : Prop :=
  WeakOuter μ x (r*x) δ₁ δ₂ ∧
    WeakCut μ x (r*x) (near x r δ₁) (far x r δ₁) (near x r δ₂) (far x r δ₂)

/-- Per-level statement for trial spaces with diagonalized form. -/
theorem WeakData.toTrial {k : ℕ} {μ : Amplitudes k} {x r δ₁ δ₂ : ℝ}
    (h : WeakData μ r δ₁ δ₂ x) (hx : 0 < x) (hr : 0 < r) (hr1 : r < 1)
    (h₁ : |δ₁| ≤ (1-r)/6) (h₂ : |δ₂| ≤ (1-r)/6) (hμ : ∀ i, μ i ≤ x^2) :
    TrialAt k r δ₁ δ₂ x := by
  obtain ⟨hu,hv⟩ := wall_pos hx hr1 h₁
  obtain ⟨hw,hz⟩ := wall_pos hx hr1 h₂
  exact FourierTrial.toTrial ⟨hx,mul_pos hr hx,hu,hv,hw,hz,μ,hμ,h.1.fourier,h.2.fourier⟩

/-- Input for the eigenfunction proof. No spectral comparison is assumed. -/
def HasWeakData (r δ₁ δ₂ : ℝ) (ev : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 1 ≤ k → 0 < ev k) ∧
  (∀ i k : ℕ, 1 ≤ i → i ≤ k → ev i ≤ ev k) ∧
  ∀ k : ℕ, 1 ≤ k → WeakData (energies ev k) r δ₁ δ₂ (freq (ev k))

theorem HasWeakData.fourier {r δ₁ δ₂ : ℝ} {ev : ℕ → ℝ}
    (h : HasWeakData r δ₁ δ₂ ev) : HasFourierData r δ₁ δ₂ ev :=
  ⟨h.1,h.2.1,fun k hk => ⟨(h.2.2 k hk).1.fourier,(h.2.2 k hk).2.fourier⟩⟩

/-- The spectral reduction with every large computation exposed as a premise.
This module does not import the compiled decisions or any theorem using them. -/
theorem strict_polya_from_checks {r δ₁ δ₂ : ℝ} {ev : ℕ → ℝ}
    (hr : 0 < r) (hr1 : r < 1)
    (h₁ : |δ₁| ≤ (1-r)/6) (h₂ : |δ₂| ≤ (1-r)/6)
    (data : HasWeakData r δ₁ δ₂ ev)
    (T : thinTest = true) (L : lowTest = true) (M : walk 15000 0 314159 = true) :
    ∀ k : ℕ, 1 ≤ k → 4*π*k/(1-r^2) < ev k :=
  polya_reduction hr hr1 h₁ h₂ (data.fourier.toTrial hr hr1 h₁ h₂)
    L (mid_of_check M) T (fun _ hx => discRange hx (mul_pos hr hx))

end SF
end
