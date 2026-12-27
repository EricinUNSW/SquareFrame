import SquareFrame.Main
import SquareFrame.Margin

/-!
Uniform exclusion of a right neighborhood of the Pólya threshold.
The set of trial levels need neither be closed nor attain its infimum.
-/
noncomputable section
namespace SF
open Real Filter Topology

/-- Natural floors cannot jump up near a fixed point of a continuous argument.
They can jump down when approached from the left. -/
theorem stable_floor {x : ℝ} {f : ℝ → ℝ} (hf : ContinuousAt f x) :
    ∀ᶠ t in 𝓝 x, ⌊f t⌋₊ ≤ ⌊f x⌋₊ := by
  filter_upwards [hf.tendsto.eventually (gt_mem_nhds (Nat.lt_floor_add_one (f x)))] with t ht
  apply Nat.lt_succ_iff.mp
  rw [Nat.floor_lt' (by omega), Nat.cast_succ]
  exact ht

theorem stable_fill {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    ∀ᶠ t in 𝓝 x, x ≤ t → D t - D (r*t) ≤ D x - D (r*x) := by
  filter_upwards [stable_floor (x := x) (f := fun t => t^2) (by fun_prop)] with t ht
  intro h
  have hy := pow_le_pow_left₀ (mul_pos hr hx).le (mul_le_mul_of_nonneg_left h hr.le) 2
  apply sub_le_sub
  · exact Nat.cast_le.mpr (monoF ht)
  · exact Nat.cast_le.mpr (monoF (Nat.floor_mono hy))

/-- First bound the number of rows, then take a finite intersection of
neighborhoods for all rows present at the reference point. -/
theorem stable_rows {x c : ℝ} {u : ℝ → ℝ} {g : ℕ → ℝ → ℝ} (hc : 0 ≤ c)
    (hu : ContinuousAt u x) (hg : ∀ i, ContinuousAt (g i) x) :
    ∀ᶠ t in 𝓝 x, (∑ i ∈ Finset.range ⌊u t⌋₊, (c + (⌊g i t⌋₊ : ℝ))) ≤
      ∑ i ∈ Finset.range ⌊u x⌋₊, (c + (⌊g i x⌋₊ : ℝ)) := by
  have hrows : ∀ᶠ t in 𝓝 x, ∀ i ∈ Finset.range ⌊u x⌋₊, ⌊g i t⌋₊ ≤ ⌊g i x⌋₊ :=
    (eventually_all_finset _).mpr (fun i _ => stable_floor (hg i))
  filter_upwards [stable_floor hu, hrows] with t ht h
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht)
    (by intros; positivity))
  exact Finset.sum_le_sum (fun i hi => add_le_add le_rfl (Nat.cast_le.mpr (h i hi)))

theorem stable_corner {x : ℝ} {u v : ℝ → ℝ}
    (hu : ContinuousAt u x) (hv : ContinuousAt v x) (hp : 0 < u x) :
    ∀ᶠ t in 𝓝 x, cornerRows (u t) (v t) ≤ cornerRows (u x) (v x) := by
  have h := stable_rows (u := fun t => u t + 1/2)
    (g := fun i t => v t / u t * arc (u t) (1/2+i) + 1/2)
    (le_refl (0:ℝ)) (hu.add continuousAt_const) (by
      intro i
      unfold arc
      have hn := hp.ne'
      fun_prop)
  simpa only [zero_add,cornerRows] using h

theorem stable_strip {x : ℝ} {u y : ℝ → ℝ}
    (hu : ContinuousAt u x) (hy : ContinuousAt y x) (hp : 0 < u x) :
    ∀ᶠ t in 𝓝 x, stripRows (u t) (y t) ≤ stripRows (u x) (y x) := by
  exact stable_rows (g := fun i t => y t / u t * arc (u t) (i+1)) zero_le_one hu
    (by intro i; unfold arc; have hn := hp.ne'; fun_prop)

def cutCount (t r δ₁ δ₂ : ℝ) : ℝ :=
  corners4 (near t r δ₁) (far t r δ₁) (near t r δ₂) (far t r δ₂) +
  strips4 (near t r δ₁) (far t r δ₁) (near t r δ₂) (far t r δ₂) (r*t)

theorem stable_cut {x r δ₁ δ₂ : ℝ} (hx : 0 < x) (hr1 : r < 1)
    (h₁ : |δ₁| ≤ (1-r)/6) (h₂ : |δ₂| ≤ (1-r)/6) :
    ∀ᶠ t in 𝓝 x, cutCount t r δ₁ δ₂ ≤ cutCount x r δ₁ δ₂ := by
  have hn (δ : ℝ) : ContinuousAt (fun t => near t r δ) x := by unfold near side; fun_prop
  have hf (δ : ℝ) : ContinuousAt (fun t => far t r δ) x := by unfold far side; fun_prop
  have hy : ContinuousAt (fun t => r*t) x := by fun_prop
  have hp : 0 < 2 * side x r / 3 := by unfold side; nlinarith
  have hu := hp.trans_le (actualWalls hx h₁).lower
  have hv := hu.trans_le (actualWalls hx h₁).ordered
  have hw := hp.trans_le (actualWalls hx h₂).lower
  have hz := hw.trans_le (actualWalls hx h₂).ordered
  filter_upwards [stable_corner (hn δ₁) (hn δ₂) hu, stable_corner (hn δ₁) (hf δ₂) hu,
    stable_corner (hf δ₁) (hn δ₂) hv, stable_corner (hf δ₁) (hf δ₂) hv,
    stable_strip (hn δ₁) hy hu, stable_strip (hf δ₁) hy hv,
    stable_strip (hn δ₂) hy hw, stable_strip (hf δ₂) hy hz] with t a b c d e f g h
  exact add_le_add (add_le_add (add_le_add (add_le_add a b) c) d)
    (add_le_add (add_le_add (add_le_add e f) g) h)

/-- For every trial at a nearby higher frequency, the dimension is bounded
by the cap at the fixed reference frequency. This statement also covers
the endpoint W = 12, where the definition of the cap changes. -/
theorem stable_trial_cap {k : ℕ} {x r δ₁ δ₂ : ℝ} (hx : 0 < x)
    (hr : 0 < r) (hr1 : r < 1)
    (h₁ : |δ₁| ≤ (1-r)/6) (h₂ : |δ₂| ≤ (1-r)/6) :
    ∀ᶠ t in 𝓝 x, x ≤ t → TrialAt k r δ₁ δ₂ t →
      (k:ℝ) ≤ cap x (r*x) (near x r δ₁) (far x r δ₁) (near x r δ₂) (far x r δ₂) := by
  have hG : ∀ᶠ t in 𝓝 x, TrialAt k r δ₁ δ₂ t → Exceptional x (r*x) (k:ℝ) := by
    by_cases h : 20 ≤ x^2 ∧ (r*x)^2 < 5 ∧ Weyl x (r*x) ≤ 12
    · filter_upwards [stable_exception (k := k) hr h₁ h₂ h.1 h.2.1 h.2.2] with t ht
      exact fun T _ _ _ => ht T
    · exact Eventually.of_forall fun _ _ a b c => (h ⟨a,b,c⟩).elim
  filter_upwards [stable_fill hx hr, stable_cut hx hr1 h₁ h₂, hG] with t a b g
  intro ht T
  obtain ⟨A,B,_⟩ := trial_bounds hr rfl h₁ h₂ T
  have hab := le_min (A.trans (a ht)) (B.trans b)
  unfold cap
  dsimp only
  split
  · rename_i he
    exact le_min hab (g T he.1 he.2.1 he.2.2)
  · exact hab

def trialLevels (k : ℕ) (r δ₁ δ₂ : ℝ) : Set ℝ :=
  {e | 0 < e ∧ TrialAt k r δ₁ δ₂ (freq e)}

/-- A single positive additive gap for all admissible levels at fixed k and
geometry. The argument also applies when no level is attained at the infimum. -/
theorem uniform_polya {k : ℕ} {r δ₁ δ₂ : ℝ} (hk : 1 ≤ k)
    (hr : 0 < r) (hr1 : r < 1)
    (h₁ : |δ₁| ≤ (1-r)/6) (h₂ : |δ₂| ≤ (1-r)/6) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ e ∈ trialLevels k r δ₁ δ₂, 4*π*k/(1-r^2) + ε ≤ e := by
  let c := 4*π*k/(1-r^2)
  have hd : 0 < 1-r^2 := by nlinarith
  have hc : 0 < c := by unfold c; positivity
  have hx : 0 < freq c := by unfold freq; positivity
  have hw : Weyl (freq c) (r*freq c) = (k:ℝ) := by
    unfold Weyl freq
    rw [mul_pow,div_pow,sq_sqrt hc.le]
    unfold c
    field_simp
  have hcap := cap_lt (mul_pos hr hx) (show r*freq c < freq c by nlinarith)
    (show 2*side (freq c) r = freq c - r*freq c by unfold side; ring)
    (actualWalls hx h₁) (actualWalls hx h₂)
  rw [hw] at hcap
  have hfreq : ContinuousAt freq c := by unfold freq; fun_prop
  have hlocal := hfreq.tendsto.eventually (stable_trial_cap (k := k) hx hr hr1 h₁ h₂)
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp hlocal
  refine ⟨ε,hε,?_⟩
  rintro e ⟨he,T⟩
  have hep : 0 < freq e := by unfold freq; positivity
  have hwe : (k:ℝ) < Weyl (freq e) (r*freq e) := by
    unfold Weyl
    linarith only [frame_count hr hr1 hep h₁ h₂ T]
  have hce : c < e := eigen_step hr hr1 he hwe
  have hfe : freq c ≤ freq e :=
    div_le_div_of_nonneg_right (sqrt_le_sqrt hce.le) pi_pos.le
  change c + ε ≤ e
  by_contra! bad
  have hdist : dist e c < ε := by
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hce)]
    linarith
  exact hcap.not_ge (hball hdist hfe T)

theorem strict_polya_sInf_of_subset {k : ℕ} {r δ₁ δ₂ : ℝ} {S : Set ℝ} (hk : 1 ≤ k)
    (hr : 0 < r) (hr1 : r < 1)
    (h₁ : |δ₁| ≤ (1-r)/6) (h₂ : |δ₂| ≤ (1-r)/6)
    (hne : S.Nonempty) (hS : S ⊆ trialLevels k r δ₁ δ₂) :
    4*π*k/(1-r^2) < sInf S := by
  obtain ⟨ε,hε,hbound⟩ := uniform_polya hk hr hr1 h₁ h₂
  exact (lt_add_of_pos_right _ hε).trans_le (le_csInf hne fun e he => hbound e (hS he))

theorem strict_polya_sInf {k : ℕ} {r δ₁ δ₂ : ℝ} (hk : 1 ≤ k)
    (hr : 0 < r) (hr1 : r < 1)
    (h₁ : |δ₁| ≤ (1-r)/6) (h₂ : |δ₂| ≤ (1-r)/6)
    (hne : (trialLevels k r δ₁ δ₂).Nonempty) :
    4*π*k/(1-r^2) < sInf (trialLevels k r δ₁ δ₂) :=
  strict_polya_sInf_of_subset hk hr hr1 h₁ h₂ hne (Set.Subset.refl _)

end SF
end
