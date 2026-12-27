import SquareFrame.Thin
import SquareFrame.Grid

noncomputable section
open Real
namespace SF

/- Exact comparison between real modes and the integer T/L grids.
   All boundary comparisons are non-strict at the spectral threshold. -/

private theorem sumToEleven {n : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ} (hn : n ≤ 11)
    (h : ∀ i : ℕ, i < n → f i ≤ (g i : ℝ)) :
    ∑ i ∈ Finset.range n, f i ≤ ((∑ i ∈ Finset.range 11, g i : ℕ) : ℝ) := by
  rw [Nat.cast_sum]
  exact (Finset.sum_le_sum (s:=Finset.range n) (g:=fun i => (g i:ℝ))
    (fun i hi => h i (Finset.mem_range.mp hi))).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) (by intros; positivity))

private theorem leFloorIndex {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (hn : n < ⌊t⌋₊) :
    (n:ℝ)+1 ≤ t := by
  have h : ((n+1:ℕ):ℝ) ≤ (⌊t⌋₊:ℝ) := by exact_mod_cast hn
  push_cast at h
  exact h.trans (Nat.floor_le ht)

private theorem cornerMode {u v i j m S h g : ℝ}
    (hu : 0<u) (hv : 0<v) (hm : 0 ≤ m) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hix : i ≤ u) (hjx : j ≤ v/u * arc u i)
    (uh : S*u^2 ≤ m*h^2) (vg : S*v^2 ≤ m*g^2) :
    S*(i^2*g^2+j^2*h^2) ≤ m*h^2*g^2 := by
  have q : (i/u)^2 + (j/v)^2 ≤ 1 := by
    have h : (j/v)^2 ≤ (arc u i/u)^2 := by
      apply pow_le_pow_left₀ (by positivity) _ 2
      rw [div_le_div_iff₀ hv hu]
      have hj' := (le_div_iff₀ hu).mp (show j ≤ v * arc u i / u by
        simpa only [div_mul_eq_mul_div] using hjx)
      linarith
    apply le_trans (add_le_add le_rfl h)
    rw [div_pow, div_pow, arcSq hi hix]
    field_simp
    linarith
  have li : S*i^2*g^2 ≤ m*h^2*g^2*(i/u)^2 := by
    have h := mul_le_mul_of_nonneg_right uh (show 0 ≤ i^2*g^2 by positivity)
    field_simp
    linarith only [h]
  have lj : S*j^2*h^2 ≤ m*h^2*g^2*(j/v)^2 := by
    have h := mul_le_mul_of_nonneg_right vg (show 0 ≤ j^2*h^2 by positivity)
    field_simp
    linarith only [h]
  linarith only [li,lj,mul_le_mul_of_nonneg_left q (show 0 ≤ m*h^2*g^2 by positivity)]

theorem cornerGrid {m s h g : ℕ} {u v : ℝ} (_hs : 0<s) (hu : 0<u) (hv : 0<v)
    (uh : 900*(s:ℝ)*u^2 ≤ (m:ℝ)*(h:ℝ)^2)
    (vg : 900*(s:ℝ)*v^2 ≤ (m:ℝ)*(g:ℝ)^2) (u11 : u < 11) (v11 : v < 11) :
    cornerRows u v ≤ (cornerI m s h g : ℝ) := by
  unfold cornerRows cornerI
  apply sumToEleven
  · have hh : ⌊u+1/2⌋₊ < 12 := (Nat.floor_lt (by positivity)).mpr (by norm_num; linarith)
    omega
  intro i hi
  have hi' : (1/2:ℝ) + i ≤ u := by
    linarith [leFloorIndex (by positivity) hi]
  let L := (v/u * arc u (1/2+i) + 1/2)
  have hl : 0 ≤ L := by unfold L arc; positivity
  have h11 : ⌊L⌋₊ ≤ 11 := by
    have hc : arc u (1/2+i) ≤ u := sqrt_le_iff.mpr ⟨hu.le,by linarith [sq_nonneg ((1/2:ℝ)+i)]⟩
    have hr : v/u * arc u (1/2+i) ≤ v := by
      calc
        _ ≤ v/u * u := mul_le_mul_of_nonneg_left hc (by positivity)
        _ = _ := div_mul_cancel₀ _ hu.ne'
    have hh : ⌊L⌋₊ < 12 := (Nat.floor_lt hl).mpr (by unfold L; norm_num; linarith)
    omega
  change (⌊L⌋₊:ℝ) ≤ _
  rw [show (⌊L⌋₊:ℝ) = ∑ _ ∈ Finset.range ⌊L⌋₊, (1:ℝ) by simp]
  apply sumToEleven h11
  intro j hj
  have hj' : (1/2:ℝ)+j ≤ v/u * arc u (1/2+i) := by
    have h' := leFloorIndex hl hj
    unfold L at h'
    linarith
  have hm := cornerMode hu hv (by positivity) (by positivity) (by positivity) hi' hj' uh vg
  have hnat : 900*s*((2*i+1)^2*g^2+(2*j+1)^2*h^2) ≤ 4*m*h^2*g^2 := by
    have hh : 900*(s:ℝ)*((2*(i:ℝ)+1)^2*(g:ℝ)^2+(2*(j:ℝ)+1)^2*(h:ℝ)^2)
        ≤ 4*(m:ℝ)*(h:ℝ)^2*(g:ℝ)^2 := by linarith only [hm]
    exact_mod_cast hh
  rw [if_pos hnat, Nat.cast_one]

private theorem stripMode {u y n C D j : ℝ} (hu : 0<u)
    (hn : 0 ≤ n) (hn' : n ≤ u) (uh : C*u^2 ≤ D) (yj : y^2 ≤ j) (hd : 0 ≤ D) :
    (y/u * arc u n)^2 * D ≤ j * (D-C*n^2) := by
  rw [mul_pow, div_pow, arcSq hn hn']
  field_simp
  have h₁ := mul_le_mul_of_nonneg_right yj
    (mul_nonneg hd (sub_nonneg.mpr (pow_le_pow_left₀ hn hn' 2)))
  have h₂ := mul_le_mul_of_nonneg_right uh (show 0 ≤ j*n^2 by
    have hj := (sq_nonneg y).trans yj
    positivity)
  linarith only [h₁,h₂]

theorem stripGrid {m s h j : ℕ} {u y : ℝ} (hs : 0<s) (hj : 0<j)
    (hu : 0<u) (hy : 0≤y) (uh : 900*(s:ℝ)*u^2 ≤ (m:ℝ)*(h:ℝ)^2)
    (yj : y^2 ≤ (j:ℝ)) (u11 : u<11) :
    stripRows u y ≤ (stripI m s h j:ℝ) := by
  unfold stripRows stripI
  apply sumToEleven (Nat.floor_le_of_le (by norm_num; linarith))
  intro i hi
  have hn := leFloorIndex hu.le hi
  have h0 : (0:ℝ) < (m:ℝ)*(h:ℝ)^2 := lt_of_lt_of_le (by positivity) uh
  have hp : 0 < m*h^2 := by exact_mod_cast h0
  have ihn : 900*s*(i+1)^2 ≤ m*h^2 := by
    have h₀ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn 2)
      (show 0 ≤ 900*(s:ℝ) by positivity)).trans uh
    exact_mod_cast h₀
  rw [if_pos ihn, if_neg hj.ne', Nat.cast_add, Nat.cast_one]
  apply add_le_add le_rfl
  apply Nat.cast_le.mpr
  apply Nat.le_sqrt.mpr
  apply (Nat.le_div_iff_mul_le hp).mpr
  have hm := stripMode hu (by positivity) hn uh yj h0.le
  have hf := Nat.floor_le (show 0 ≤ y/u * arc u (i+1) by unfold arc; positivity)
  have hc := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hf 2) h0.le).trans hm
  have hh : (⌊y/u * arc u (i+1)⌋₊:ℝ)^2 * (m*h^2:ℕ) ≤
      (j:ℝ) * (↑(m*h^2-900*s*(i+1)^2:ℕ):ℝ) := by
    rw [Nat.cast_sub ihn]
    push_cast
    exact hc
  rw [← sq]
  exact_mod_cast hh

theorem anchorGrid {m s h : ℕ} {u a : ℝ}
    (hs : 0<s) (hu : 0<u) (ha : 0<a) (uh : 30*u ≤ a*h)
    (am : (s:ℝ)*a^2 ≤ (m:ℝ)) (u11 : u<11) :
    1000 * relaxedStrip u a ≤ (stripI m s h 0:ℝ) := by
  have hh : (0:ℝ) < (h:ℝ) := pos_of_mul_pos_right
    (lt_of_lt_of_le (show 0 < 30*u by positivity) uh) ha.le
  have hp : 0 < s*h^2 := by
    exact_mod_cast (show (0:ℝ)<(s:ℝ)*(h:ℝ)^2 by positivity)
  have he : 1000*relaxedStrip u a =
      ∑ i ∈ Finset.range ⌊u⌋₊, (1000 + 4000*a/u * arc u (i+1)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
    unfold relaxedStrip stripRate arcSum
    ring
  rw [he]
  unfold stripI
  apply sumToEleven (Nat.floor_le_of_le (by norm_num; linarith))
  intro i hi
  have hn := leFloorIndex hu.le hi
  have hsq := pow_le_pow_left₀ (show 0≤30*u by positivity) uh 2
  have hn' := pow_le_pow_left₀ (show (0:ℝ)≤(i:ℝ)+1 by positivity) hn 2
  have ih : 900*s*(i+1)^2 ≤ m*h^2 := by
    have hl : 900*(s:ℝ)*((i:ℝ)+1)^2 ≤ (m:ℝ)*(h:ℝ)^2 := by
      linarith only [mul_le_mul_of_nonneg_right am (sq_nonneg (h:ℝ)),
        mul_le_mul_of_nonneg_left hsq (show (0:ℝ) ≤ s by positivity),
        mul_le_mul_of_nonneg_left hn' (show (0:ℝ) ≤ s by positivity)]
    exact_mod_cast hl
  rw [if_pos ih, if_pos rfl, Nat.cast_add]
  let D := 16000000 * (m*h^2 - 900*s*(i+1)^2)
  have hb : (4000*a/u * arc u (i+1))^2 * (s*h^2:ℕ) ≤ (D:ℝ) := by
    unfold D
    rw [Nat.cast_mul, Nat.cast_mul (16000000:ℕ), Nat.cast_sub ih]
    push_cast
    rw [mul_pow, div_pow, arcSq (by positivity) hn]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right am
        (mul_nonneg (sq_nonneg (h:ℝ)) (sq_nonneg u)),
      mul_le_mul_of_nonneg_right hsq
        (mul_nonneg (show (0:ℝ) ≤ s by positivity) (sq_nonneg ((i:ℝ)+1)))]
  have ht := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_sqrt' (D/(s*h^2)))
  have hz : (D:ℝ) < ((Nat.sqrt (D/(s*h^2)):ℝ)+1)^2 * (s*h^2:ℕ) := by exact_mod_cast ht
  have hupp := lt_of_mul_lt_mul_right (hb.trans_lt hz) (by positivity)
  have hreal := (sq_lt_sq₀ (by unfold arc; positivity) (by positivity)).mp hupp
  norm_num only [Nat.cast_ofNat]
  unfold D at hreal
  linarith only [hreal]

end SF
