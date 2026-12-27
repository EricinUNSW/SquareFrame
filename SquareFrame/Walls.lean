import SquareFrame.Floor
import SquareFrame.Geom
open Real
noncomputable section
namespace SF

structure Walls (a u v : ℝ) : Prop where
  balance : u+v=2*a
  ordered : u ≤ v
  lower : 2*a/3 ≤ u

theorem bin_find {a u v : ℝ} (ha : 0 < a) (wall : Walls a u v) :
    ∃ h : ℕ, h < 10 ∧ 30*u ≤ a*((30-h:ℕ):ℝ) ∧ 30*v ≤ a*((31+h:ℕ):ℝ) := by
  obtain ⟨he,ho,hl⟩ := wall
  let t := 30*(a-u)/a
  have ht : 0 ≤ t := (div_nonneg (by linarith) ha.le)
  have h10 : t ≤ 10 := (div_le_iff₀ ha).mpr (by linarith)
  let h := min ⌊t⌋₊ 9
  have hh : h < 10 := by unfold h; omega
  have hle : (h:ℝ) ≤ t := le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.floor_le ht)
  have hge : t ≤ (h:ℝ)+1 := by
    unfold h
    rw [Nat.cast_min]
    push_cast
    rcases le_total (⌊t⌋₊:ℝ) 9 with g|g
    · rw [min_eq_left g]; exact (Nat.lt_floor_add_one _).le
    · rw [min_eq_right g]; linarith
  have p := (le_div_iff₀ ha).mp hle
  have q := (div_le_iff₀ ha).mp hge
  refine ⟨h,hh,?_,?_⟩
  · rw [Nat.cast_sub (by omega : h ≤ 30)]
    push_cast
    linarith
  · push_cast; linarith

private theorem box_dim {m s t : ℕ} {a u : ℝ} (hu : 0 < u) (_hs : 0 < s)
    (uh : 30*u ≤ a*t) (am : (s:ℝ)*a^2 ≤ m) :
    900*(s:ℝ)*u^2 ≤ (m:ℝ)*(t:ℝ)^2 := by
  have e := pow_le_pow_left₀ (show 0 ≤ 30*u by positivity) uh 2
  linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) s),
    mul_le_mul_of_nonneg_right am (sq_nonneg (t:ℝ))]

theorem box_sound {m s l h g : ℕ} {a u v r t y : ℝ}
    (hs : 0 < s) (ha : 0 < a) (ha8 : a < 8) (hy : 0 ≤ y)
    (U : Walls a u v) (V : Walls a r t)
    (u1 : 30*u ≤ a*((30-h:ℕ):ℝ)) (v1 : 30*v ≤ a*((31+h:ℕ):ℝ))
    (r1 : 30*r ≤ a*((30-g:ℕ):ℝ)) (t1 : 30*t ≤ a*((31+g:ℕ):ℝ))
    (am : (s:ℝ)*a^2 ≤ m) (yl : 0 < l → y^2 ≤ (l:ℝ)) :
    (if l = 0 then 1000 * trueAnchor a u v r t
     else corners4 u v r t + strips4 u v r t y) ≤ (boxI m s l h g:ℝ) := by
  have up : 0 < u := by linarith [U.lower]
  have vp : 0 < v := by linarith [U.ordered]
  have rp : 0 < r := by linarith [V.lower]
  have tp : 0 < t := by linarith [V.ordered]
  have v11 : v < 11 := by linarith [U.lower,U.balance]
  have u11 : u < 11 := by linarith [U.ordered]
  have t11 : t < 11 := by linarith [V.lower,V.balance]
  have r11 : r < 11 := by linarith [V.ordered]
  have bu := box_dim up hs u1 am
  have bv := box_dim vp hs v1 am
  have br := box_dim rp hs r1 am
  have bt := box_dim tp hs t1 am
  have cc := add_le_add (add_le_add (add_le_add
      (cornerGrid hs up rp bu br u11 r11) (cornerGrid hs up tp bu bt u11 t11))
      (cornerGrid hs vp rp bv br v11 r11)) (cornerGrid hs vp tp bv bt v11 t11)
  by_cases eq : l = 0
  · subst l
    simp only [if_true,boxI,trueAnchor,corners4,Nat.cast_add,Nat.cast_mul]
    rw [Nat.cast_ofNat, mul_add]
    linarith only [cc, anchorGrid hs up ha u1 am u11, anchorGrid hs vp ha v1 am v11,
      anchorGrid hs rp ha r1 am r11, anchorGrid hs tp ha t1 am t11]
  · have hl := Nat.pos_of_ne_zero eq
    simp only [if_neg eq, boxI, corners4, strips4, one_mul, Nat.cast_add]
    linarith only [cc, stripGrid hs hl up hy bu (yl hl) u11, stripGrid hs hl vp hy bv (yl hl) v11,
      stripGrid hs hl rp hy br (yl hl) r11, stripGrid hs hl tp hy bt (yl hl) t11]

theorem small_thin {x y a u v r t N : ℝ} (ok : thinTest = true)
    (ha : 0 < a) (ha8 : a < 8) (hy : 4*a ≤ y) (hx : 2*a = x-y)
    (U : Walls a u v) (V : Walls a r t)
    (cut : N ≤ corners4 u v r t + strips4 u v r t y) :
    N < Weyl x y := by
  let i := ⌊10*a^2⌋₊
  have hi : i < 640 := (Nat.floor_lt (by positivity)).mpr (by push_cast; nlinarith)
  have b1 : (i:ℝ) ≤ 10*a^2 := Nat.floor_le (by positivity)
  have b2 : (↑(10:ℕ):ℝ)*a^2 ≤ ((i+1:ℕ):ℝ) := by
    push_cast; exact (Nat.lt_floor_add_one _).le
  obtain ⟨h,hh,hu,hv⟩ := bin_find ha U
  obtain ⟨g,hg,hr,ht⟩ := bin_find ha V
  have mc := box_sound (l:=0) (by decide) ha ha8 (show 0 ≤ y by linarith) U V hu hv hr ht b2
      (by intro hl; omega)
  rw [if_pos rfl] at mc
  have c := cells_sound (thin_sound ok hi) hh hg
  rw [one_mul] at c
  have c' : (boxI (i+1) 10 0 h g:ℝ) ≤ 1570*(i:ℝ) := by exact_mod_cast c
  have ar : Weyl x y = π*a*(a+y) := by unfold Weyl; rw [show x = 2*a+y by linarith]; ring
  exact thinAnchor (k:=(i:ℝ)+1) ha hy (by linarith [U.lower]) (by linarith [U.lower,U.ordered])
    (by linarith [V.lower]) (by linarith [V.lower,V.ordered]) U.balance V.balance ar cut mc
    (by linarith only [c']) (by linarith only [b1])

theorem narrow {x y a u v r t N : ℝ} (ha : 0 < a) (hy : 0 ≤ y) (hx : 2*a = x-y)
    (U : Walls a u v) (V : Walls a r t)
    (cut : N ≤ corners4 u v r t + strips4 u v r t y) :
    NarrowCut x y N := by
  intro d b hd hd' by'
  have dm : (d:ℝ) ≤ 859 := by exact_mod_cast hd
  have a8 : a < 8 := by linarith
  have am : (↑(40000:ℕ):ℝ)*a^2 ≤ ((d^2:ℕ):ℝ) := by
    push_cast
    linarith only [pow_le_pow_left₀ (show 0 ≤ 200*a by positivity) (show 200*a ≤ (d:ℝ) by linarith) 2]
  obtain ⟨h,hh,hu,hv⟩ := bin_find ha U
  obtain ⟨g,hg,hr,ht⟩ := bin_find ha V
  have mc := box_sound (l:=b+1) (by decide) ha a8 hy U V hu hv hr ht am
    (by intro; push_cast; exact by'.le)
  rw [if_neg (Nat.succ_ne_zero b)] at mc
  exact ⟨h,g,hh,hg,cut.trans mc⟩

end SF
end
