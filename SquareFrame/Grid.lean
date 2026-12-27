import SquareFrame.Disk
namespace SF
def cornerI (m s u v : ℕ) : ℕ :=
  ∑ i ∈ Finset.range 11, ∑ j ∈ Finset.range 11,
    if 900*s*((2*i+1)^2*v^2+(2*j+1)^2*u^2) ≤ 4*m*u^2*v^2 then 1 else 0

def stripI (m s u level : ℕ) : ℕ :=
  ∑ i ∈ Finset.range 11,
    if 900*s*(i+1)^2 ≤ m*u^2 then
      (if level = 0 then 1001 + Nat.sqrt (16000000 * (m*u^2 - 900*s*(i+1)^2) / (s*u^2))
       else 1 + Nat.sqrt (level * (m*u^2 - 900*s*(i+1)^2) / (m*u^2))) else 0

def boxI (m s level h g : ℕ) : ℕ :=
  let A := 30-h
  let B := 31+h
  let C := 30-g
  let D := 31+g
  let scale := if level = 0 then 1000 else 1
  scale*(cornerI m s A C + cornerI m s A D + cornerI m s B C + cornerI m s B D) +
    (stripI m s A level + stripI m s B level + stripI m s C level + stripI m s D level)

def cells (m s level lhs rhs : ℕ) : Bool :=
  (List.range 10).all fun h ↦ (List.range 10).all fun g ↦
    decide (lhs * boxI m s level h g ≤ rhs)

theorem cells_sound {m s level lhs rhs h g : ℕ} (t : cells m s level lhs rhs = true)
    (hh : h < 10) (hg : g < 10) : lhs * boxI m s level h g ≤ rhs := by
  simp only [cells, List.all_eq_true, List.mem_range, decide_eq_true_eq] at t
  exact t h hh g hg

def thinTest := (List.range 640).all fun i ↦ cells (i+1) 10 0 1 (1570*i)

theorem thin_sound (t : thinTest = true) {i : ℕ} (hi : i < 640) :
    cells (i+1) 10 0 1 (1570*i) = true := by
  simp only [thinTest, List.all_eq_true, List.mem_range] at t
  exact t i hi

def lowArea (n j : ℕ) := 314159 * max (9*(n-j)) (5*n)
def mass (n b : ℕ) := 400000 * (F n - F b)
def width (n b : ℕ) := Nat.sqrt (10000*n) + 1 -
  Nat.sqrt (10000*(314159*n - mass n b)/314159)

/-- Radius certificate, independent of how the integer d was obtained. -/
def passes (n b : ℕ) : Bool :=
  let L := lowArea n (b+1)
  let U := mass n b
  let d := width n b
  decide (9*U ≤ L) ||
  decide (n = 20 ∧ b = 4 ∧ U = 4800000) ||
  (decide (d ≤ 859 ∧ (10000*U+314159*d^2)^2 ≤ 40000*n*(314159*d)^2) &&
   cells (d^2) 40000 (b+1) 3600000 L)

/-- Every pair of floors, without the jump-point optimisation. -/
def lowTest := (List.range 441).all fun n ↦ (List.range n).all fun b ↦ passes n b

theorem low_sound (ok : lowTest = true) {n b : ℕ} (hn : n < 441) (hb : b < n) :
    9 * mass n b ≤ lowArea n (b+1) ∨
    (n = 20 ∧ b = 4 ∧ mass n b = 4800000) ∨
    (width n b ≤ 859 ∧ (10000*mass n b+314159*width n b^2)^2 ≤
      40000*n*(314159*width n b)^2) ∧
    cells (width n b^2) 40000 (b+1) 3600000 (lowArea n (b+1)) = true := by
  simp only [lowTest, List.all_eq_true, List.mem_range] at ok
  have e := ok n hn b hb
  simpa only [passes, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc] using e
end SF
