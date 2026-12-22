module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Binary words and longest common subsequences

`List.Sublist` is the order-preserving, possibly noncontiguous subsequence relation.
The score is defined by its extremal property. In particular, none of the later
arguments about paths enter the definition of the random variable.
-/

@[expose] public section
noncomputable section
open List Classical
namespace Waterman

abbrev Word := List Bool

/-- Length of a longest common subsequence. -/
def lcs (x y : Word) : ℕ := by
  classical
  exact Nat.findGreatest (fun n ↦ ∃ z : Word, z <+ x ∧ z <+ y ∧ z.length = n) x.length

variable {x x' y y' z : Word}

theorem lcs_spec (x y : Word) : ∃ z : Word, z <+ x ∧ z <+ y ∧ z.length = lcs x y := by
  unfold lcs
  apply Nat.findGreatest_spec (P := fun n ↦ ∃ z : Word, z <+ x ∧ z <+ y ∧ z.length = n) (Nat.zero_le _)
  exact ⟨[], nil_sublist _, nil_sublist _, rfl⟩

theorem le_lcs (hx : z <+ x) (hy : z <+ y) : z.length ≤ lcs x y := by
  unfold lcs
  exact Nat.le_findGreatest hx.length_le ⟨z, hx, hy, rfl⟩

theorem lcs_mono (hx : x <+ x') (hy : y <+ y') : lcs x y ≤ lcs x' y' := by
  obtain ⟨z, a, b, e⟩ := lcs_spec x y
  rw [← e]
  exact le_lcs (a.trans hx) (b.trans hy)

theorem lcs_comm (x y : Word) : lcs x y = lcs y x := by
  apply le_antisymm
  · obtain ⟨z, a, b, e⟩ := lcs_spec x y
    rw [← e]
    exact le_lcs b a
  · obtain ⟨z, a, b, e⟩ := lcs_spec y x
    rw [← e]
    exact le_lcs b a

theorem lcs_le_left (x y : Word) : lcs x y ≤ x.length := by
  unfold lcs
  exact Nat.findGreatest_le _

theorem lcs_le_right (x y : Word) : lcs x y ≤ y.length := by
  rw [lcs_comm]
  exact lcs_le_left _ _

@[simp] theorem lcs_self (x : Word) : lcs x x = x.length :=
  le_antisymm (lcs_le_left _ _) (le_lcs (.refl _) (.refl _))

@[simp] theorem lcs_nil_left (y : Word) : lcs [] y = 0 := Nat.eq_zero_of_le_zero (lcs_le_left [] y)
@[simp] theorem lcs_nil_right (x : Word) : lcs x [] = 0 := by rw [lcs_comm, lcs_nil_left]

theorem lcs_append (x x' y y' : Word) : lcs x y + lcs x' y' ≤ lcs (x ++ x') (y ++ y') := by
  obtain ⟨u, a, b, e⟩ := lcs_spec x y
  obtain ⟨v, c, d, f⟩ := lcs_spec x' y'
  rw [← e, ← f]
  simpa using le_lcs (a.append c) (b.append d)

theorem lcs_split (x x' y : Word) :
    ∃ v w : Word, y = v ++ w ∧ lcs (x ++ x') y = lcs x v + lcs x' w := by
  obtain ⟨u, a, b, e⟩ := lcs_spec (x ++ x') y
  obtain ⟨s, t, rfl, c, d⟩ := sublist_append_iff.mp a
  obtain ⟨v, w, rfl, f, g⟩ := append_sublist_iff.mp b
  refine ⟨v, w, rfl, le_antisymm ?_ (lcs_append ..)⟩
  rw [← e, length_append]
  exact Nat.add_le_add (le_lcs c f) (le_lcs d g)

theorem lcs_split_three (a u b y : Word) :
    ∃ p v q : Word, y = p ++ v ++ q ∧
    lcs (a ++ u ++ b) y = lcs a p + lcs u v + lcs b q := by
  obtain ⟨s, q, rfl, h⟩ := lcs_split (a ++ u) b y
  obtain ⟨p, v, rfl, g⟩ := lcs_split a u s
  exact ⟨p, v, q, rfl, by rw [h, g]⟩

theorem lcs_append_three (a u b p v q : Word) :
    lcs a p + lcs u v + lcs b q ≤ lcs (a ++ u ++ b) (p ++ v ++ q) :=
  (Nat.add_le_add_right (lcs_append ..) _).trans (lcs_append ..)

/-- The two subsequences must use at least `|u| + |v| - |x|` common positions. -/
theorem intersect_sublist {u v : Word} (hu : u <+ x) (hv : v <+ x) :
    u.length + v.length ≤ x.length + lcs u v := by
  induction hu generalizing v with
  | slnil => simp_all
  | @cons u x a h ih =>
    cases hv with
    | cons _ g => specialize ih g; simp only [length_cons]; omega
    | @cons_cons w _ _ g =>
      have e := lcs_mono (Sublist.refl u) (sublist_cons_self a w)
      specialize ih g
      simp only [length_cons]
      omega
  | @cons_cons u x a h ih =>
    cases hv with
    | cons _ g =>
      have e := lcs_mono (sublist_cons_self a u) (Sublist.refl v)
      specialize ih g
      simp only [length_cons]
      omega
    | @cons_cons w _ _ g =>
      have e := lcs_append [a] u [a] w
      simp only [lcs_self, length_cons, length_nil, singleton_append] at e
      specialize ih g
      simp only [length_cons]
      omega

theorem lcs_triangle (x y z : Word) : lcs x y + lcs y z ≤ y.length + lcs x z := by
  obtain ⟨u, a, b, e⟩ := lcs_spec x y
  obtain ⟨v, c, d, f⟩ := lcs_spec y z
  rw [← e, ← f]
  exact (intersect_sublist b c).trans (Nat.add_le_add_left (lcs_mono a d) _)

theorem lcs_replace (a u w b y : Word) :
    lcs (a ++ u ++ b) y ≤ lcs (a ++ w ++ b) y + u.length := by
  have t := lcs_triangle (a ++ w ++ b) (a ++ u ++ b) y
  have e := le_lcs ((sublist_append_left a w).append_right b)
    ((sublist_append_left a u).append_right b)
  simp only [length_append] at t e
  omega

theorem lcs_const_le (c : Bool) (t : ℕ) (y : Word) :
    lcs (replicate t c) y ≤ y.count c := by
  obtain ⟨z, a, b, e⟩ := lcs_spec (replicate t c) y
  rw [← e]
  obtain ⟨n, _, rfl⟩ := sublist_replicate_iff.mp a
  simpa using b.count_le c

/-- Real-valued score, for expectations. -/
def L (x y : Word) : ℝ := lcs x y

theorem L_comm (x y : Word) : L x y = L y x := by simp only [L, lcs_comm x y]
theorem L_nonneg (x y : Word) : 0 ≤ L x y := Nat.cast_nonneg _
theorem L_le_left (x y : Word) : L x y ≤ x.length := Nat.cast_le.mpr (lcs_le_left _ _)
theorem L_le_right (x y : Word) : L x y ≤ y.length := Nat.cast_le.mpr (lcs_le_right _ _)
@[simp] theorem L_nil_left (y : Word) : L [] y = 0 := by simp [L]
@[simp] theorem L_nil_right (x : Word) : L x [] = 0 := by simp [L]
@[simp] theorem L_self (x : Word) : L x x = x.length := by simp [L]

theorem L_mono (hx : x <+ x') (hy : y <+ y') : L x y ≤ L x' y' := Nat.cast_le.mpr (lcs_mono hx hy)

theorem L_append (x x' y y' : Word) : L x y + L x' y' ≤ L (x ++ x') (y ++ y') := by
  unfold L
  exact_mod_cast lcs_append x x' y y'

theorem L_append_three (a u b p v q : Word) :
    L a p + L u v + L b q ≤ L (a ++ u ++ b) (p ++ v ++ q) :=
  (add_le_add_left (L_append ..) _).trans (L_append ..)

theorem L_split (x x' y : Word) :
    ∃ v w : Word, y = v ++ w ∧ L (x ++ x') y = L x v + L x' w := by
  obtain ⟨v, w, h, e⟩ := lcs_split x x' y
  exact ⟨v, w, h, by simp only [L, e, Nat.cast_add]⟩

theorem L_split_three (a u b y : Word) :
    ∃ p v q : Word, y = p ++ v ++ q ∧
    L (a ++ u ++ b) y = L a p + L u v + L b q := by
  obtain ⟨p, v, q, h, e⟩ := lcs_split_three a u b y
  exact ⟨p, v, q, h, by simp only [L, e, Nat.cast_add]⟩

theorem L_replace (a u w b y : Word) :
    L (a ++ u ++ b) y ≤ L (a ++ w ++ b) y + u.length := by
  unfold L
  exact_mod_cast lcs_replace a u w b y

theorem L_triangle (x y z : Word) : L x y + L y z ≤ y.length + L x z := by
  unfold L
  exact_mod_cast lcs_triangle x y z

theorem L_const_le (c : Bool) (t : ℕ) (y : Word) :
    L (replicate t c) y ≤ y.count c := Nat.cast_le.mpr (lcs_const_le c t y)

end Waterman
