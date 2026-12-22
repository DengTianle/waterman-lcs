module

public import Formalization.Alignment
public import Formalization.ZeroBlock

/-!
# Consistent cuts along a path

An arbitrary visited vertex is fixed once for each horizontal coordinate. The
smallest and largest coordinates of a vertical segment need not coincide. All
choices still lead to ordered, additive subpaths between distinct cuts.
-/

@[expose] public section
noncomputable section
open List
namespace Waterman

namespace Path
open Move

def Visits (p : Path) (i j : ℕ) : Prop :=
  ∃ a b : Path, p = a ++ b ∧ (X a).length = i ∧ (Y a).length = j

variable {p q : Path} {i j k l : ℕ}

theorem Visits.bounds (h : Visits p i j) : i ≤ (X p).length ∧ j ≤ (Y p).length := by
  obtain ⟨a,b,rfl,rfl,rfl⟩ := h
  simp

theorem visit_exists (p : Path) (i : ℕ) (hi : i ≤ (X p).length) :
    ∃ j, Visits p i j := by
  induction p generalizing i with
  | nil =>
    simp at hi
    exact ⟨0, [], [], rfl, by simp [hi], rfl⟩
  | cons s p ih =>
    by_cases he : i ≤ (X [s]).length
    · by_cases hz : i = 0
      · exact ⟨0, [], s::p, rfl, by simp [hz], rfl⟩
      · exact ⟨_, [s], p, rfl, by cases s <;> simp at he ⊢ <;> omega, rfl⟩
    · have h : i - (X [s]).length ≤ (X p).length := by
        cases s <;> simp at hi ⊢ <;> omega
      obtain ⟨j,a,b,hp,ha,_⟩ := ih _ h
      exact ⟨_, [s] ++ a, b, by simp [hp], by rw [X_append, length_append, ha]; omega, rfl⟩

theorem Visits.ordered (h : Visits p i j) (h' : Visits p k l) (e : i < k) :
    ∃ a b c : Path, p = a ++ b ++ c ∧
      (X a).length = i ∧ (Y a).length = j ∧ (X (a ++ b)).length = k ∧ (Y (a ++ b)).length = l := by
  obtain ⟨a,w,rfl,rfl,rfl⟩ := h
  obtain ⟨z,c,he,rfl,rfl⟩ := h'
  rcases append_eq_append_iff.mp he with ⟨b,rfl,rfl⟩ | ⟨b,rfl,rfl⟩
  · exact ⟨a,b,c,by simp,rfl,rfl,rfl,rfl⟩
  · simp at e

theorem Visits.mono (h : Visits p i j) (h' : Visits p k l) (e : i < k) : j ≤ l := by
  obtain ⟨a,b,c,_,_,rfl,_,rfl⟩ := h.ordered h' e
  simp

/-- A deterministic choice of one visited vertex in a given row. -/
def ordinate (p : Path) (i : ℕ) :=
  if h : i ≤ (X p).length then (visit_exists p i h).choose else (Y p).length

theorem visit_ordinate (h : i ≤ (X p).length) : Visits p i (ordinate p i) := by
  rw [ordinate, dite_eq_left h]
  exact (visit_exists p i h).choose_spec

theorem ordinate_le (p : Path) (i : ℕ) : ordinate p i ≤ (Y p).length := by
  by_cases hi : i ≤ (X p).length
  · exact (visit_ordinate hi).bounds.2
  · simp [ordinate,hi]

theorem ordinate_mono (p : Path) : Monotone (ordinate p) := by
  intro i j h
  by_cases hj : j ≤ (X p).length
  · rcases h.eq_or_lt with rfl|e
    · exact le_rfl
    · exact (visit_ordinate (e.le.trans hj)).mono (visit_ordinate hj) e
  · rw [show ordinate p j = (Y p).length by simp [ordinate,hj]]
    exact ordinate_le p i

theorem Visits.through_val (h : Visits p i j) (hb : Best p) :
    through p.input i j = val p := by
  obtain ⟨a,b,rfl,rfl,rfl⟩ := h
  rw [input, X_append, Y_append, through_append, val_append, hb.left, hb.right]

theorem Visits.segment (h : Visits p i j) (h' : Visits p (i+k) l)
    (hk : 0 < k) {u : ℝ} (hu : L (X p) (Y p) - u ≤ val p) :
    Segment p.input i k u (win (Y p) j (l-j)) := by
  obtain ⟨a,b,c,hp,ha,ha',hb,hb'⟩ := h.ordered h' (by omega)
  have xb : (X b).length = k := by rw [X_append, length_append] at hb; omega
  have yb : (Y b).length = l-j := by rw [Y_append, length_append] at hb'; omega
  have hx : X p = X a ++ X b ++ X c := by rw [hp,X_append,X_append]
  have hy : Y p = Y a ++ Y b ++ Y c := by rw [hp,Y_append,Y_append]
  have e : p.input = (X p,Y p) := rfl
  refine ⟨Y a,Y c, ?_, ?_⟩
  · simp only [e,hy,win_eq _ _ _ ha' yb]
  · rw [hp, val_append,val_append] at hu
    rw [← hp] at hu
    rw [e]
    simp only [hx,hy,win_eq _ _ _ ha' yb,win_eq _ _ _ ha xb]
    have ex : i+k = (X a ++ X b).length := by simp [ha,xb]
    rw [ex, drop_left, append_assoc, ← ha, take_left]
    rw [← append_assoc, ← hx,← hy]
    exact hu.trans (add_le_add (add_le_add (val_le _) (val_le _)) (val_le _))

end Path

open Waterman.Path

def J (p : Input) := ordinate (canon p.1 p.2)
def height (p : Input) (i : ℕ) := L (p.1.take i) (p.2.take (J p i))
def piece (p : Input) (i k : ℕ) := win p.2 (J p i) (J p (i+k) - J p i)
def blockScore (p : Input) (i k : ℕ) := L (win p.1 i k) (piece p i k)

variable {p : Input} {i j k : ℕ}

theorem J_mono (p : Input) : Monotone (J p) := ordinate_mono _

theorem J_le (p : Input) (i : ℕ) : J p i ≤ p.2.length := by
  simpa only [Y_canon,J] using ordinate_le (canon p.1 p.2) i

theorem J_visits (h : i ≤ p.1.length) : Visits (canon p.1 p.2) i (J p i) :=
  visit_ordinate (by rw [X_canon]; exact h)

theorem height_le (p : Input) (i : ℕ) : height p i ≤ i :=
  (L_le_left ..).trans (by simp)

theorem height_lower (p : Input) (i : ℕ) :
    L p.1 p.2 ≤ height p i + ((p.1.length - i:ℕ):ℝ) := by
  by_cases hi : i ≤ p.1.length
  · have h := (J_visits hi).through_val (can_canon ..).best
    simp only [input,X_canon,Y_canon,val_canon,through] at h
    rw [← h]
    exact add_le_add_right ((L_le_left ..).trans (by simp)) _
  · have h : J p i = p.2.length := by simp [J,ordinate,hi]
    simp [height,h,take_of_length_le (le_of_not_ge hi)]

theorem piece_length (p : Input) (i k : ℕ) :
    (piece p i k).length = J p (i+k) - J p i := by
  rw [piece, len_win]
  exact min_eq_left (Nat.sub_le_sub_right (J_le _ _) _)

theorem piece_decomp (p : Input) (i k : ℕ) :
    p.2 = p.2.take (J p i) ++ piece p i k ++ p.2.drop (J p (i+k)) := by
  have h := J_mono p (Nat.le_add_right i k)
  rw [piece, win, ← take_add, Nat.add_sub_of_le h, take_append_drop]

theorem blockScore_eq (hi : i+k ≤ p.1.length) :
    height p i + blockScore p i k = height p (i+k) := by
  rcases k.eq_zero_or_pos with rfl|hk
  · simp [blockScore, win]
  obtain ⟨a,b,c,hp,ha,ha',hb,hb'⟩ :=
    (J_visits (p := p) (i := i) (by omega)).ordered (J_visits hi) (by omega)
  have hbest := (can_canon p.1 p.2).best
  rw [hp] at hbest
  have hx : p.1 = X a ++ X b ++ X c := by
    simpa using (congrArg X hp)
  have hy : p.2 = Y a ++ Y b ++ Y c := by
    simpa using (congrArg Y hp)
  have xb : (X b).length = k := by rw [X_append, length_append] at hb; omega
  have yb : (Y b).length = J p (i+k)-J p i := by rw [Y_append, length_append] at hb'; omega
  have e : i+k = (X a ++ X b).length := by rw [← X_append, hb]
  have f : J p (i+k) = (Y a ++ Y b).length := by rw [← Y_append, hb']
  rw [height, blockScore, piece, height, hx, hy, win_eq _ _ _ ha xb, win_eq _ _ _ ha' yb]
  have ta (l w q : Word) : (l ++ w ++ q).take l.length = l := by rw [append_assoc,take_left]
  rw [← ha', f, e, ← ha, ta, ta, take_left, take_left, ← X_append, ← Y_append,
    hbest.left, hbest.left.left, hbest.left.right, val_append]

theorem optimal_segment (hi : i+k ≤ p.1.length) :
    height p i + blockScore p i k + L (p.1.drop (i+k)) (p.2.drop (J p (i+k))) = L p.1 p.2 := by
  rw [blockScore_eq hi]
  simpa only [through, input, X_canon, Y_canon, val_canon, height] using
    (J_visits hi).through_val (can_canon ..).best

theorem blockScore_left (p : Input) (i k : ℕ) : blockScore p i k ≤ k :=
  (L_le_left ..).trans (by simp)
theorem blockScore_right (p : Input) (i k : ℕ) : blockScore p i k ≤ (piece p i k).length :=
  L_le_right ..

end Waterman
