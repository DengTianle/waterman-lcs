module

public import Formalization.Alignment

/-!
# Editing a canonical path (Section 6)

The comparison `Safe p q` expresses the strongest gain a competing path
can obtain from the suffix edit. Keeping the first X letter fixed also
preserves the strict comparison used in the vertical tie break.
-/

@[expose] public section
noncomputable section
open List
namespace Waterman.Path
open Move

variable {p q a b : Path} {c d : Bool}

structure Safe (p q : Path) : Prop where
  same : Y q = Y p
  bound : ∀ w y : Word, L (w ++ X q) y + val p ≤ L (w ++ X p) y + val q

structure Stable (p q : Path) : Prop extends Safe p q where
  first : ∃ (c : Bool) (x z : Word), X p = c::x ∧ X q = c::z ∧
    ∀ y, L z y + val p ≤ L x y + val q

theorem Safe.cons (h : Safe p q) (s : Move) : Safe (s::p) (s::q) where
  same := by cases s <;> simp [h.same]
  bound w y := by
    cases s with
    | D c =>
      have he := h.bound (w ++ [c]) y
      simp only [append_assoc, singleton_append] at he
      simp only [X,val]
      linarith
    | H c => simpa using h.bound (w ++ [c]) y
    | V c => exact h.bound w y

theorem Safe.diag (h : Safe p q) (c : Bool) : Stable (D c::p) (D c::q) where
  toSafe := h.cons _
  first := by
    refine ⟨c,X p,X q,rfl,rfl,fun y ↦ ?_⟩
    have he := h.bound [] y
    simp only [nil_append] at he
    simp only [val]
    linarith

theorem Safe.horiz (h : Safe p q) (c : Bool) : Stable (H c::p) (H c::q) where
  toSafe := h.cons _
  first := ⟨c,X p,X q,rfl,rfl,fun y ↦ h.bound [] y⟩

theorem Stable.cons (h : Stable p q) (s : Move) : Stable (s::p) (s::q) := by
  cases s with
  | D c => exact h.toSafe.diag c
  | H c => exact h.toSafe.horiz c
  | V c => exact ⟨h.toSafe.cons _, h.first⟩

theorem Safe.can_H (h : Safe p q) (hp : Can (H c::p)) (hq : Can q) : Can (H c::q) := by
  cases hp with
  | horiz _ _ he hv =>
    refine .horiz c hq (by rwa [h.same]) (le_antisymm ?_ (val_le (H c::q)))
    have hb := h.bound [c] (Y p)
    rw [singleton_append, singleton_append, hv] at hb
    rw [h.same]
    linarith

theorem Stable.can_cons (h : Stable p q) {s : Move} (hp : Can (s::p)) (hq : Can q) :
    Can (s::q) := by
  cases hp with
  | diag c _ => exact .diag c hq
  | horiz c h₁ h₂ h₃ => exact h.toSafe.can_H (.horiz c h₁ h₂ h₃) hq
  | vert c _ he hv hs =>
    obtain ⟨d,x,z,hx,hz,ht⟩ := h.first
    refine .vert c hq ?_ (le_antisymm ?_ (val_le (V c::q))) ?_
    · rw [hz]
      rwa [hx] at he
    · have hb := h.bound [] (c::Y p)
      simp only [nil_append,hv] at hb
      rw [h.same]
      linarith
    · rintro e w ew
      rw [hz] at ew
      obtain ⟨rfl,rfl⟩ := List.cons.inj ew
      rw [h.same]
      linarith [ht (c::Y p), hs d x hx]

theorem Stable.prepend (h : Stable p q) (hp : Can (a ++ p)) (hq : Can q) : Can (a ++ q) := by
  induction a using List.reverseRecOn generalizing p q with
  | nil => exact hq
  | append_singleton a s ih =>
    rw [append_assoc, singleton_append] at hp ⊢
    exact ih (h.cons s) hp (h.can_cons hp.suffix hq)

theorem delete_safe (c : Bool) (p : Path) : Safe (H c::p) p where
  same := rfl
  bound w y := add_le_add_left (L_mono ((Sublist.refl (w ++ X p)).middle c) (.refl y)) _

/-- Erase any horizontal skip, even in the interior of the path. -/
theorem Can.delete (h : Can (a ++ H c::p)) : Can (a ++ p) := by
  induction a using List.reverseRecOn with
  | nil => exact h.tail
  | append_singleton a s _ =>
    rw [append_assoc, singleton_append] at h ⊢
    have g := h.suffix
    have e := delete_safe c p
    cases s with
    | V d => exact g.no_VH.elim
    | D d => exact (e.diag d).prepend h (.diag _ g.tail.tail)
    | H d => exact (e.horiz d).prepend h (e.can_H g g.tail.tail)

theorem fill_safe (c : Bool) (p : Path) : Safe (V c::p) (D c::p) where
  same := rfl
  bound w y := by
    have he := L_replace w [c] [] (X p) y
    simp at he
    simp only [X,val]
    linarith

/-- Turn the first vertical skip following a diagonal into a match. -/
theorem Can.fill (h : Can (a ++ D d::V c::p)) : Can (a ++ D d::D c::p) :=
  ((fill_safe c p).diag d).prepend h (.diag _ (.diag _ h.suffix.tail.tail))

/-- Number of Y letters before the first diagonal. -/
def lead : Path → ℕ
  | [] => 0
  | D _ :: _ => 0
  | H _ :: p => lead p
  | V _ :: p => lead p + 1

/-- The edited subpath skips its initial unmatched Y letters, then copies
each remaining Y letter. -/
def copy : Path → Path
  | [] => []
  | H _ :: p => copy p
  | V c :: p => V c :: copy p
  | D c :: p => D c :: (Y p).map D

theorem Can.copy_after (h : Can (a ++ D d::(p ++ b))) :
    Can (a ++ D d::((Y p).map D ++ b)) := by
  induction p generalizing a d with
  | nil => exact h
  | cons s p ih =>
    cases s with
    | H c =>
      have e : Can ((a ++ [D d]) ++ H c::(p ++ b)) := by simpa using h
      have g := e.delete
      rw [append_assoc,singleton_append] at g
      exact ih g
    | V c =>
      have e : Can ((a ++ [D d]) ++ D c::(p ++ b)) := by
        rw [append_assoc,singleton_append]
        exact (show Can (a ++ D d::V c::(p ++ b)) from h).fill
      simpa using ih e
    | D c =>
      have e : Can ((a ++ [D d]) ++ D c::(p ++ b)) := by simpa using h
      simpa using ih e

theorem Can.copy (h : Can (a ++ p ++ b)) : Can (a ++ Path.copy p ++ b) := by
  induction p generalizing a with
  | nil => exact h
  | cons s p ih =>
    rw [append_assoc, cons_append] at h
    cases s with
    | H c =>
      rw [Path.copy]
      exact ih (by rw [append_assoc]; exact h.delete)
    | V c =>
      have g : Can (a ++ [V c] ++ p ++ b) := by simpa using h
      simpa [Path.copy] using ih g
    | D c =>
      rw [Path.copy,append_assoc,cons_append]
      exact h.copy_after

@[simp] theorem X_diagonals (w : Word) : X (w.map D) = w := by
  induction w <;> simp_all

@[simp] theorem Y_diagonals (w : Word) : Y (w.map D) = w := by
  induction w <;> simp_all

@[simp] theorem val_diagonals (w : Word) : val (w.map D) = w.length := by
  induction w <;> simp_all [add_comm]

@[simp] theorem X_copy (p : Path) : X p.copy = (Y p).drop (lead p) := by
  induction p with
  | nil => rfl
  | cons s p ih => cases s <;> simp [copy,lead,ih]

@[simp] theorem Y_copy (p : Path) : Y p.copy = Y p := by
  induction p with
  | nil => rfl
  | cons s p ih => cases s <;> simp [copy,ih]

theorem val_copy (p : Path) : val p.copy = (X p.copy).length := by
  induction p with
  | nil => simp [copy]
  | cons s p ih => cases s <;> simp [copy,ih,add_comm]

theorem lead_le (p : Path) : lead p ≤ (Y p).length := by
  induction p with
  | nil => simp [lead]
  | cons s p ih => cases s <;> simp [lead,ih]

theorem lead_suffix_score (p : Path) : val p ≤ L (X p) ((Y p).drop (lead p)) := by
  induction p with
  | nil => simp
  | cons s p ih =>
    cases s with
    | D c => simpa only [lead,drop_zero] using val_le (D c::p)
    | H c => exact ih.trans (L_mono (sublist_cons_self ..) (.refl _))
    | V c => simpa [lead] using ih

theorem Can.lead_avoids (h : Can p) (he : (X p).head? = some c) :
    c ∉ (Y p).take (lead p) := by
  induction h with
  | nil => simp at he
  | diag _ _ _ => simp [lead]
  | @horiz b p hp _ hv _ =>
    simp only [X,head?_cons,Option.some.injEq] at he
    subst b
    intro hm
    have ha : 1 ≤ L [c] ((Y p).take (lead p)) := by
      have e := L_mono (.refl [c]) (singleton_sublist.mpr hm)
      simpa [lead] using e
    have hg := L_append [c] (X p) ((Y p).take (lead p)) ((Y p).drop (lead p))
    rw [take_append_drop, singleton_append, hv] at hg
    linarith [lead_suffix_score p]
  | @vert b p hp ne _ _ ih =>
    have hbc : c ≠ b := fun eq ↦ ne (eq ▸ he)
    simp [lead,hbc,ih he]

end Waterman.Path
