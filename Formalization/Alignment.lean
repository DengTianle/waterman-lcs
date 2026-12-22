module

public import Formalization.Cuts

/-!
# Canonical alignments

Steps carry the symbols they consume. This enforces the equality requirement
on diagonal steps by construction. We express the lexicographic tie break
locally, preferring a diagonal, then a horizontal, then a vertical step.
-/

@[expose] public section
noncomputable section
open List
namespace Waterman

theorem L_equal_heads (a : Bool) (x y : Word) :
    L (a::x) (a::y) = 1 + L x y := by
  apply le_antisymm
  · obtain ⟨z,hx,hy,hz⟩ := lcs_spec (a::x) (a::y)
    rw [L, ← hz]
    cases z with
    | nil => simp; linarith [L_nonneg x y]
    | cons b z =>
      have e : (z.length:ℝ) ≤ L x y := Nat.cast_le.mpr (le_lcs hx.of_cons_cons hy.of_cons_cons)
      rw [length_cons, Nat.cast_succ]
      linarith
  · simpa using L_append [a] x [a] y

theorem L_unequal_heads {a b : Bool} (h : a ≠ b) (x y : Word) :
    L (a::x) (b::y) = L x (b::y) ∨ L (a::x) (b::y) = L (a::x) y := by
  obtain ⟨z,hx,hy,hz⟩ := lcs_spec (a::x) (b::y)
  have hd : z <+ x ∨ z <+ y := by
    rcases sublist_cons_iff.mp hx with e|⟨u,rfl,_⟩
    · exact Or.inl e
    rcases sublist_cons_iff.mp hy with e|⟨v,he,_⟩
    · exact Or.inr e
    exact (h (cons.inj he).1).elim
  rcases hd with e|e
  · left
    refine le_antisymm ?_ (L_mono (sublist_cons_self ..) (.refl _))
    rw [L, ← hz]
    exact Nat.cast_le.mpr (le_lcs e hy)
  · right
    refine le_antisymm ?_ (L_mono (.refl _) (sublist_cons_self ..))
    rw [L, ← hz]
    exact Nat.cast_le.mpr (le_lcs hx e)

inductive Move where
  | D (c : Bool)
  | H (c : Bool)
  | V (c : Bool)
  deriving DecidableEq

abbrev Path := List Move

namespace Path
open Move

def X : Path → Word
  | [] => []
  | D c :: p | H c :: p => c :: X p
  | V _ :: p => X p

def Y : Path → Word
  | [] => []
  | D c :: p | V c :: p => c :: Y p
  | H _ :: p => Y p

def val : Path → ℝ
  | [] => 0
  | D _ :: p => 1 + val p
  | H _ :: p | V _ :: p => val p

attribute [simp] X Y val

def input (p : Path) : Input := (X p, Y p)

@[simp] theorem X_append (p q : Path) : X (p ++ q) = X p ++ X q := by
  induction p with
  | nil => simp
  | cons s p ih => cases s <;> simp [ih]

@[simp] theorem Y_append (p q : Path) : Y (p ++ q) = Y p ++ Y q := by
  induction p with
  | nil => simp
  | cons s p ih => cases s <;> simp [ih]

@[simp] theorem val_append (p q : Path) : val (p ++ q) = val p + val q := by
  induction p with
  | nil => simp
  | cons s p ih => cases s <;> simp [ih, add_assoc]

theorem val_nonneg (p : Path) : 0 ≤ val p := by
  induction p with
  | nil => simp
  | cons s p ih => cases s <;> simp <;> linarith

theorem val_le (p : Path) : val p ≤ L (X p) (Y p) := by
  induction p with
  | nil => simp
  | cons s p ih =>
    cases s with
    | D c => simpa [L_equal_heads] using add_le_add_right ih 1
    | H c => exact ih.trans (L_mono (sublist_cons_self ..) (.refl _))
    | V c => exact ih.trans (L_mono (.refl _) (sublist_cons_self ..))

def Best (p : Path) := L (X p) (Y p) = val p

variable {p q r : Path} {a b : Bool} {x y : Word}

theorem Best.parts (h : Best (p ++ q)) : Best p ∧ Best q := by
  have h' := L_append (X p) (X q) (Y p) (Y q)
  simp only [Best, X_append, Y_append, val_append] at h ⊢
  constructor <;> linarith [val_le p, val_le q]

theorem Best.left (h : Best (p ++ q)) : Best p := h.parts.1
theorem Best.right (h : Best (p ++ q)) : Best q := h.parts.2

/-- Local priority conditions. In the vertical case, if an X letter
remains, skipping that letter must give a strictly smaller score. -/
inductive Can : Path → Prop where
  | nil : Can []
  | diag (c : Bool) {p : Path} (hp : Can p) : Can (D c::p)
  | horiz (c : Bool) {p : Path} (hp : Can p) (neq : (Y p).head? ≠ some c)
      (eq : L (c::X p) (Y p) = val p) : Can (H c::p)
  | vert (c : Bool) {p : Path} (hp : Can p) (neq : (X p).head? ≠ some c)
      (eq : L (X p) (c::Y p) = val p)
      (strict : ∀ a x, X p = a::x → L x (c::Y p) < val p) : Can (V c::p)

theorem Can.best (h : Can p) : Best p := by
  induction h with
  | nil => simp [Best]
  | diag c h ih => simp [Best, L_equal_heads, show L _ _ = _ from ih]
  | horiz c _ _ h _ => exact h
  | vert c _ _ h _ _ => exact h

theorem Can.tail {s : Move} (h : Can (s::p)) : Can p := by cases h <;> assumption

theorem Can.suffix (h : Can (p ++ q)) : Can q := by
  induction p with
  | nil => exact h
  | cons s p ih => exact ih h.tail

theorem Can.prefix_path (h : Can (p ++ q)) : Can p := by
  induction p with
  | nil => exact .nil
  | cons s p ih =>
    have h' := ih h.tail
    have h₀ := h.best.left
    cases h with
    | diag c _ => exact .diag c h'
    | horiz c _ he _ =>
      refine .horiz c h' ?_ h₀
      intro e
      apply he
      simp [head?_append, e]
    | vert c _ he _ hs =>
      refine .vert c h' ?_ h₀ ?_
      · intro e
        apply he
        simp [head?_append, e]
      · intro a x ex
        have e := hs a (x ++ X q) (by simp [ex])
        simp at e
        have e' := L_append x (X q) (c::Y p) (Y q)
        rw [cons_append] at e'
        linarith [val_le q]

theorem can_exists (x y : Word) : ∃ p : Path, Can p ∧ X p = x ∧ Y p = y := by
  induction x generalizing y with
  | nil =>
    induction y with
    | nil => exact ⟨[], .nil, rfl, rfl⟩
    | cons c y ih =>
      obtain ⟨p,hp,hx,hy⟩ := ih
      refine ⟨V c::p, .vert c hp (by simp [hx]) ?_ (by simp [hx]), hx, by simp [hy]⟩
      rw [← show L _ _ = _ from hp.best, hx]
      simp
  | cons a x ih =>
    induction y with
    | nil =>
      obtain ⟨p,hp,hx,hy⟩ := ih []
      refine ⟨H a::p, .horiz a hp (by simp [hy]) ?_, by simp [hx], hy⟩
      rw [← show L _ _ = _ from hp.best, hy]
      simp
    | cons b y jh =>
      by_cases e : a = b
      · subst b
        obtain ⟨p,hp,hx,hy⟩ := ih y
        exact ⟨D a::p, .diag a hp, by simp [hx], by simp [hy]⟩
      by_cases k : L (a::x) (b::y) = L x (b::y)
      · obtain ⟨p,hp,hx,hy⟩ := ih (b::y)
        refine ⟨H a::p, .horiz a hp (by simp [hy,Ne.symm e]) ?_, by simp [hx], hy⟩
        rw [← show L _ _ = _ from hp.best, hx, hy, k]
      · obtain ⟨p,hp,hx,hy⟩ := jh
        have g := (L_unequal_heads e x y).resolve_left k
        have lt : L x (b::y) < L (a::x) (b::y) :=
          lt_of_le_of_ne (L_mono (sublist_cons_self ..) (.refl _)) (Ne.symm k)
        refine ⟨V b::p, .vert b hp (by simp [hx,e]) ?_ ?_, hx, by simp [hy]⟩
        · rw [← show L _ _ = _ from hp.best, hx, hy, g]
        · rw [← show L _ _ = _ from hp.best, hx, hy, ← g]
          rintro c z he
          cases he
          exact lt

theorem Can.unique (hp : Can p) (hq : Can q) (hx : X p = X q) (hy : Y p = Y q) : p = q := by
  induction hp generalizing q with
  | nil => cases hq <;> simp_all
  | diag c hp ih =>
    cases hq with
    | nil => simp at hx
    | diag b h =>
      simp only [X,Y,cons.injEq] at hx hy
      rw [hx.1, ih h hx.2 hy.2]
    | horiz b h he _ =>
      simp at hx hy
      simp [← hy, hx.1] at he
    | vert b h he _ _ =>
      simp at hx hy
      simp [← hx, hy.1] at he
  | horiz c hp ne he ih =>
    cases hq with
    | nil => simp at hx
    | diag b h =>
      simp at hx hy
      simp [hy,hx.1] at ne
    | horiz b h _ _ =>
      simp at hx hy
      rw [hx.1, ih h hx.2 hy]
    | vert b h _ e hs =>
      simp only [X,Y] at hx hy
      have h₁ := hs _ _ hx.symm
      rw [← hy, hp.best] at h₁
      rw [← hx, ← hy, he] at e
      exact (ne_of_lt h₁ e).elim
  | vert c hp ne he hs ih =>
    cases hq with
    | nil => simp at hy
    | diag b h =>
      simp at hx hy
      simp [hx,hy.1] at ne
    | horiz b h _ e =>
      simp only [X,Y] at hx hy
      have h₁ := hs _ _ hx
      rw [hy, h.best] at h₁
      rw [hx, hy,e] at he
      exact (ne_of_lt h₁ he).elim
    | vert b h _ _ _ =>
      simp at hx hy
      rw [hy.1, ih h hx hy.2]

def canon (x y : Word) : Path := (can_exists x y).choose

theorem can_canon (x y : Word) : Can (canon x y) := (can_exists x y).choose_spec.1
@[simp] theorem X_canon (x y : Word) : X (canon x y) = x := (can_exists x y).choose_spec.2.1
@[simp] theorem Y_canon (x y : Word) : Y (canon x y) = y := (can_exists x y).choose_spec.2.2
@[simp] theorem val_canon (x y : Word) : val (canon x y) = L x y := by
  rw [← show L _ _ = _ from (can_canon x y).best, X_canon, Y_canon]

theorem Can.eq_canon (h : Can p) : canon (X p) (Y p) = p :=
  (can_canon ..).unique h (X_canon ..) (Y_canon ..)

theorem Can.no_VH (h : Can (V a::H b::p)) : False := by
  cases h with
  | vert _ _ _ _ hs =>
    have he := hs _ _ rfl
    simp only [Y, val] at he
    exact (not_lt.mpr ((val_le p).trans (L_mono (.refl _) (sublist_cons_self ..)))) he

end Path
end Waterman
