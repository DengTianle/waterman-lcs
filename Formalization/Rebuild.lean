module

public import Formalization.Restore

/-!
# Padding the selected Y blocks

The intermediate word uses the old X length in each piece, even when
the edited word has a different length. Independent fair bits complete
short prefixes of the fresh second word.
-/

@[expose] public section
noncomputable section
open List
namespace Waterman

variable {B a q n m : ℕ} {x y z w v : Word} {ns : List ℕ}

@[simp] theorem E_refresh_false (z x : Word) (a : Bool) (f : Word → ℝ) :
    (refresh (false::z) (a::x)).E f = (refresh z x).E (fun w ↦ f (a::w)) := by
  simp [refresh,extractBits,scatter]

theorem E_refresh_true (z x : Word) (a : Bool) (f : Word → ℝ) :
    (refresh (true::z) (a::x)).E f = ((refresh z x).E (fun w ↦ f (false::w)) +
      (refresh z x).E (fun w ↦ f (true::w)))/2 := by
  simp [refresh,extractBits,E_succ,scatter]

theorem refresh_keep (v z x : Word) (f : Word → ℝ) :
    (refresh (replicate v.length false ++ z) (v ++ x)).E f =
      (refresh z x).E (fun w ↦ f (v ++ w)) := by
  induction v generalizing f with
  | nil => rfl
  | cons a v ih => simp [replicate_succ,ih]

theorem refresh_change (v z x : Word) (f : Word → ℝ) :
    (refresh (replicate v.length true ++ z) (v ++ x)).E f =
      (U v.length).E fun u ↦ (refresh z x).E (fun w ↦ f (u ++ w)) := by
  induction v generalizing f with
  | nil => simp
  | cons a v ih =>
    rw [length_cons,replicate_succ,cons_append,cons_append,E_refresh_true,ih,ih,E_succ]
    rfl

def supply (a B : ℕ) (c : Bool) (x y : Word) :=
  if c then (U (a-B)).map (fun u ↦ y.take a ++ u) else Law.point x

theorem supply_uniform (a B : ℕ) (x : Word) (f : Word → ℝ) :
    (U B).E (fun y ↦ (supply a B true x y).E f) = (U a).E f := by
  have e (y : Word) (hy : y ∈ (U B).supp) : y.take a = win y 0 (min a B) := by
    rw [win,drop_zero,← take_take,take_of_length_le (mem_U.mp hy).le]
  have he := E_window (show 0+min a B ≤ B by simp)
    (fun v ↦ (U (a-B)).E (fun u ↦ f (v ++ u)))
  have hg : min a B + (a-B) = a := by omega
  rw [← E_append,hg] at he
  refine Eq.trans ?_ he
  apply Law.E_congr
  intro y hy
  simp [supply,e y hy]

def rebuild (B : ℕ) : List ℕ → Word → Word → Word → Law Word
  | a::ns, c::z, x, y =>
    (supply a B c (x.take a) (y.take B)).bind fun v ↦
      (rebuild B ns z (x.drop a) (y.drop B)).map (v ++ ·)
  | _, _, _, _ => Law.point []

theorem rebuild_cons (hx : v.length = a) (hy : w.length = B) (ns : List ℕ) (c : Bool)
    (z x y : Word) :
    rebuild B (a::ns) (c::z) (v ++ x) (w ++ y) =
      (supply a B c v w).bind fun t ↦ (rebuild B ns z x y).map (t ++ ·) := by
  rw [rebuild,take_left' hx,take_left' hy,drop_left' hx,drop_left' hy]

theorem rebuild_uniform (hz : z.length = ns.length) (hx : x.length = ns.sum)
    (B : ℕ) (f : Word → ℝ) :
    (U (B*ns.length)).E (fun y ↦ (rebuild B ns z x y).E f) = (refresh (mask ns z) x).E f := by
  induction ns generalizing x z f with
  | nil =>
    simp at hz hx
    simp [hz,hx,refresh,mask,rebuild,scatter]
  | cons a ns ih =>
    cases z with
    | nil => simp at hz
    | cons c z =>
      have he : a ≤ x.length := by rw [hx,sum_cons]; omega
      let v := x.take a
      let w := x.drop a
      have hv : v.length = a := by simp [v,min_eq_left he]
      have hw : w.length = ns.sum := by simp [w,hx]
      have hex : x = v ++ w := (take_append_drop _ _).symm
      have ht := ih (x := w) (z := z) (Nat.succ.inj hz) hw
      rw [length_cons,Nat.mul_succ,Nat.add_comm,E_append,hex,mask_cons]
      let g := fun t : Word ↦ (refresh (mask ns z) w).E (fun u ↦ f (t ++ u))
      have e (y : Word) (hy : y ∈ (U B).supp) :
          (U (B*ns.length)).E (fun b ↦ (rebuild B (a::ns) (c::z) (v ++ w) (y ++ b)).E f) =
          (supply a B c v y).E g := by
        simp only [rebuild_cons hv (mem_U.mp hy),Law.E_bind,Law.E_map]
        rw [Law.comm]
        exact Law.E_congr _ fun t _ ↦ ht (fun u ↦ f (t ++ u))
      rw [Law.E_congr _ e]
      cases c with
      | false =>
        rw [show replicate a false = _ from congrArg (fun n ↦ replicate n false) hv.symm,
          refresh_keep]
        exact Law.E_const _ _
      | true =>
        rw [supply_uniform,← hv,refresh_change]

def interim (m B q : ℕ) (k : Input → Law Word) (coins : Law Word) :=
  (pair m (B*q)).bind fun p ↦ (k p).bind fun y ↦ coins.bind fun z ↦
    rebuild B (splitSizes B q p) z p.1 y

theorem interim_eq {k : Input → Law Word} {ε : ℝ} (S : Scheme) (hq : 0 < q)
    (h : FreshY m B (S.l*q) k ε) :
    interim m B (S.l*q) k (S.draw q) = S.stirred B m q := by
  ext f
  rw [Scheme.E_stirred,interim,Law.E_bind]
  have ht := h.E (fun a y ↦ (S.draw q).E (fun z ↦ (rebuild B a.2 z a.1 y).E f))
  refine Eq.trans ht ?_
  apply Law.E_congr
  intro p hp
  rw [Law.comm]
  apply Law.E_congr
  intro z hz
  obtain ⟨hl,hs⟩ := splitSizes_spec (Nat.mul_pos S.pos hq) (mem_pair.mp hp).2
  have hv := rebuild_uniform ((S.count_draw q _ hz).trans hl.symm) hs.symm B f
  rw [hl] at hv
  exact hv

end Waterman
