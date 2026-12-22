module

public import Formalization.Rebuild

/-!
# Initial vertical skips and net room to copy

For a nonempty X piece the initial vertical steps avoid its first bit.
The cost is bounded by the sum of two truncated waiting times on Y alone.
The marginal of a pooled Y block is exactly uniform.
-/

@[expose] public section
noncomputable section
open Real Filter List
namespace Waterman
open Waterman.Path

variable {B n m q j : ℕ} {ρ β : ℝ} {p : Input} {A : Pieces} {x y : Word}

def waits (a : Bool) : Word → ℝ
  | [] => 0
  | b::x => if b = a then 0 else 1 + waits a x

def penalty (y : Word) := waits false y + waits true y

theorem waits_nonneg (a : Bool) (y : Word) : 0 ≤ waits a y := by
  induction y with
  | nil => exact le_rfl
  | cons b y ih =>
    rw [waits]
    split <;> linarith

theorem waits_ge {a : Bool} (hj : j ≤ y.length) (h : a ∉ y.take j) :
    (j:ℝ) ≤ waits a y := by
  induction j generalizing y with
  | zero => simpa using waits_nonneg a y
  | succ j ih =>
    cases y with
    | nil => simp at hj
    | cons b y =>
      simp at h
      rw [waits,ite_eq_right (Ne.symm h.1),Nat.cast_succ,add_comm]
      exact add_le_add_right (ih (Nat.le_of_succ_le_succ hj) h.2) _

theorem E_waits (a : Bool) (n : ℕ) : (U n).E (waits a) ≤ 1 := by
  induction n with
  | zero => simp [waits]
  | succ n ih =>
    rw [E_succ]
    cases a <;> simp [waits,Law.E_add] <;> linarith

theorem E_penalty (n : ℕ) : (U n).E penalty ≤ 2 := by
  unfold penalty
  rw [Law.E_add]
  linarith [E_waits true n,E_waits false n]

theorem lead_penalty (h : p.1 ≠ []) :
    ((canon p.1 p.2).lead:ℝ) ≤ penalty p.2 := by
  obtain ⟨a,w,e⟩ := List.exists_cons_of_ne_nil h
  have hg := (can_canon p.1 p.2).lead_avoids (c := a) (by simp [e])
  have he := waits_ge (lead_le _) hg
  rw [Y_canon] at he
  cases a
  · exact le_add_of_le_of_nonneg he (waits_nonneg ..)
  · exact le_add_of_nonneg_of_le (waits_nonneg ..) he

def sliceSum (B : ℕ) (f : Word → ℝ) : ℕ → Word → ℝ
  | 0, _ => 0
  | q+1, y => f (y.take B) + sliceSum B f q (y.drop B)

theorem sliceSum_eq (f : Word → ℝ) (h : ∀ p ∈ A, p.2.length = B) :
    (A.map (fun p ↦ f p.2)).sum = sliceSum B f A.length (join A).2 := by
  induction A with
  | nil => rfl
  | cons p A ih =>
    have hp := h p mem_cons_self
    rw [map_cons,sum_cons,ih (fun x hx ↦ h _ (mem_cons_of_mem _ hx)),length_cons,join_cons,
      concat,sliceSum]
    simp only [take_left' hp,drop_left' hp]

theorem E_sliceSum (B q : ℕ) (f : Word → ℝ) :
    (U (B*q)).E (sliceSum B f q) = q*(U B).E f := by
  induction q with
  | zero => simp [sliceSum]
  | succ q ih =>
    rw [Nat.mul_succ,Nat.add_comm,E_append]
    have he (x : Word) (hx : x ∈ (U B).supp) :
        (U (B*q)).E (fun y ↦ sliceSum B f (q+1) (x ++ y)) = f x + q*(U B).E f := by
      simp only [sliceSum,take_left' (mem_U.mp hx),drop_left' (mem_U.mp hx),
        Law.E_add,Law.E_const,ih]
    rw [Law.E_congr _ he,Law.E_add,Law.E_const,Nat.cast_succ]
    ring

theorem pooled_y (hq : 0 < q) (m B : ℕ) :
    (pooled m B q).map Prod.snd = U B := by
  ext f
  apply mul_left_cancel₀ (Nat.cast_pos (α := ℝ) |>.mpr hq).ne'
  rw [Law.E_map,E_pooled hq,← E_sliceSum,← (U m).E_const ((U _).E _),E_pair]
  apply Law.E_congr
  intro x _
  apply Law.E_congr
  intro y hy
  have g := division_blocks (w := (x,y)) hq (b := B) (mem_U.mp hy)
  rw [sliceSum_eq f (fun _ h ↦ g.width h),g.count,join_blocks hq (mem_U.mp hy)]

def gain (p : Input) := room p - penalty p.2

theorem pooled_gain (hr : 0 < ρ) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ B : ℕ in atTop, ∀ q m : ℕ, 0 < q → Band ρ m (B*q) →
      4*β*B ≤ (pooled m B q).E gain := by
  obtain ⟨β,hβ,h⟩ := pooled_room hr
  refine ⟨β,hβ,?_⟩
  filter_upwards [h,eventually_absorb 2 hβ] with B hB hb q m hq hm
  unfold gain
  rw [Law.E_sub,Law.E_map_eq (pooled_y hq m B) penalty]
  linarith [hB q m hq hm,E_penalty B]

end Waterman
