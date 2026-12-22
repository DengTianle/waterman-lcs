module

public import Formalization.Concentration
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Independent words of prescribed lengths

We index the words by the lanes of a slab. Each can be split at a
different deterministic location. We also record bounded differences
with a separate per-bit cost in each lane.
-/

@[expose] public section
noncomputable section
open Real Finset
namespace Waterman

abbrev Bundle (m : ℕ) := Fin m → Word
abbrev Widths (m : ℕ) := Fin m → ℕ

def prepend {α : Type} {m : ℕ} (a : α) (v : Fin m → α) : Fin (m+1) → α :=
  Fin.cons (α := fun _ ↦ α) a v

@[simp] theorem prepend_zero {α : Type} {m : ℕ} (a : α) (v : Fin m → α) :
    prepend a v 0 = a := Fin.cons_zero ..

@[simp] theorem prepend_succ {α : Type} {m : ℕ} (a : α) (v : Fin m → α) (i : Fin m) :
    prepend a v i.succ = v i := Fin.cons_succ ..

theorem prepend_eta {α : Type} {m : ℕ} (v : Fin (m+1) → α) :
    prepend (v 0) (fun i ↦ v i.succ) = v := Fin.cons_self_tail v

def draw : {m : ℕ} → Widths m → Law (Bundle m)
  | 0, _ => Law.point (fun _ ↦ [])
  | m+1, v => ((U (v 0)).prod (draw (m := m) (fun i ↦ v i.succ))).map
    (fun p ↦ prepend p.1 p.2)

variable {m n k : ℕ} {v u : Widths m} {y : Bundle m}

@[simp] theorem E_draw_zero (v : Widths 0) (f : Bundle 0 → ℝ) :
    (draw v).E f = f (fun _ ↦ []) := rfl

theorem E_draw_succ (v : Widths (m+1)) (f : Bundle (m+1) → ℝ) :
    (draw v).E f = (U (v 0)).E fun w ↦ (draw (fun i ↦ v i.succ)).E fun z ↦ f (prepend w z) :=
  rfl

@[simp] theorem mem_draw : y ∈ (draw v).supp ↔ ∀ a, (y a).length = v a := by
  induction m with
  | zero =>
    rw [draw,Law.mem_point]
    exact iff_of_true (Subsingleton.elim ..) (fun a ↦ Fin.elim0 a)
  | succ m ih =>
    rw [draw,Law.mem_map]
    constructor
    · rintro ⟨⟨w,z⟩,h,rfl⟩
      obtain ⟨hw,hz⟩ := Law.mem_prod .. |>.mp h
      have he := ih.mp hz
      intro a
      refine Fin.cases ?_ (fun b ↦ ?_) a
      · exact mem_U.mp hw
      · exact he b
    · intro h
      exact ⟨(y 0,fun i ↦ y i.succ), (Law.mem_prod ..).mpr
        ⟨mem_U.mpr (h 0), ih.mpr (fun a ↦ h a.succ)⟩,prepend_eta _⟩

theorem E_lane (v : Widths m) (a : Fin m) (f : Word → ℝ) :
    (draw v).E (fun y ↦ f (y a)) = (U (v a)).E f := by
  induction m with
  | zero => exact Fin.elim0 a
  | succ m ih =>
    rw [E_draw_succ]
    refine Fin.cases ?_ (fun b ↦ ?_) a
    · simp
    · simp only [prepend_succ,Law.E_const,ih]

theorem E_two_lanes (v : Widths m) (a b : Fin m) (h : a ≠ b) (f g : Word → ℝ) :
    (draw v).E (fun y ↦ f (y a)*g (y b)) = (U (v a)).E f * (U (v b)).E g := by
  induction m with
  | zero => exact Fin.elim0 a
  | succ m ih =>
    rw [E_draw_succ]
    revert h
    refine Fin.cases ?_ (fun i ↦ ?_) a
    · refine Fin.cases ?_ (fun j _ ↦ ?_) b
      · exact fun h ↦ (h rfl).elim
      · simp only [prepend_zero,prepend_succ,Law.mul_E,E_lane,Law.E_mul]
    · refine Fin.cases ?_ (fun j h ↦ ?_) b
      · intro _
        simp only [prepend_zero,prepend_succ,Law.E_mul,E_lane,Law.mul_E]
      · simp only [prepend_succ,Law.E_const]
        exact ih _ i j (fun e ↦ h (congrArg Fin.succ e))

def front (v : Widths m) (y : Bundle m) : Bundle m := fun i ↦ (y i).take (v i)
def back (v : Widths m) (y : Bundle m) : Bundle m := fun i ↦ (y i).drop (v i)

theorem E_draw_split (h : ∀ i, u i ≤ v i) (f : Bundle m → Bundle m → ℝ) :
    (draw v).E (fun y ↦ f (front u y) (back u y)) =
      (draw u).E fun a ↦ (draw (fun i ↦ v i-u i)).E fun b ↦ f a b := by
  induction m with
  | zero =>
    simp only [E_draw_zero]
    congr 1 <;> exact Subsingleton.elim ..
  | succ m ih =>
    rw [E_draw_succ,E_split (h 0),E_draw_succ]
    apply Law.E_congr
    intro x hx
    simp only [E_draw_succ (fun i ↦ v i-u i)]
    conv_rhs => rw [Law.comm]
    apply Law.E_congr
    intro w _
    rw [← ih (v := fun i ↦ v i.succ) (u := fun i ↦ u i.succ) (fun i ↦ h i.succ)
      (fun a b ↦ f (prepend x a) (prepend w b))]
    apply Law.E_congr
    intro y _
    congr 1
    · funext a
      refine Fin.cases ?_ (fun i ↦ rfl) a
      simp only [front,prepend_zero,← mem_U.mp hx,List.take_left]
    · funext a
      refine Fin.cases ?_ (fun i ↦ rfl) a
      simp only [back,prepend_zero,← mem_U.mp hx,List.drop_left]

theorem subG_draw (v : Widths m) (f : Bundle m → ℝ) (d : Fin m → ℝ)
    (h : ∀ i y, BitLip (v i) (fun w ↦ f (Function.update y i w)) (d i)) :
    SubG (draw v) f (∑ i, v i*(d i)^2) := by
  induction m with
  | zero => intro s; simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    refine SubG.prod (μ := U (v 0)) (ν := draw (fun i ↦ v i.succ))
      (g := fun w y ↦ f (prepend w y)) ?_ ?_
    · apply BitLip.subG
      apply bitLip_E (g := fun y w ↦ f (prepend w y))
      intro y _
      simpa only [prepend,Fin.update_cons_zero] using h 0 (prepend [] y)
    · intro w _
      apply ih (fun i ↦ v i.succ) (fun y ↦ f (prepend w y)) (fun i ↦ d i.succ)
      intro i y
      simpa only [prepend,Fin.cons_update] using h i.succ (prepend w y)

end Waterman
