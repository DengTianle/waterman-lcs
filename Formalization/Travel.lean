module

public import Formalization.Switches
public import Formalization.Windows

/-!
# Transport between rows of near-optimal cuts (Section 12)

A canonical continuation of either half of an admissible path never
skips different consecutive symbols while facing a fixed letter. A
physical displacement in either word therefore bounds the number of
switches in the other.
-/

@[expose] public section
noncomputable section
open List
namespace Waterman
open Waterman.Path Move

variable {a b : Path} {x y : Word} {p : Input} {i j d h l k s : ℕ} {u : ℝ}

theorem opposite_eq {c e : Bool} (h : 0 < x.length)
    (hc : x.head? ≠ some c) (he : x.head? ≠ some e) : c = e := by
  cases x with
  | nil => simp at h
  | cons z x => cases c <;> cases e <;> cases z <;> simp_all

theorem Path.Can.flips_X (hc : Can (a ++ b)) (hb : 0 < (Y b).length) :
    flips (X a) ≤ 2*(Y a).length ∧
    ∀ c : Bool, (Y (a ++ b)).head? ≠ some c → flips (c::X a) ≤ 2*(Y a).length := by
  induction a with
  | nil => simp [flips]
  | cons t a ih =>
    obtain ⟨hl,he⟩ := ih hc.tail
    rw [cons_append] at hc
    cases hc with
    | diag d _ =>
      simp only [X,Y,length_cons]
      have := flips_cons d (X a)
      exact ⟨by omega,fun c _ ↦ by have := flips_cons c (d::X a); omega⟩
    | horiz d _ hd _ =>
      have ht := he d hd
      refine ⟨ht,?_⟩
      intro c h
      have eq := opposite_eq (x := Y (a ++ b)) (by rw [Y_append,length_append]; omega) h hd
      subst c
      simpa only [X,Y,flips,ite_true,zero_add] using ht
    | vert d _ _ _ _ =>
      simp only [X,Y,length_cons]
      exact ⟨by omega,fun c _ ↦ by have := flips_cons c (X a); omega⟩

theorem Path.Can.flips_Y (hc : Can (a ++ b)) (hb : 0 < (X b).length) :
    flips (Y a) ≤ 2*(X a).length ∧
    ∀ c : Bool, (X (a ++ b)).head? ≠ some c → flips (c::Y a) ≤ 2*(X a).length := by
  induction a with
  | nil => simp [flips]
  | cons t a ih =>
    obtain ⟨hl,he⟩ := ih hc.tail
    rw [cons_append] at hc
    cases hc with
    | diag d _ =>
      simp only [X,Y,length_cons]
      have := flips_cons d (Y a)
      exact ⟨by omega,fun c _ ↦ by have := flips_cons c (d::Y a); omega⟩
    | vert d _ hd _ _ =>
      have ht := he d hd
      refine ⟨ht,?_⟩
      intro c h
      have eq := opposite_eq (x := X (a ++ b)) (by rw [X_append,length_append]; omega) h hd
      subst c
      simpa only [X,Y,flips,ite_true,zero_add] using ht
    | horiz d _ _ _ =>
      simp only [X,Y,length_cons]
      exact ⟨by omega,fun c _ ↦ by have := flips_cons c (Y a); omega⟩

theorem J_flips (p : Input) (hi : i < p.1.length) :
    flips (p.2.take (J p i)) ≤ 2*i ∧
      (J p i < p.2.length → flips (p.1.take i) ≤ 2*J p i) := by
  obtain ⟨a,b,h,ha,hb⟩ := J_visits hi.le
  have hx : p.1 = X a ++ X b := by simpa using congrArg X h
  have hy : p.2 = Y a ++ Y b := by simpa using congrArg Y h
  have hc := can_canon p.1 p.2
  rw [h] at hc
  rw [hx,length_append] at hi
  rw [hx,hy,take_left' ha,take_left' hb,length_append]
  have he := (hc.flips_Y (by omega)).1
  exact ⟨by omega,fun h' ↦ by have := (hc.flips_X (by omega)).1; omega⟩

theorem through_after (p : Input) (i j h l : ℕ) :
    L (p.1.take i) (p.2.take j) + through (after p i j) h l ≤ through p (i+h) (j+l) := by
  have he := L_append (p.1.take i) ((p.1.drop i).take h) (p.2.take j) ((p.2.drop j).take l)
  rw [← take_add,← take_add] at he
  simp only [through,after,drop_drop]
  linarith

theorem transport_forward (hj : j ∈ cuts p i u) (hi : i+h < p.1.length) :
    let d := J (after p i j) h
    j+d ∈ cuts p (i+h) u ∧ flips (win p.2 j d) ≤ 2*h ∧
      (j+d < p.2.length → flips (win p.1 i h) ≤ 2*d) := by
  obtain ⟨hl,hu⟩ := mem_cuts.mp hj
  have hh : h < (after p i j).1.length := by simp [after]; omega
  let d := J (after p i j) h
  have hd : d ≤ p.2.length-j := by simpa [after,d] using J_le (after p i j) h
  obtain ⟨ht,hf⟩ := J_flips _ hh
  refine ⟨mem_cuts.mpr ⟨by change j+d ≤ _; omega,?_⟩,ht,fun h' ↦ hf ?_⟩
  · have e : through (after p i j) h d = L (p.1.drop i) (p.2.drop j) := by
      have e := (J_visits hh.le).through_val (can_canon ..).best
      simp only [Path.input,X_canon,Y_canon,val_canon] at e; exact e
    have he := through_after p i j h d
    rw [e] at he
    exact (sub_le_sub_left he _).trans hu
  · change j+d < _ at h'
    simp only [after,length_drop]
    change d < _
    omega

theorem L_reverse (x y : Word) : L x.reverse y.reverse = L x y := by
  suffices h : ∀ x y : Word, L x y ≤ L x.reverse y.reverse by
    exact le_antisymm (by simpa using h x.reverse y.reverse) (h x y)
  intro x y
  obtain ⟨w,hx,hy,hw⟩ := lcs_spec x y
  simpa only [L,length_reverse,hw,Nat.cast_le] using
    (Nat.cast_le (α := ℝ)).mpr (le_lcs hx.reverse hy.reverse)

def backwards (p : Input) : Input := (p.1.reverse,p.2.reverse)

theorem mem_backwards (hi : i ≤ p.1.length) (hj : j ≤ p.2.length) :
    p.2.length-j ∈ cuts (backwards p) (p.1.length-i) u ↔ j ∈ cuts p i u := by
  simp only [mem_cuts,deficit,through,backwards,length_reverse,take_reverse,drop_reverse,
    Nat.sub_sub_self hi,Nat.sub_sub_self hj,L_reverse]
  simp [hj,add_comm]

theorem transport_backward (hj : j ∈ cuts p i u) (hi : i ≤ p.1.length) (hh : h < i) :
    ∃ d ≤ j, j-d ∈ cuts p (i-h) u ∧ flips ((p.2.take j).reverse.take d) ≤ 2*h ∧
      (0 < j-d → flips ((p.1.take i).reverse.take h) ≤ 2*d) := by
  have hl := (mem_cuts.mp hj).1
  have e := transport_forward ((mem_backwards hi hl).mpr hj)
    (h := h) (by simp [backwards]; omega)
  let d := J (after (backwards p) (p.1.length-i) (p.2.length-j)) h
  change p.2.length-j+d ∈ _ ∧ flips (win _ _ d) ≤ _ ∧ (_ → _ ≤ 2*d) at e
  obtain ⟨he,h₁,h₂⟩ := e
  have hd := (mem_cuts.mp he).1
  change p.2.length-j+d ≤ (backwards p).2.length at hd
  change p.2.length-j+d < (backwards p).2.length → _ at h₂
  rw [show (backwards p).2.length = p.2.length by simp [backwards]] at hd h₂
  refine ⟨d,by omega,?_,?_,?_⟩
  · apply (mem_backwards (by omega : i-h ≤ p.1.length) (by omega : j-d ≤ p.2.length)).mp
    rwa [show p.1.length-(i-h) = p.1.length-i+h by omega,
      show p.2.length-(j-d) = p.2.length-j+d by omega]
  · rw [reverse_take]
    exact h₁
  · rw [reverse_take]
    exact fun e ↦ h₂ (by omega)

end Waterman
