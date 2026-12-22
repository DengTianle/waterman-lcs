module

public import Formalization.Travel

/-!
# Physical movement and usable paths across a slab

At the destination row, excluding the two end cuts guarantees that
transport in either direction ends before exhausting Y. The upper bound on
Y movement, used for the whole slab, needs no such condition.
-/

@[expose] public section
noncomputable section
open List
namespace Waterman
open Waterman.Path

variable {p : Input} {i j d h l k s r : ℕ} {u : ℝ}

structure Inside (p : Input) (i : ℕ) (u : ℝ) : Prop where
  pos : 0 < i
  lt : i < p.1.length
  left : 0 ∉ cuts p i u
  right : p.2.length ∉ cuts p i u

theorem Inside.bounds (hi : Inside p i u) (hj : j ∈ cuts p i u) :
    0 < j ∧ j < p.2.length := by
  have ht := (mem_cuts.mp hj).1
  exact ⟨Nat.pos_of_ne_zero (fun e ↦ hi.left (e ▸ hj)),
    lt_of_le_of_ne ht (fun e ↦ hi.right (e ▸ hj))⟩

theorem travel_bounds (hi : i ≤ p.1.length) (hj : j ∈ cuts p i u) (hl : Inside p l u)
    (hx : Ordinary p.1 i s) (hy : Ordinary p.2 j r) :
    ∃ d ∈ cuts p l u, gapN j d ≤ 8*gapN i l+r ∧
      (s ≤ gapN i l → gapN i l ≤ 8*gapN j d) := by
  have h₀ := hl.pos
  have h₁ := hl.lt
  have h₂ := (mem_cuts.mp hj).1
  rcases le_total i l with e|e
  · have ht := transport_forward (h := l-i) hj (by omega)
    let v := J (after p i j) (l-i)
    change j+v ∈ cuts p (i+(l-i)) u ∧ flips (win p.2 j v) ≤ _ ∧
      (j+v < p.2.length → _ ≤ 2*v) at ht
    rw [Nat.add_sub_of_le e] at ht
    obtain ⟨hc,hv,hw⟩ := ht
    have hb := (hl.bounds hc).2
    have hg := hw hb
    refine ⟨j+v,hc,?_,?_⟩
    · unfold gapN
      by_cases hr : r ≤ v
      · have := hy.right hr hb.le; omega
      · omega
    · unfold gapN
      intro h
      have := hx.right (show s ≤ l-i by omega) (by omega)
      omega
  · obtain ⟨v,hv,hc,ht,hw⟩ := transport_backward (h := i-l) hj hi (by omega)
    rw [Nat.sub_sub_self e] at hc
    have hb := (hl.bounds hc).1
    have hg := hw hb
    refine ⟨j-v,hc,?_,?_⟩
    · unfold gapN
      by_cases hr : r ≤ v
      · have := hy.left hr hv h₂; omega
      · omega
    · unfold gapN
      intro h
      have := hx.left (show s ≤ i-l by omega) (by omega) hi
      omega

theorem segment_after {y : Word} (hj : j ∈ cuts p i u) (hi : i ≤ p.1.length)
    (hv : Segment (after p i j) h k 0 y) :
    Segment p (i+h) k u y := by
  obtain ⟨hl,hu⟩ := mem_cuts.mp hj
  obtain ⟨a,b,he,hv⟩ := hv
  simp only [after,sub_zero,drop_drop] at he hv
  refine ⟨p.2.take j ++ a,b,?_,?_⟩
  · rw [append_assoc,append_assoc,← append_assoc a,← he,take_append_drop]
  · have hm := L_append (p.1.take i) ((p.1.drop i).take h) (p.2.take j) a
    rw [← take_add] at hm
    rw [show win p.1 (i+h) k = win (p.1.drop i) h k by simp [win],Nat.add_assoc]
    unfold deficit through at hu
    linarith only [hv,hm,hu]

/-- A single path gives consistent Y assignments for all grids in a slab. -/
structure Route (p : Input) (i j s : ℕ) (u : ℝ) (f : ℕ → ℕ) : Prop where
  mono : Monotone f
  bound : ∀ h ≤ s, f h ≤ 8*s
  segment : ∀ h k, 0 < k → h+k ≤ s →
    Segment p (i+h) k u (win p.2 (j+f h) (f (h+k)-f h))

theorem route_exists (hj : j ∈ cuts p i u) (hi : i+s < p.1.length) (hy : Ordinary p.2 j s) :
    ∃ f, Route p i j s u f := by
  let w := after p i j
  refine ⟨J w,J_mono w,?_,?_⟩
  · intro h hh
    have he := (transport_forward (h := h) hj (by omega)).2.1
    have ht := J_le w h
    have hl := (mem_cuts.mp hj).1
    change flips (win p.2 j (J w h)) ≤ _ at he
    rw [show w.2 = p.2.drop j from rfl,length_drop] at ht
    by_cases e : s ≤ J w h
    · have := hy.right e (by omega); omega
    · omega
  · intro h k hk hh
    have ht : h+k ≤ w.1.length := by simp [w,after]; omega
    have he := (J_visits (p := w) (i := h) (by omega)).segment (J_visits ht) hk
      (u := 0) (by simp)
    simp only [Path.input,X_canon,Y_canon,Prod.mk.eta] at he
    have e : win w.2 (J w h) (J w (h+k)-J w h) =
        win p.2 (j+J w h) (J w (h+k)-J w h) := by
      change win (p.2.drop j) _ _ = _
      simp [win]
    rw [e] at he
    exact segment_after hj (by omega) he

theorem win_nested {x : Word} (h : i+k ≤ s) (j : ℕ) :
    win (win x j s) i k = win x (j+i) k := by
  simp only [win,drop_take,drop_drop,take_take,min_eq_left (show k ≤ s-i by omega)]

end Waterman
