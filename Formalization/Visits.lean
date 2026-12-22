module

public import Formalization.Routes
public import Mathlib.Combinatorics.Pigeonhole

/-!
# Counting repeated visits to a single physical cut

There is a dense subinterval with at most a 256th of the original
diameter. A distant endpoint supplies a new candidate outside the range
already accounted for by this subinterval. The induction counts rows,
so it requires no alignment shared by distinct rows.
-/

@[expose] public section
noncomputable section
open Finset
namespace Waterman

variable {S Z W : Finset ℕ} {p : Input} {d n r s m H B i j : ℕ} {u : ℝ}

def Apart (Z : Finset ℕ) (d : ℕ) := ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → d ≤ gapN i j

def Packed (S : Finset ℕ) (m d : ℕ) : Prop :=
  ∃ Z ⊆ S, Z.card = m ∧ Apart Z d

theorem Apart.subset (h : Apart Z d) (he : W ⊆ Z) : Apart W d :=
  fun i hi j hj ↦ h i (he hi) j (he hj)

theorem Apart.insert (h : Apart Z d) (hi : ∀ j ∈ Z, d ≤ gapN i j) :
    Apart (insert i Z) d := by
  intro a ha b hb ne
  rcases mem_insert.mp ha with rfl|ha₁ <;> rcases mem_insert.mp hb with rfl|hb₁
  · exact (ne rfl).elim
  · exact hi b hb₁
  · rw [gapN_comm]; exact hi a ha₁
  · exact h _ ha₁ _ hb₁ ne

/-- A dense smaller set with an endpoint of the old set far from it.
The distance to that endpoint dominates the new diameter by a factor of 128. -/
theorem distant_point (hc : 256*r < S.card) :
    ∃ T ⊆ S, r < T.card ∧ ∀ i ∈ T, ∃ l ∈ S,
      S.card ≤ 2*gapN i l + 1 ∧ ∀ a ∈ T, 128*gapN i a ≤ gapN i l := by
  have hne : S.Nonempty := card_pos.mp (by omega)
  let lo := S.min' hne
  let hi := S.max' hne
  let L := hi-lo+1
  have hb (x : ℕ) (hx : x ∈ S) : lo ≤ x ∧ x ≤ hi :=
    ⟨S.min'_le x hx,S.le_max' x hx⟩
  have hl : lo ≤ hi := (hb _ (S.min'_mem hne)).2
  have hs : S.card ≤ L := by
    have e : S ⊆ Icc lo hi := fun x hx ↦ mem_Icc.mpr (hb x hx)
    have h := card_le_card e
    rw [Nat.card_Icc] at h
    unfold L; omega
  let f := fun x ↦ 256*(x-lo)/L
  have hf (x : ℕ) (hx : x ∈ S) : f x ∈ range 256 := by
    have := hb x hx
    rw [mem_range]
    apply (Nat.div_lt_iff_lt_mul (show 0 < L by unfold L; omega)).mpr
    unfold L
    omega
  obtain ⟨b,_,hb'⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (n := r) hf (by simpa)
  refine ⟨_,filter_subset _ _,hb',?_⟩
  intro i hI
  obtain ⟨hI,hi'⟩ := mem_filter.mp hI
  have e : ∃ l ∈ S, hi-lo ≤ 2*gapN i l := by
    have := hb i hI
    rcases le_total (hi-i) (i-lo) with he|he
    · exact ⟨lo,S.min'_mem hne,by unfold gapN; omega⟩
    · exact ⟨hi,S.max'_mem hne,by unfold gapN; omega⟩
  obtain ⟨l,hl',he⟩ := e
  refine ⟨l,hl',by unfold L at hs; omega,?_⟩
  intro a ha
  obtain ⟨ha,ha'⟩ := mem_filter.mp ha
  have hbin (x : ℕ) (hx : f x = b) :
      b*L ≤ 256*(x-lo) ∧ 256*(x-lo) < b*L+L := by
    rw [← hx]
    refine ⟨Nat.div_mul_le_self ..,?_⟩
    have h := Nat.lt_mul_div_succ (256*(x-lo)) (show 0 < L by unfold L; omega)
    rwa [Nat.mul_comm L,Nat.succ_mul _ L] at h
  have h₁ := hbin i hi'
  have h₂ := hbin a ha'
  have h₃ := hb i hI
  have h₄ := hb a ha
  have : 256*gapN i a < L := by unfold gapN; omega
  unfold L at this
  omega

def visitCap (m d H : ℕ) := 256^m * (64*(d+H+1))

theorem visits_packed (hd : 0 < d) (hy : Ordinary p.2 j H)
    (h : ∀ i ∈ S, Inside p i u ∧ Ordinary p.1 i H ∧ j ∈ cuts p i u)
    (hc : visitCap m d H < S.card) :
    ∃ i ∈ S, ∃ Z ⊆ cuts p i u, Z.card = m ∧ Apart Z d ∧
      ∀ z ∈ Z, ∃ a ∈ S, gapN j z ≤ 8*gapN i a + H := by
  induction m generalizing S with
  | zero =>
    obtain ⟨i,hi⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hc)
    exact ⟨i,hi,∅,empty_subset _,rfl,by simp [Apart],by simp⟩
  | succ m ih =>
    have ht : 256*visitCap m d H < S.card := by
      simpa only [visitCap,pow_succ',mul_assoc] using hc
    obtain ⟨T,hT,hc',hf⟩ := distant_point ht
    obtain ⟨i,hi,Z,hZ,hz,he,hg⟩ := ih (fun i hi ↦ h i (hT hi)) hc'
    obtain ⟨l,hl,hsize,hl'⟩ := hf i hi
    have h₀ : 64*(d+H+1) ≤ visitCap (m+1) d H :=
      Nat.le_mul_of_pos_left _ (by positivity)
    have hm : H ≤ gapN l i := by rw [gapN_comm]; omega
    obtain ⟨hl₁,hl₂,hj⟩ := h l hl
    obtain ⟨v,hv,hu,hb⟩ := travel_bounds hl₁.lt.le hj (h _ (hT hi)).1 hl₂ hy
    specialize hb hm
    rw [gapN_comm l i] at hu hb
    have hsep (z : ℕ) (hw : z ∈ Z) : d ≤ gapN v z := by
      obtain ⟨a,ha,he'⟩ := hg z hw
      have h₁ := gapN_triangle j z v
      rw [gapN_comm z v] at h₁
      have := hl' a ha
      omega
    have hne : v ∉ Z := fun e ↦ by have := hsep v e; simp [gapN] at this; omega
    refine ⟨i,hT hi,insert v Z,insert_subset hv hZ,by rw [card_insert_of_notMem hne,hz],
      he.insert hsep,?_⟩
    intro z h
    rcases mem_insert.mp h with rfl|hm
    · exact ⟨l,hl,hu⟩
    · obtain ⟨a,ha,hh⟩ := hg z hm
      exact ⟨a,hT ha,hh⟩

/-- On any family of rows with too few separated candidates, a Y cut can
be reused only a bounded number of times. -/
theorem visit_bound (hd : 0 < d) (hy : Ordinary p.2 j H)
    (h : ∀ i ∈ S, Inside p i u ∧ Ordinary p.1 i H ∧ j ∈ cuts p i u ∧
      ¬Packed (cuts p i u) m d) : S.card ≤ visitCap m d H := by
  by_contra! he
  obtain ⟨i,hi,Z,hZ,hz,hp,_⟩ := visits_packed hd hy
    (fun i hi ↦ ⟨(h i hi).1,(h i hi).2.1,(h i hi).2.2.1⟩) he
  exact (h i hi).2.2.2 ⟨Z,hZ,hz,hp⟩

end Waterman
