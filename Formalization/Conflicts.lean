module

public import Formalization.Witness

/-!
# Removing overlaps between slabs

A maximal disjoint family charges each remaining row either to a nearby
row or to one of a controlled number of visits to a nearby Y coordinate.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Classical
namespace Waterman.Slab

variable {s m n i : ℕ} {c u : ℝ} {p : Input} {D : Data m → Prop}
    {S T : Finset ℕ} {f : ℕ → Tag m}

def overhead (m s : ℕ) :=
  (2*s+1) + m*((2*(8*s)+1)*visitCap (m+1) (64*s) s)

def visits (p : Input) (u : ℝ) (S : Finset ℕ) (j : ℕ) :=
  S.filter (fun i ↦ j ∈ cuts p i u)

def neighbors (p : Input) (u : ℝ) (S : Finset ℕ) (s : ℕ) (w : Place m) :=
  ballN w.1 s ∪ univ.biUnion (fun a ↦
    (ballN (w.2.1 a) (8*s)).biUnion (visits p u S))

theorem neighbors_card (hs : 0 < s) (hw : ∀ i ∈ S, Witness p u s D i (f i))
    (w : Place m) : (neighbors p u S s w).card ≤ overhead m s := by
  have bound (j : ℕ) : (visits p u S j).card ≤ visitCap (m+1) (64*s) s := by
    rcases (visits p u S j).eq_empty_or_nonempty with e|⟨a,ha⟩
    · simp [e]
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    refine visit_bound (u := u) (by positivity) ((hw a ha).ready.y j ha') ?_
    intro i hi
    obtain ⟨hi,hj⟩ := mem_filter.mp hi
    have h := (hw i hi).ready
    exact ⟨h.inside,h.x,hj,h.stop.2⟩
  refine (card_union_le ..).trans (Nat.add_le_add (ballN_card ..) (card_biUnion_le.trans ?_))
  rw [show ∀ r : ℕ, m*r = ∑ _ : Fin m, r from fun r ↦ by simp]
  apply sum_le_sum
  intro a _
  refine card_biUnion_le.trans ((sum_le_sum fun j _ ↦ bound j).trans ?_)
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (ballN_card ..)

theorem mem_neighbors (hi : i ∈ S) (h : Witness p u s D i (f i))
    (w : Place m) (ha : ¬Away s w (i,f i)) : i ∈ neighbors p u S s w := by
  apply mem_union.mpr
  by_cases he : s ≤ gapN w.1 i
  · right
    have hn : ¬∀ a b, 8*s ≤ gapN (w.2.1 a) ((f i).1 b) := fun hv ↦ ha ⟨he,hv⟩
    push Not at hn
    obtain ⟨a,b,hb⟩ := hn
    exact mem_biUnion.mpr ⟨a,mem_univ _,mem_biUnion.mpr
      ⟨_,mem_ballN.mpr hb.le,mem_filter.mpr ⟨hi,h.desc.lane b⟩⟩⟩
  · exact Or.inl (mem_ballN.mpr (le_of_not_ge he))

theorem DisjointRows.insert (h : DisjointRows s f T)
    (hi : ∀ j ∈ T, Away s (j,f j) (i,f i)) : DisjointRows s f (insert i T) := by
  intro a ha b hb ne
  rcases mem_insert.mp ha with rfl|ha₁ <;> rcases mem_insert.mp hb with rfl|hb₁
  · exact (ne rfl).elim
  · exact (hi b hb₁).symm
  · exact hi a ha₁
  · exact h _ ha₁ _ hb₁ ne

theorem extract (hs : 0 < s) (hw : ∀ i ∈ S, Witness p u s D i (f i)) :
    ∃ T ⊆ S, DisjointRows s f T ∧ S.card ≤ T.card * overhead m s := by
  let C := S.powerset.filter (DisjointRows s f)
  have h₀ : C.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    by simp [DisjointRows]⟩⟩
  obtain ⟨T,hT,ht⟩ := exists_max_image C Finset.card h₀
  obtain ⟨hT,hd⟩ := mem_filter.mp hT
  have h₁ := mem_powerset.mp hT
  refine ⟨T,h₁,hd,?_⟩
  have he : S ⊆ T.biUnion (fun j ↦ neighbors p u S s (j,f j)) := by
    intro i hi
    apply mem_biUnion.mpr
    by_contra! hh
    have ha : ∀ j ∈ T, Away s (j,f j) (i,f i) :=
      fun j hj ↦ by_contra fun e ↦ hh j hj (mem_neighbors hi (hw i hi) _ e)
    have hn : i ∉ T := by
      intro h
      have hh' := (ha i h).1
      simp [gapN] at hh'
      omega
    have hv := ht _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi h₁),hd.insert ha⟩)
    rw [card_insert_of_notMem hn] at hv
    omega
  refine (card_le_card he).trans (card_biUnion_le.trans ((sum_le_sum fun j _ ↦
    neighbors_card hs hw (j,f j)).trans ?_))
  rw [sum_const,smul_eq_mul]

def failed (s : ℕ) (D : Data m → Prop) (u : ℝ) (i : ℕ) (p : Input) :=
  ∃ z, Witness p u s D i z

theorem failed_rows (hm : 0 < m) (hs : 0 < s) (ht : TestBound n s D c)
    (hc : Affordable m s c) (u : ℝ) :
    rows n 0 (failed s D u) ≤ rate s*(↑(2*n+1):ℝ)*overhead m s := by
  rw [rows_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (E_capacity ht hc) (by positivity))
  rw [← Law.E_mul]
  apply Law.E_le
  intro p hp
  let S := markedRows n 0 (failed s D u) p
  have hh : ∀ i ∈ S, ∃ z, Witness p u s D i z := fun _ hi ↦ (mem_marked.mp hi).2
  choose! f hf using hh
  obtain ⟨T,hT,hd,ht⟩ := extract hs hf
  have he := capacity_bound hm hp (fun i hi ↦ hf i (hT hi)) hd
  refine (Nat.cast_le.mpr ht).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right he (by positivity)

end Waterman.Slab
