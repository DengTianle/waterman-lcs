module

public import Formalization.Visits

/-!
# A last scale and a description of a slab

Use the largest integer s at which a row still has m+1 cuts separated
by 32s. At most one of these can be too close to the right boundary.
At twice the spacing a maximal separated set supplies at most m centers
covering every possible cut of this row.
-/

@[expose] public section
noncomputable section
open Finset
namespace Waterman

variable {Z S : Finset ℕ} {p : Input} {B d s m n i j r : ℕ} {u : ℝ}

def ballN (i r : ℕ) := Icc (i-r) (i+r)

@[simp] theorem mem_ballN : j ∈ ballN i r ↔ gapN i j ≤ r := by
  rw [ballN,mem_Icc,gapN]
  omega

theorem ballN_card (i r : ℕ) : (ballN i r).card ≤ 2*r+1 := by
  rw [ballN,Nat.card_Icc]
  omega

theorem Packed.room (h : Packed S (m+1) d) (he : ∀ z ∈ S, z ≤ n) :
    m*d ≤ n := by
  obtain ⟨Z,hZ,hc,hsep⟩ := h
  let f := fun z ↦ Ico z (z+d)
  have hf : (Z : Set ℕ).PairwiseDisjoint f := by
    intro a ha b hb ne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨_,_⟩ := mem_Ico.mp hx
    obtain ⟨_,_⟩ := mem_Ico.mp hy
    have ht := hsep a ha b hb ne
    unfold gapN at ht
    omega
  have ht : Z.biUnion f ⊆ range (n+d) := by
    intro x hx
    obtain ⟨z,hz,hx⟩ := mem_biUnion.mp hx
    obtain ⟨_,_⟩ := mem_Ico.mp hx
    have := he z (hZ hz)
    apply mem_range.mpr
    omega
  have hv := card_le_card ht
  rw [card_biUnion hf,card_range] at hv
  simp only [f,Nat.card_Ico,Nat.add_sub_cancel_left,sum_const,smul_eq_mul,hc,
    Nat.succ_mul] at hv
  omega

theorem not_packed_cover (h : ¬Packed S (m+1) d) :
    ∃ Z ⊆ S, Z.card ≤ m ∧ ∀ j ∈ S, ∃ a ∈ Z, gapN a j ≤ d := by
  classical
  let F := S.powerset.filter (fun Z ↦ Apart Z d)
  have he : F.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Apart]⟩⟩
  obtain ⟨Z,hZ,hmax⟩ := exists_max_image F Finset.card he
  obtain ⟨hs,hg⟩ := mem_filter.mp hZ
  have hz := mem_powerset.mp hs
  refine ⟨Z,hz,?_,?_⟩
  · by_contra! he'
    obtain ⟨W,hW,hw⟩ := exists_subset_card_eq he'
    exact h ⟨W,hW.trans hz,hw,hg.subset hW⟩
  · intro j hj
    by_contra! he'
    have hn : j ∉ Z := fun h ↦ by have := he' j h; simp [gapN] at this
    have hp : insert j Z ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hj hz),
      hg.insert (fun a ha ↦ by rw [gapN_comm]; exact (he' a ha).le)⟩
    have hh := hmax _ hp
    rw [card_insert_of_notMem hn] at hh
    omega

theorem packed_of_card (h : m*(2*d+1) < S.card) : Packed S (m+1) d := by
  by_contra hn
  obtain ⟨Z,_,hz,hc⟩ := not_packed_cover hn
  have he : S ⊆ Z.biUnion (fun z ↦ ballN z d) := by
    intro j hj
    obtain ⟨a,ha,h⟩ := hc _ hj
    exact mem_biUnion.mpr ⟨a,ha,mem_ballN.mpr h⟩
  have hl := (card_le_card he).trans (card_biUnion_le.trans
    (sum_le_sum fun z _ ↦ ballN_card z d))
  simp only [sum_const,smul_eq_mul] at hl
  exact not_lt.mpr (hl.trans (Nat.mul_le_mul_right _ hz)) h

def Stop (p : Input) (u : ℝ) (m s i : ℕ) : Prop :=
  Packed (cuts p i u) (m+1) (32*s) ∧ ¬Packed (cuts p i u) (m+1) (64*s)

theorem stop_exists (hm : 0 < m) (hB : 0 < B)
    (he : m*(2*(32*B)+1) < (cuts p i u).card) : ∃ s ≥ B, Stop p u m s i := by
  classical
  let ok := fun s ↦ Packed (cuts p i u) (m+1) (32*s)
  have bound (s : ℕ) (h : ok s) : s ≤ p.2.length := by
    have ht := Packed.room h (fun _ h ↦ (mem_cuts.mp h).1)
    have := Nat.le_mul_of_pos_left (32*s) hm
    omega
  have h : ok B := packed_of_card he
  let s := Nat.findGreatest ok p.2.length
  have hb : B ≤ s := Nat.le_findGreatest (bound B h) h
  refine ⟨s,hb,Nat.findGreatest_spec (bound B h) h,?_⟩
  intro h'
  have ht : ok (2*s) := by unfold ok; rwa [← Nat.mul_assoc]
  exact Nat.findGreatest_is_greatest (show s < 2*s by omega) (bound _ ht) ht

/-- Lanes and auxiliary cover centers. Only the lanes are input to tests. -/
abbrev Tag (m : ℕ) := (Fin m → ℕ) × (Fin m → ℕ)
abbrev Place (m : ℕ) := ℕ × Tag m

structure Describes (p : Input) (u : ℝ) (s i : ℕ) (z : Tag m) : Prop where
  lane : ∀ a, z.1 a ∈ cuts p i u
  fit : ∀ a, z.1 a + 8*s ≤ p.2.length
  apart : ∀ a b, a ≠ b → 32*s ≤ gapN (z.1 a) (z.1 b)
  center : ∀ a, z.2 a ∈ cuts p i u
  cover : ∀ j ∈ cuts p i u, ∃ a, gapN (z.2 a) j ≤ 64*s

theorem Stop.describe (h : Stop p u m s i) :
    ∃ z : Tag m, Describes p u s i z := by
  obtain ⟨Z,hZ,hc,ha⟩ := h.1
  let E := Z.filter (fun j ↦ p.2.length < j+8*s)
  have he : E.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha' b hb'
    obtain ⟨ha',he⟩ := mem_filter.mp ha'
    obtain ⟨hb',he'⟩ := mem_filter.mp hb'
    have h₁ := (mem_cuts.mp (hZ ha')).1
    have h₂ := (mem_cuts.mp (hZ hb')).1
    by_contra ne
    have ht := ha _ ha' _ hb' ne
    unfold gapN at ht
    omega
  have hdiff := card_le_card_sdiff_add_card (s := Z) (t := E)
  obtain ⟨W,hW,hw⟩ := exists_subset_card_eq (show m ≤ (Z \ E).card by omega)
  obtain ⟨V,hV,hv,hcov⟩ := not_packed_cover h.2
  obtain ⟨R,hR,hR',hr⟩ := exists_subsuperset_card_eq hV hv (by
    have := card_le_card hZ
    omega)
  let f := (W.equivFinOfCardEq hw).symm
  let g := (R.equivFinOfCardEq hr).symm
  refine ⟨(fun a ↦ (f a).val,fun a ↦ (g a).val),
    fun a ↦ hZ (mem_sdiff.mp (hW (f a).property)).1,?_,?_,
    fun a ↦ hR' (g a).property,?_⟩
  · intro a
    obtain ⟨hz,hn⟩ := mem_sdiff.mp (hW (f a).property)
    exact le_of_not_gt (fun e ↦ hn (mem_filter.mpr ⟨hz,e⟩))
  · intro a b ne
    exact ha _ (mem_sdiff.mp (hW (f a).property)).1 _ (mem_sdiff.mp (hW (f b).property)).1
      (fun e ↦ ne (f.injective (Subtype.ext e)))
  · intro j hj
    obtain ⟨a,ha,hb⟩ := hcov j hj
    obtain ⟨l,hl⟩ := g.surjective ⟨a,hR ha⟩
    exact ⟨l,by change gapN (g l).val _ ≤ _; rw [hl]; exact hb⟩

end Waterman
