module

public import Formalization.Passing

/-!
# Rows at the boundary

At a regular block a near-optimal path cannot assign the empty word.
Apply this comparison both to the block starting at the current cut
and to the block ending there. This excludes the two outer Y cuts.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Classical
namespace Waterman.Slab

variable {m n s k i : ℕ} {pr : Prices} {g u : ℝ} {p : Input}

theorem no_empty (H : Settings pr k m g u) (h : ¬abnormal pr g k i p) :
    ¬Segment p i k u [] := by
  intro hs
  have h₀ := (not_not.mp (not_or.mp h).1).low 0 (by
    have := pr.rho_pos; simp only [Nat.cast_zero]; positivity)
  have h₁ := M_le_right (pr.h k) 0
  have h₂ := hs.compare (pr.h k)
  have hp := H.deficit.trans H.budget
  have ht : 0 < pr.τ*k := mul_pos pr.tau_pos (Nat.cast_pos.mpr H.kpos)
  simp only [fresh,L_nil_right,Law.E_const,Nat.cast_zero] at h₀ h₁ h₂
  linarith

theorem inside_of_regular (H : Settings pr k m g u) (hi : k ≤ i) (hx : i < p.1.length)
    (h : ¬abnormal pr g k i p) (h' : ¬abnormal pr g k (i-k) p) :
    Inside p i u := by
  refine ⟨H.kpos.trans_le hi,hx,?_,?_⟩
  · intro hj
    have he := (mem_cuts.mp hj).2
    simp only [deficit,through,List.take_zero,List.drop_zero,L_nil_right,zero_add] at he
    apply no_empty H h'
    refine ⟨[],p.2,by simp,?_⟩
    simp only [L_nil_right,zero_add,Nat.sub_add_cancel hi]
    linarith
  · intro hj
    have he := (mem_cuts.mp hj).2
    simp only [deficit,through,List.take_length,List.drop_length,L_nil_right,add_zero] at he
    apply no_empty H h
    refine ⟨p.2,[],by simp,?_⟩
    simp only [L_nil_right,add_zero]
    linarith

def strip (pr : Prices) (g : ℝ) (n k m i : ℕ) (p : Input) :=
  i < k ∨ n ≤ i+k+n/m ∨ i ∈ markedRows n k (abnormal pr g k) p ∨
    i-k ∈ markedRows n k (abnormal pr g k) p

theorem strip_count (pr : Prices) (g : ℝ) (n k m : ℕ) (p : Input) :
    (markedRows n 0 (strip pr g n k m) p).card ≤
    2*k+n/m+1+2*(markedRows n k (abnormal pr g k) p).card := by
  let A := markedRows n k (abnormal pr g k) p
  let I := Icc (n-(k+n/m)) n
  have he : markedRows n 0 (strip pr g n k m) p ⊆
      (range k ∪ I) ∪ (A ∪ A.image (fun j ↦ j+k)) := by
    intro i hi
    obtain ⟨hi,hh⟩ := mem_marked.mp hi
    by_cases hk : i < k
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_range.mpr hk))))
    apply mem_union.mpr
    rcases hh with h|h|h|h
    · exact (hk h).elim
    · exact Or.inl (mem_union.mpr (Or.inr (mem_Icc.mpr (by omega))))
    · exact Or.inr (mem_union.mpr (Or.inl h))
    · exact Or.inr (mem_union.mpr (Or.inr (mem_image.mpr ⟨_,h,Nat.sub_add_cancel (by omega)⟩)))
  refine (card_le_card he).trans ((card_union_le ..).trans
    ((Nat.add_le_add (card_union_le ..) (card_union_le ..)).trans ?_))
  have h₀ : (A.image (fun j ↦ j+k)).card ≤ A.card := card_image_le
  rw [card_range,show I.card = n+1-(n-(k+n/m)) from Nat.card_Icc _ _]
  change k+_+(A.card+_) ≤ 2*k+n/m+1+2*A.card
  have hx : n-(k+n/m) ≤ n := Nat.sub_le ..
  omega

theorem strip_rows (pr : Prices) (g : ℝ) (n k m : ℕ) :
    rows n 0 (strip pr g n k m) ≤
    2*k+(↑(n/m):ℝ)+1+2*rows n k (abnormal pr g k) := by
  rw [rows_eq,rows_eq,← Law.mul_E,← (pair n n).E_const (2*(k:ℝ)+↑(n/m)+1),← Law.E_add]
  exact Law.E_mono _ (fun p ↦ by exact_mod_cast strip_count pr g n k m p)

theorem strip_inside (H : Settings pr k m g u) (hp : p ∈ (pair n n).supp)
    (hi : ¬strip pr g n k m i p) :
    Inside p i u ∧ ∀ s, Stop p u m s i → i+s < p.1.length := by
  simp only [strip,mem_marked,not_or] at hi
  obtain ⟨hk,hn,h,h'⟩ := hi
  obtain ⟨hx,hy⟩ := mem_pair.mp hp
  have hnm : 0 ≤ n/m := Nat.zero_le _
  refine ⟨inside_of_regular H (by omega) (by omega) (fun e ↦ h ⟨by omega,e⟩)
    (fun e ↦ h' ⟨by omega,e⟩),?_⟩
  intro s hs
  have he := hs.1.room (n := n) (fun _ hj ↦ (mem_cuts.mp hj).1.trans_eq hy)
  have h₀ : 32*s ≤ n/m := (Nat.le_div_iff_mul_le H.mpos).mpr (by rwa [Nat.mul_comm])
  omega

end Waterman.Slab
