module

public import Formalization.Realize

/-!
# Passing slabs and a one-sided counting inequality

On a passing slab at least half the positions are exceptional. Selecting
intervals from left to right lets us charge all possible starting rows
to the same set of exceptions, even across different slab widths.
-/

@[expose] public section
noncomputable section
open Real Finset Classical
namespace Waterman.Slab
open Grid

variable {m n s k i : ℕ} {pr : Prices} {g u : ℝ} {p : Input} {z : Tag m}
  {S T : Finset ℕ}

theorem pass_sum (H : Settings pr k m g u) (hs : m^4 ≤ s)
    (h : Ready p u m s i) (hz : Describes p u s i z)
    (ht : ¬Fails pr k m g s (read s (i,z) p)) :
    (s:ℝ)/2 ≤ ∑ j ∈ starts s k, ind (abnormal pr g k (i+j) p) := by
  obtain ⟨f,hf⟩ := realization h hz
  have h₁ := no_flood (not_or.mp ht).1 hf.admissible
  have h₂ := sum_le_sum (s := univ) fun a _ ↦ no_flood
    (fun e ↦ (not_or.mp ht).2 ⟨a,e⟩) (hf.single a)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_comm] at h₂
  have he := sum_le_sum (s := starts s k) fun j hj ↦ hf.tally H (mem_starts.mp hj)
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← sum_mul,sum_add_distrib,← mul_sum] at he
  have hc : 3*(s:ℝ) ≤ 4*(starts s k).card := by
    have := H.scale
    rw [card_starts]
    exact_mod_cast (show 3*s ≤ 4*(s+1-k) by omega)
  have hm : (0:ℝ) < m := by exact_mod_cast H.mpos
  apply le_of_mul_le_mul_right _ hm
  linarith only [he,h₂,mul_le_mul_of_nonneg_right h₁ hm.le,
    mul_le_mul_of_nonneg_right hc hm.le, show 0 ≤ (s:ℝ)*m by positivity]

def dense (T : Finset ℕ) (i : ℕ) := ∃ s > 0, s ≤ 2*(T ∩ Ico i (i+s)).card

theorem pass_dense (H : Settings pr k m g u) (hs : m^4 ≤ s) (hp : p ∈ (pair n n).supp)
    (h : Ready p u m s i) (hz : Describes p u s i z)
    (ht : ¬Fails pr k m g s (read s (i,z) p)) :
    dense (markedRows n k (abnormal pr g k) p) i := by
  have hm := H.mpos
  refine ⟨s,lt_of_lt_of_le (by positivity : 0 < m^4) hs,?_⟩
  have he := pass_sum H hs h hz ht
  rw [← card_ind,div_le_iff₀ (by norm_num),mul_comm] at he
  refine le_trans (by exact_mod_cast he : s ≤ 2*((starts s k).filter
    (fun j ↦ abnormal pr g k (i+j) p)).card) (Nat.mul_le_mul_left _ ?_)
  apply card_le_card_of_injOn (fun j ↦ i+j)
  · intro j hj
    obtain ⟨hj,h₀⟩ := mem_filter.mp hj
    have hj' := mem_starts.mp hj
    have hk := H.kpos
    have hn := h.room.trans_eq (mem_pair.mp hp).1
    exact mem_inter.mpr ⟨mem_marked.mpr ⟨by dsimp only; omega,h₀⟩,mem_Ico.mpr (by dsimp only; omega)⟩
  · exact fun _ _ _ _ e ↦ Nat.add_left_cancel e

theorem dense_card (h : ∀ i ∈ S, dense T i) : S.card ≤ 2*T.card := by
  induction S using Finset.strongInductionOn generalizing T with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|he
    · simp [e]
    let i := S.min' he
    have hi : i ∈ S := S.min'_mem he
    obtain ⟨s,hs,hc⟩ := h i hi
    let A := Ico i (i+s)
    have hA : i ∈ A := mem_Ico.mpr (by omega)
    have hd : S \ A ⊂ S := ⟨sdiff_subset,fun h ↦ (mem_sdiff.mp (h hi)).2 hA⟩
    have ht := ih _ hd (T := T \ A) (by
      intro j hj
      obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
      obtain ⟨d,h₀,h₁⟩ := h j hj
      have h₂ : i+s ≤ j := le_of_not_gt fun e ↦ hn (mem_Ico.mpr ⟨S.min'_le j hj,e⟩)
      refine ⟨d,h₀,h₁.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
      intro x hx
      obtain ⟨hx,hx'⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨hx,fun ha ↦
        (not_lt.mpr (h₂.trans (mem_Ico.mp hx').1)) (mem_Ico.mp ha).2⟩,hx'⟩)
    have ha := card_le_card_sdiff_add_card (s := S) (t := A)
    have hb := card_sdiff_add_card_inter T A
    have ha' : A.card = s := by simp [A]
    change s ≤ 2*(T ∩ A).card at hc
    omega

def crowded (pr : Prices) (g : ℝ) (n k i : ℕ) (p : Input) :=
  dense (markedRows n k (abnormal pr g k) p) i

theorem crowded_rows (pr : Prices) (g : ℝ) (n k : ℕ) :
    rows n 0 (crowded pr g n k) ≤ 2*rows n k (abnormal pr g k) := by
  rw [rows_eq,rows_eq,← Law.mul_E]
  apply Law.E_mono
  intro p
  exact_mod_cast dense_card (T := markedRows n k (abnormal pr g k) p)
    (S := markedRows n 0 (crowded pr g n k) p) (fun i hi ↦ (mem_marked.mp hi).2)

end Waterman.Slab
