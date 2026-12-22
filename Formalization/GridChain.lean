module

public import Formalization.GridSum

/-!
# Greedy extraction on a prescribed assignment

Take the earliest offending start and skip the following k−1 starts.
The selected X blocks and all their assigned Y pieces are disjoint
in their respective words. The generating sum includes this chain.
-/

@[expose] public section
noncomputable section
open Real Finset Classical
namespace Waterman.Grid
open Slab

variable {m n k d i t : ℕ} {a u v z : Widths m} {b r : ℝ} {D : Event m} {p : Data m}
  {S : Finset ℕ} {f : ℕ → Widths m}

theorem term_le_Z (hi : i+k ≤ n) (ha : a ≤ v) (hu : u ≤ v-a) :
    term k D b r i a u (Z k D b r d (n-(i+k)) (v-a-u)) p ≤
      Z k D b r (d+1) n v p := by
  rw [Z]
  refine le_add_of_nonneg_of_le zero_le_one ?_
  refine le_trans ?_ (single_le_sum (fun i _ ↦ sum_nonneg fun a _ ↦ sum_nonneg fun u _ ↦
    term_nonneg (fun _ ↦ Z_nonneg ..) ..) (mem_starts.mpr hi))
  refine le_trans ?_ (single_le_sum (fun a _ ↦ sum_nonneg fun u _ ↦
    term_nonneg (fun _ ↦ Z_nonneg ..) ..) (mem_options.mpr ha))
  refine le_trans ?_ (single_le_sum (fun u _ ↦ term_nonneg (fun _ ↦ Z_nonneg ..) ..) (mem_options.mpr hu))
  exact le_rfl

theorem width_cancel (h : z ≤ a) : z + (a-z) = a :=
  funext fun j ↦ Nat.add_sub_of_le (h j)

theorem piece_rest (p : Data m) (ht : t ≤ i) (hz : z ≤ a) (k : ℕ) (u : Widths m) :
    piece (rest p t z) (i-t) k (a-z) u = piece p i k a u := by
  simp only [piece,rest,win,List.drop_drop,Nat.add_sub_of_le ht,back_back,width_cancel hz]

theorem rest_rest (p : Data m) (ht : t ≤ i) (hz : z ≤ a) (k : ℕ) (hu : a ≤ u) :
    rest (rest p t z) (i-t+k) (a-z+(u-a)) = rest p (i+k) u := by
  simp only [rest,List.drop_drop,← add_assoc,Nat.add_sub_of_le ht,back_back,
    width_cancel hz,width_cancel hu]

theorem peel_bound (hb : 0 < b) (hr : 0 < r) (hi : i+k ≤ n) (ha : a ≤ v)
    (hu : u ≤ v-a) {x y : ℕ} (hx : x ≤ y+k) :
    exp (b*m*x-2*r*(n+size v)) ≤ fee k b r i a u *
      exp (b*m*y-2*r*((↑(n-(i+k)):ℝ)+size (v-a-u))) := by
  rw [fee,← exp_add,exp_le_exp,Nat.cast_sub hi,Nat.cast_add,size_sub hu,size_sub ha]
  have hh : (x:ℝ) ≤ (y:ℝ)+k := by exact_mod_cast hx
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ b*m by positivity),
    mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) k)]

theorem chain_le (hb : 0 < b) (hr : 0 < r) (hk : 0 < k) (hf : Monotone f)
    (hg : ∀ i ∈ S, t ≤ i ∧ i+k ≤ n ∧ z ≤ f i ∧ f (i+k) ≤ v ∧
      D (f (i+k)-f i) (piece p i k (f i) (f (i+k)-f i))) (hd : S.card ≤ d) :
    exp (b*m*S.card - 2*r*((↑(n-t):ℝ)+size (v-z))) ≤
      Z k D b r d (n-t) (v-z) (rest p t z) := by
  induction d generalizing S t z with
  | zero =>
    rw [Nat.eq_zero_of_le_zero hd,Nat.cast_zero,mul_zero,zero_sub]
    have := size_nonneg (v-z)
    exact (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))).trans (Z_base ..)
  | succ d ih =>
    rcases S.eq_empty_or_nonempty with e|h
    · rw [e,card_empty,Nat.cast_zero,mul_zero,zero_sub]
      have := size_nonneg (v-z)
      exact (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))).trans (Z_base ..)
    let i := S.min' h
    have hi : i ∈ S := S.min'_mem h
    obtain ⟨ht,hn,hz,hv,he⟩ := hg i hi
    let T := S \ Ico i (i+k)
    have hcard : S.card ≤ T.card + k := by
      have := card_le_card_sdiff_add_card (s := S) (t := Ico i (i+k))
      simpa only [Nat.card_Ico,Nat.add_sub_cancel_left] using this
    have hT : T ⊆ S.erase i := by
      intro j hj
      obtain ⟨hj,h₀⟩ := mem_sdiff.mp hj
      exact mem_erase.mpr ⟨fun e ↦ h₀ (mem_Ico.mpr (by omega)),hj⟩
    have htail := ih (S := T) (t := i+k) (z := f (i+k)) (by
      intro j hj
      obtain ⟨hj,h₀⟩ := mem_sdiff.mp hj
      have hl : i+k ≤ j := le_of_not_gt fun h' ↦ h₀ (mem_Ico.mpr ⟨S.min'_le j hj,h'⟩)
      have hj' := hg j hj
      exact ⟨hl,hj'.2.1,hf hl,hj'.2.2.2⟩) ((card_le_card hT).trans (by
        have := card_erase_add_one hi; omega))
    have hw := hf (show i ≤ i+k by omega)
    have hi' : i-t+k ≤ n-t := by omega
    have ha : f i-z ≤ v-z := fun j ↦ Nat.sub_le_sub_right ((hw j).trans (hv j)) _
    have hu : f (i+k)-f i ≤ v-z-(f i-z) := by
      intro j
      simp only [Pi.sub_apply]
      have hz' : z j ≤ f i j := hz j
      have hv' : f (i+k) j ≤ v j := hv j
      omega
    refine le_trans ?_ (term_le_Z hi' ha hu)
    rw [term,piece_rest p ht hz,ind_of_true he,one_mul,rest_rest p ht hz k hw]
    refine (peel_bound hb hr hi' ha hu hcard).trans ?_
    have heq : v-z-(f i-z)-(f (i+k)-f i) = v-f (i+k) := by
      funext j
      simp only [Pi.sub_apply]
      have hz' : z j ≤ f i j := hz j
      have hw' : f i j ≤ f (i+k) j := hw j
      omega
    rw [show n-t-(i-t+k) = n-(i+k) by omega,heq]
    exact mul_le_mul_of_nonneg_left htail (exp_pos _).le

end Waterman.Grid
