module

public import Formalization.Potential

/-!
# One-row coverage with adversarial deletions

A constant chance of improvement suffices. Even if we delete one lane
in thirty-two after inspecting the tuple, the same lower bound for
coverage works. The exponent is proportional to the product of block
length and number of lanes.
-/

@[expose] public section
noncomputable section
open Real Finset Classical
namespace Waterman

variable {k m : ℕ} {ρ g : ℝ} {v : Widths m} {Y Z : Bundle m}

def Reaches (k : ℕ) (ρ g : ℝ) (v : Widths m) (Y : Bundle m) (I : Fin m → Prop) (w : Word) :=
  ∃ i, ¬I i ∧ Band ρ (v i) k ∧ M k (v i) + 3*g*k ≤ L w (Y i)

def Covered (k : ℕ) (ρ g : ℝ) (v : Widths m) (Y : Bundle m) :=
  ∀ I : Fin m → Prop, ∑ i, ind (I i) ≤ (m:ℝ)/32 →
    1/32 ≤ (U k).P (Reaches k ρ g v Y I)

def Miss (k : ℕ) (ρ g : ℝ) (v : Widths m) (Y : Bundle m) :=
  Eligible k ρ v ∧ ¬Covered k ρ g v Y

namespace Supply
variable (T : Supply k m ρ g)

theorem point_bound (hm : 0 < m) (hg : 0 < g) (v : Widths m) (Y Z : Bundle m)
    (I : Fin m → Prop) (w : Word) :
    ∑ i, T.share v w Z i * ramp k (v i) g w (Y i) ≤
      (ind (Reaches k ρ g v Y I w)*m + ∑ i, ind (I i)*T.share v w Z i) * (g*k) := by
  have ht : 0 ≤ g*k := by positivity
  by_cases he : Reaches k ρ g v Y I w
  · rw [ind_of_true he,one_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      ((T.sum_share v hm w Z).trans (le_add_of_nonneg_right (sum_nonneg
        fun i _ ↦ mul_nonneg (ind_nonneg _) (T.share_nonneg ..)))) ht)
    rw [sum_mul]
    exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (min_le_left ..) (T.share_nonneg ..)
  · rw [ind_of_false he,zero_mul,zero_add,sum_mul]
    apply sum_le_sum
    intro i _
    by_cases hi : I i
    · rw [ind_of_true hi,one_mul]
      exact mul_le_mul_of_nonneg_left (min_le_left ..) (T.share_nonneg ..)
    rw [ind_of_false hi,zero_mul,zero_mul]
    rcases (T.share_nonneg v w Z i).eq_or_lt with e|e
    · rw [← e,zero_mul]
    · have hb := (T.good (e.trans_le (T.share_le ..))).1
      have hl : L w (Y i) ≤ M k (v i) + 3*g*k :=
        le_of_not_gt fun h ↦ he ⟨i,hi,hb,h.le⟩
      rw [ramp,max_eq_left (sub_nonpos.mpr hl),min_eq_right ht,mul_zero]

theorem potential_bound (hm : 0 < m) (hg : 0 < g) (v : Widths m) (Y : Bundle m)
    (I : Fin m → Prop) :
    T.potential v Y ≤ ((U k).P (Reaches k ρ g v Y I)*m + ∑ i, ind (I i)) * (g*k) := by
  obtain ⟨Z,hz,h⟩ := T.potential_eq v Y
  rw [h,value]
  refine (Law.E_mono _ (T.point_bound hm hg v Y Z I)).trans ?_
  rw [Law.E_mul,Law.E_add,Law.E_mul,Law.E_sum]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply add_le_add_right
  apply sum_le_sum
  intro i _
  rw [Law.mul_E]
  exact mul_le_of_le_one_right (ind_nonneg _) (T.share_right v hz i)

theorem low_of_miss (hm : 0 < m) (hg : 0 < g) (h : Miss k ρ g v Y) :
    T.potential v Y ≤ (m:ℝ)/16*(g*k) := by
  obtain ⟨_,h⟩ := h
  unfold Covered at h
  push Not at h
  obtain ⟨I,hI,hl⟩ := h
  refine (T.potential_bound hm hg v Y I).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  linarith [mul_le_mul_of_nonneg_right hl.le (Nat.cast_nonneg (α := ℝ) m)]

theorem miss_prob (T : Supply k m ρ g) (hm : 0 < m) (hg : 0 < g) (hr : 0 < ρ)
    (v : Widths m) : (draw v).P (Miss k ρ g v) ≤ exp (-(g^2/256*k*m)) := by
  by_cases he : Eligible k ρ v
  · have hh := (T.subG v hr).lower (show 0 ≤ g/8 by positivity) (m/16*(g*k))
    refine le_trans ((draw v).P_le ?_) (hh.trans_eq ?_)
    · intro Y _ h
      linarith only [T.low_of_miss hm hg h,T.mean_potential v hm hg he]
    · congr 1
      ring
  · apply Law.E_le_const
    intro y _
    rw [ind_of_false (fun e ↦ he e.1)]
    exact (exp_pos _).le

end Supply
end Waterman
