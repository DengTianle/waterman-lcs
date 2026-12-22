module

public import Formalization.Density
public import Formalization.Draw

/-!
# Fractional coverage weights

Write S for the sum of the truncated densities across m lanes, counting
inactive lanes as zero. Multiply each density by (1 - S/(4m))₊. The sum
of the weights is then at most m and its mean is at least half the mean
of S, by a second moment estimate. Each lane has mean weight at most one
when averaging only over the fresh word.
-/

@[expose] public section
noncomputable section
open Real Finset Classical
namespace Waterman

variable {m k v : ℕ} {ρ g : ℝ}

structure Supply (k m : ℕ) (ρ g : ℝ) where
  ticket : ∀ v, Band ρ v k → Ticket k v m g

def Eligible (k : ℕ) (ρ : ℝ) (v : Widths m) :=
  (m:ℝ)/2 ≤ ∑ i, ind (Band ρ (v i) k)

namespace Supply
variable (T : Supply k m ρ g)

def ψ (v : ℕ) (w y : Word) :=
  if h : Band ρ v k then (T.ticket v h).ψ w y else 0

theorem nonneg (v : ℕ) (w y : Word) : 0 ≤ T.ψ v w y := by
  unfold ψ
  split
  · exact Ticket.nonneg ..
  · exact le_rfl

theorem cap (v : ℕ) (w y : Word) : T.ψ v w y ≤ m := by
  unfold ψ
  split
  · exact Ticket.cap ..
  · exact Nat.cast_nonneg _

theorem good {v : ℕ} {w y : Word} (h : 0 < T.ψ v w y) :
    Band ρ v k ∧ M k v + 4*g*k ≤ L w y := by
  unfold ψ at h
  split at h
  next hv => exact ⟨hv,(T.ticket v hv).high _ _ h⟩
  next => exact (lt_irrefl _ h).elim

theorem left (v : ℕ) {w : Word} (hw : w ∈ (U k).supp) : (U v).E (fun y ↦ T.ψ v w y) ≤ 1 := by
  by_cases h : Band ρ v k
  · simpa only [ψ,dite_eq_left h] using (T.ticket v h).left w hw
  · simp [ψ,h]

theorem right (v : ℕ) {y : Word} (hy : y ∈ (U v).supp) :
    (U k).E (fun w ↦ T.ψ v w y) ≤ 1 := by
  by_cases h : Band ρ v k
  · simpa only [ψ,dite_eq_left h] using (T.ticket v h).right y hy
  · simp [ψ,h]

theorem total (v : ℕ) :
    ind (Band ρ v k)/2 ≤ (U k).E (fun w ↦ (U v).E (fun y ↦ T.ψ v w y)) := by
  by_cases h : Band ρ v k
  · simp only [ind_of_true h,ψ,dite_eq_left h]
    exact (T.ticket v h).total
  · simp [ψ,h]

variable (v : Widths m)

def raw (w : Word) (y : Bundle m) := ∑ i, T.ψ (v i) w (y i)

theorem raw_nonneg (w : Word) (y : Bundle m) : 0 ≤ T.raw v w y :=
  sum_nonneg fun _ _ ↦ T.nonneg .. 

theorem cross {w : Word} (hw : w ∈ (U k).supp) (i j : Fin m) :
    (draw v).E (fun y ↦ T.ψ (v i) w (y i) * T.ψ (v j) w (y j)) ≤
    (U (v i)).E (T.ψ (v i) w) * (1 + if j = i then (m:ℝ) else (0:ℝ)) := by
  by_cases e : i = j
  · subst j
    rw [ite_eq_left rfl,← E_lane v i,← Law.E_mul]
    exact Law.E_mono _ fun y ↦ mul_le_mul_of_nonneg_left
      ((T.cap ..).trans (le_add_of_nonneg_left zero_le_one)) (T.nonneg ..)
  · rw [ite_eq_right (Ne.symm e),add_zero,E_two_lanes _ i j e]
    exact mul_le_mul_of_nonneg_left (T.left _ hw) (Law.E_nonneg _ fun _ ↦ T.nonneg ..)

theorem second {w : Word} (hw : w ∈ (U k).supp) :
    (draw v).E (fun y ↦ (T.raw v w y)^2) ≤ (draw v).E (T.raw v w) * (2*m) := by
  unfold raw
  simp only [sq,mul_sum,Law.E_sum,sum_mul,E_lane]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  refine (sum_le_sum fun j _ ↦ T.cross v hw i j).trans ?_
  rw [← mul_sum]
  simp [sum_add_distrib,two_mul]

def factor (w : Word) (y : Bundle m) := max 0 (1-T.raw v w y/(4*m))

def share (w : Word) (y : Bundle m) (i : Fin m) :=
  T.ψ (v i) w (y i) * T.factor v w y

theorem share_nonneg (w : Word) (y : Bundle m) (i : Fin m) : 0 ≤ T.share v w y i :=
  mul_nonneg (T.nonneg ..) (le_max_left ..)

theorem share_le (w : Word) (y : Bundle m) (i : Fin m) :
    T.share v w y i ≤ T.ψ (v i) w (y i) :=
  mul_le_of_le_one_right (T.nonneg ..) (max_le zero_le_one
    (sub_le_self _ (div_nonneg (T.raw_nonneg ..) (by positivity))))

theorem share_right {y : Bundle m} (hy : y ∈ (draw v).supp) (i : Fin m) :
    (U k).E (fun w ↦ T.share v w y i) ≤ 1 :=
  (Law.E_mono _ (fun w ↦ T.share_le v w y i)).trans
    (T.right _ (mem_U.mpr (mem_draw.mp hy i)))

theorem sum_share (hm : 0 < m) (w : Word) (y : Bundle m) :
    ∑ i, T.share v w y i ≤ m := by
  unfold share
  rw [← sum_mul]
  change T.raw v w y * max 0 (1-T.raw v w y/(4*m)) ≤ m
  rcases le_total (1-T.raw v w y/(4*m)) 0 with he|he
  · rw [max_eq_left he,mul_zero]; positivity
  · rw [max_eq_right he]
    field_simp
    nlinarith [sq_nonneg (T.raw v w y - 2*m)]

theorem mean_share (hm : 0 < m) {w : Word} (hw : w ∈ (U k).supp) :
    (draw v).E (T.raw v w)/2 ≤ (draw v).E (fun y ↦ ∑ i, T.share v w y i) := by
  calc
    _ ≤ (draw v).E (fun y ↦ T.raw v w y - (T.raw v w y)^2/(4*m)) := by
      rw [Law.E_sub,Law.E_div]
      field_simp
      linarith only [T.second v hw]
    _ ≤ _ := by
      apply Law.E_mono
      intro y
      unfold share
      rw [← sum_mul]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) (T.raw_nonneg v w y))
      exact le_of_eq (by unfold raw; ring)

theorem mean_total (hm : 0 < m) (h : Eligible k ρ v) :
    (m:ℝ)/8 ≤ (draw v).E (fun y ↦ (U k).E (fun w ↦ ∑ i, T.share v w y i)) := by
  rw [Law.comm]
  refine le_trans ?_ ((U k).E_le (fun _ hw ↦ T.mean_share v hm hw))
  rw [Law.E_div]
  unfold raw
  simp only [Law.E_sum,E_lane]
  have ht := sum_le_sum (s := univ) fun i _ ↦ T.total (v i)
  simp only [div_eq_mul_inv,← sum_mul] at ht
  unfold Eligible at h
  simp only [div_eq_mul_inv] at h ⊢; linarith only [h,ht]

end Supply
end Waterman
