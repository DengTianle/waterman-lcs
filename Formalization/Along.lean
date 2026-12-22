module

public import Formalization.HitCount
public import Formalization.PriceScale

/-!
# Large scores along a chosen path

Here we need the upper deviations from (6) on a length-`k` grid, averaged
over offsets. We bound the number of deviations directly with the disjoint
rectangle estimate. No distributional claim about a selected piece is used.
-/

@[expose] public section
noncomputable section
open Real Filter Finset
namespace Waterman

def Over (k : ℕ) (ε : ℝ) (p : Input) : Prop :=
  p.2.length ≤ 2*k ∧ M k p.2.length + ε*k ≤ L p.1 p.2

variable {k m n i j : ℕ} {p : Input} {ε η r : ℝ}

theorem over_tail (hε : 0 < ε) (k n : ℕ) :
    (pair k n).P (Over k ε) ≤
      if n ≤ 2*k then exp (-(ε^2/2*k)) else 0 := by
  split
  next hn =>
    refine le_trans ((pair k n).P_le ?_)
      (((subG_pair k n).upper hε.le (ε*k)).trans ?_)
    · intro p hp h
      have := h.2
      rw [(mem_pair.mp hp).2] at this
      exact this
    · apply exp_le_exp.mpr
      have h : (n:ℝ) ≤ 2*k := by exact_mod_cast hn
      linarith [mul_le_mul_of_nonneg_left h (sq_nonneg ε),
        mul_nonneg (sq_nonneg ε) (Nat.cast_nonneg (α := ℝ) k)]
  next hn =>
    apply Law.E_le_const
    intro p hp
    simp [Over,(mem_pair.mp hp).2,hn]

theorem refMass_over (hε : 0 < ε) (k n : ℕ) :
    refMass k n (Over k ε) ≤ (2*(k:ℝ)+1) * exp (-(ε^2/2*k)) := by
  refine (sum_le_sum (fun v _ ↦ over_tail hε k v)).trans ?_
  rw [← sum_filter]
  have hs : {v ∈ range (n+1) | v ≤ 2*k} ⊆ range (2*k+1) := by
    simp [subset_iff, Nat.lt_succ_iff]
  refine le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ (exp_pos _).le)) ?_
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
    Nat.cast_ofNat, le_refl]

theorem half_le_exp_gap (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r / 2 ≤ 1 - exp (-r) := by
  rw [exp_neg]
  have hi := one_div_le_one_div_of_le (by linarith : 0 < r+1) (add_one_le_exp r)
  rw [one_div, one_div] at hi
  have h : (r+1)⁻¹ ≤ 1-r/2 := by
    rw [← one_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

theorem over_rate (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∀ n, exp 1 * refMass k n (Over k ε) ≤ (1-exp (-(η/k)))^2 := by
  have ht := (exp_beats_pow (by positivity : 0 < ε^2/2) 3).const_mul (3*exp 1)
  filter_upwards [ht.eventually (gt_mem_nhds (show 3*exp 1*0 < (η/2)^2 by
    rw [mul_zero]; positivity)), eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop η)] with k he hk hk' n
  change 3*exp 1*((k:ℝ)^3 * exp (-(ε^2/2*k))) < (η/2)^2 at he
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  have hr := half_le_exp_gap (div_nonneg hη.le hp.le) (div_le_one_of_le₀ hk' hp.le)
  refine (mul_le_mul_of_nonneg_left (refMass_over hε k n) (exp_pos _).le).trans ?_
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hr 2)
  rw [div_right_comm, div_pow, le_div_iff₀ (by positivity)]
  refine le_trans ?_ he.le
  have hv := mul_le_mul_of_nonneg_right (show 2*(k:ℝ)+1 ≤ 3*k by linarith)
    (show 0 ≤ exp 1 * exp (-(ε^2/2*k)) * (k:ℝ)^2 by positivity)
  linarith only [hv]

/-- Generic counting lemma for all offsets of one partition rule. -/
theorem grid_hits (p : Input) (E : Input → Prop) (hr : 0 < r) (hk : 0 < k) :
    ∑ i ∈ starts p.1.length k, ind (E (win p.1 i k,piece p i k)) ≤
      k * Hit.cap k E r (p.1.length+1) p := by
  classical
  let s := {i ∈ starts p.1.length k | E (win p.1 i k,piece p i k)}
  have hmap : Set.MapsTo (fun i ↦ i%k) s (range k) := fun i _ ↦ mem_range.mpr (Nat.mod_lt i hk)
  have h₀ : (∑ i ∈ starts p.1.length k, ind (E (win p.1 i k,piece p i k))) = (s.card:ℝ) := by
    simp only [ind,sum_boole,s]
  rw [h₀, card_eq_sum_card_fiberwise hmap, Nat.cast_sum, ← card_range k, ← nsmul_eq_mul,
    ← sum_const]
  simp only [card_range]
  apply sum_le_sum
  intro a _
  let t := {i ∈ s | i%k = a}
  have hm {i : ℕ} (hi : i ∈ t) : i+k ≤ p.1.length ∧ E (win p.1 i k,piece p i k) ∧ i%k = a := by
    simp only [t,s,mem_filter,mem_starts] at hi
    exact ⟨hi.1.1, hi.1.2, hi.2⟩
  have ord : ∀ i ∈ t, ∀ j ∈ t, i < j → i+k ≤ j := by
    intro i hi j hj hij
    have h : i ≡ j [MOD k] := (hm hi).2.2.trans (hm hj).2.2.symm
    have he := Nat.le_of_dvd (by omega : 0 < j-i) h.dvd'
    omega
  have hle : t.card ≤ p.1.length+1 := by
    rw [← card_range (p.1.length+1)]
    exact card_le_card fun i hi ↦ mem_range.mpr (by have := (hm hi).1; omega)
  apply Hit.le_cap
  apply Hit.chain_le hr t id (J p) (fun i ↦ J p (i+k)-J p i) hle (fun _ hi ↦ (hm hi).1)
  · intro i _
    rw [Nat.add_sub_of_le (J_mono p (Nat.le_add_right i k))]
    exact J_le ..
  · exact ord
  · intro i hi j hj h
    rw [Nat.add_sub_of_le (J_mono p (Nat.le_add_right i k))]
    exact J_mono p (ord i hi j hj h)
  · exact fun _ hi ↦ (hm hi).2.1

theorem grid_hits_mean (hr : 0 < r) (hk : 0 < k) {E : Input → Prop}
    (he : ∀ n, exp 1 * refMass k n E ≤ (1-exp (-r))^2) (m n : ℕ) :
    (pair m n).E (fun p ↦ ∑ i ∈ starts m k, ind (E (win p.1 i k,piece p i k))) ≤
      k * (r*(m+n)) := by
  refine le_trans (b := (pair m n).E (fun p ↦ k * Hit.cap k E r (m+1) p)) ?_ ?_
  · exact Law.E_le _ fun p hp ↦ by simpa only [(mem_pair.mp hp).1] using grid_hits p E hr hk
  · rw [Law.mul_E]
    exact mul_le_mul_of_nonneg_left (Hit.E_cap hk hr he _ _ _) (by positivity)

/-- Outside the counted hits the score is bounded by its deterministic
rectangular mean, up to the requested tolerance. -/
theorem blockScore_over (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ p i, blockScore p i k ≤ M k (piece p i k).length + ε*k +
      k * ind (Over k ε (win p.1 i k, piece p i k)) := by
  filter_upwards [shape_approx 2 hε] with k hg p i
  by_cases he : Over k ε (win p.1 i k, piece p i k)
  · rw [ind_of_true he, mul_one]
    exact (blockScore_left ..).trans (le_add_of_nonneg_left
      (add_nonneg (M_nonneg ..) (by positivity)))
  rw [ind_of_false he, mul_zero, add_zero]
  by_cases hv : (piece p i k).length ≤ 2*k
  · exact le_of_not_ge fun hc ↦ he ⟨hv,hc⟩
  · have h := hg k (by omega) (2*k) le_rfl
    have e : G k (2*k) = k := by simpa [G_one_two,Nat.mul_comm k 2] using G_mul k 1 2
    rw [e] at h
    exact (blockScore_left ..).trans (h.trans (add_le_add_left
      (M_mono le_rfl (le_of_not_ge hv)) _))

end Waterman
