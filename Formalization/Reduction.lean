module

public import Formalization.ZeroBlock

/-!
# Reduction to the cut estimate

The order of limits is explicit: first choose a fixed block size, then take
the ambient word length sufficiently large for that particular block size.
-/

@[expose] public section
noncomputable section
open Real Filter Finset
namespace Waterman

/-- Expected number of feasible starts satisfying a row predicate. -/
def rows (n k : ℕ) (A : ℕ → Input → Prop) :=
  ∑ i ∈ starts n k, (pair n n).P (A i)

/-- A negligible fraction of rows, in the iterated sense used in the paper. -/
def Rare (A : ℕ → ℕ → Input → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    rows n k (A k) ≤ ε*n

def Many (b C : ℝ) (t i : ℕ) (p : Input) :=
  exp (b*t) ≤ N p i (C*t)

/-- Equation (1), stated in counting form including the final cut. -/
def CutEstimate : Prop :=
  ∀ b C ε : ℝ, 0 < b → 0 < C → 0 < ε →
    ∀ᶠ t : ℕ in atTop, ∀ᶠ n : ℕ in atTop, rows n 0 (Many b C t) ≤ ε*n

/-- Choice of lengths and tolerances in Sections 4 and 5. -/
structure Prices where
  h : ℕ → ℕ
  l : ℕ → ℕ
  ρ : ℝ
  τ : ℝ
  rho_pos : 0 < ρ
  rho_lt : ρ < 1/4
  tau_pos : 0 < τ
  gap : ∀ᶠ k : ℕ in atTop, InteriorGap k ρ τ
  regular : Rare (fun k i p ↦ ¬ Priced k (h k) (l k) ρ τ i p)

variable {k n i t : ℕ} {ε τ ρ : ℝ} {A B' : ℕ → Input → Prop}

theorem rows_le (n k : ℕ) (h : ∀ i ∈ starts n k, ∀ p ∈ (pair n n).supp, A i p → B' i p) :
    rows n k A ≤ rows n k B' := by
  exact sum_le_sum fun i hi ↦ Law.P_le _ (h i hi)

theorem rows_mono {k' : ℕ} (n : ℕ) (A : ℕ → Input → Prop) (h : k ≤ k') :
    rows n k' A ≤ rows n k A :=
  sum_le_sum_of_subset_of_nonneg (by intro i hi; simp at hi ⊢; omega) (by
    intro i _ _; exact Law.P_nonneg _ _)

theorem rows_union (n k : ℕ) (A B' : ℕ → Input → Prop) :
    rows n k (fun i p ↦ A i p ∨ B' i p) ≤ rows n k A + rows n k B' := by
  unfold rows Law.P
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← Law.E_add]
  apply Law.E_mono
  intro p
  by_cases h : A i p
  · simpa [h] using ind_nonneg (B' i p)
  · simp [h]

theorem Rare.union {A D : ℕ → ℕ → Input → Prop} (ha : Rare A) (hd : Rare D) :
    Rare (fun k i p ↦ A k i p ∨ D k i p) := by
  intro ε hε
  filter_upwards [ha (ε/2) (by positivity), hd (ε/2) (by positivity)] with k hk hk'
  filter_upwards [hk,hk'] with n hn hn'
  exact (rows_union n k (A k) (D k)).trans (by linarith)

theorem Rare.of_uniform {A : ℕ → ℕ → Input → Prop} {b : ℕ → ℝ}
    (hb : Tendsto b atTop (nhds 0))
    (h : ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ i ∈ starts n k, (pair n n).P (A k i) ≤ b k) :
    Rare A := by
  intro ε hε
  filter_upwards [h, hb.eventually (gt_mem_nhds hε), eventually_ge_atTop 1] with k hk hk' hk1
  filter_upwards [hk] with n hn
  have hc : ((starts n k).card:ℝ) ≤ n := by
    exact_mod_cast (show (starts n k).card ≤ n by simp; omega)
  refine (sum_le_card_nsmul _ _ ε (fun i hi ↦ (hn i hi).trans (le_of_lt hk'))).trans ?_
  rw [nsmul_eq_mul, mul_comm ε]
  exact mul_le_mul_of_nonneg_right hc hε.le

theorem rare_exceptional (h l : ℕ → ℕ) (hτ : 0 < τ) :
    Rare (fun k ↦ exceptional (Irregular k (h k) (l k) τ) k (exp ((τ^2/2)*k))) := by
  let b := τ^2/2
  have hb : 0 < b := by unfold b; positivity
  let f := fun k : ℕ ↦ ((2:ℝ)*k+1)*4 * exp (-(b*k))
  have ht : Tendsto f atTop (nhds 0) := by
    have ha := ((exp_beats_pow hb 1).const_mul 8).add ((exp_decay hb).const_mul 4)
    simp only [pow_one, mul_zero, add_zero] at ha
    apply ha.congr
    exact fun k ↦ by unfold f; ring
  apply Rare.of_uniform ht
  exact Eventually.of_forall fun k ↦ Eventually.of_forall fun n i _ ↦ by
    refine (resampling_bound n n i k (exp_pos _).le (by positivity : 0 ≤
      ((2:ℝ)*k+1)*4 * exp (-(τ^2*k))) _ (fun _ hn ↦ irregular_bound hτ hn (h k) (l k))).trans ?_
    unfold f b
    rw [mul_assoc, ← exp_add, show -(τ^2*(k:ℝ)) + τ^2/2*k = -(τ^2/2*k) by ring]

theorem CutEstimate.rare (hc : CutEstimate) {b C : ℝ} (hb : 0 < b) (hC : 0 < C) :
    Rare (Many b C) := by
  intro ε hε
  filter_upwards [hc b C ε hb hC hε] with t ht
  filter_upwards [ht] with n hn
  exact (rows_mono n _ (Nat.zero_le _)).trans hn

/-- Equation (13), before invoking the cut estimate. -/
theorem loss_few_cuts (π : Prices) :
    Rare (fun k i p ↦ loss (zeros k) i p < π.τ*k ∧ ¬ Many (π.τ^2/2) 10 k i p) := by
  intro ε hε
  have h := π.regular.union (rare_exceptional π.h π.l π.tau_pos)
  filter_upwards [π.gap, h ε hε] with k hg hk
  filter_upwards [hk] with n hn
  refine le_trans (rows_le n k ?_) hn
  intro i _ p _ hp
  by_cases he : Priced k (π.h k) (π.l k) π.ρ π.τ i p
  · exact Or.inr ⟨(zero_loss_or_cut he hg π.rho_pos.le π.tau_pos.le).resolve_left
      (not_le.mpr hp.1), lt_of_not_ge hp.2⟩
  · exact Or.inl he

theorem loss_rare (π : Prices) (hc : CutEstimate) :
    Rare (fun k i p ↦ loss (zeros k) i p < π.τ*k) := by
  intro ε hε
  have h := (loss_few_cuts π).union (hc.rare (b := π.τ^2/2) (by have := π.tau_pos; positivity)
    (C := 10) (by norm_num))
  filter_upwards [h ε hε] with k hk
  filter_upwards [hk] with n hn
  refine le_trans (rows_le n k ?_) hn
  intro i _ p _ hp
  exact or_iff_not_imp_right.mpr (fun he ↦ ⟨hp,he⟩)

theorem sum_loss_lower (n k : ℕ) :
    (starts n k).card * (τ*k) -
      rows n k (fun i p ↦ loss (zeros k) i p < τ*k) * ((τ+1)*k) ≤ totalLoss n (zeros k) := by
  unfold totalLoss rows
  rw [len_zeros, sum_mul, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  unfold Law.P
  rw [← Law.E_mul]
  have e := (pair n n).E_sub (fun _ ↦ τ*k)
    (fun p ↦ ind (loss (zeros k) i p < τ*k) * ((τ+1)*k))
  rw [Law.E_const] at e
  rw [← e]
  apply Law.E_mono
  intro p
  by_cases ht : loss (zeros k) i p < τ*k
  · rw [ind_of_true ht]
    have h := loss_lower (zeros k) i p
    rw [len_zeros] at h
    linarith
  · simpa [ht] using le_of_not_gt ht

theorem linearLower_of_rare (hτ : 0 < τ)
    (h : Rare (fun k i p ↦ loss (zeros k) i p < τ*k)) : LinearLower := by
  have hε : 0 < τ / (4*(τ+1)) := by positivity
  obtain ⟨k,hk,hk'⟩ := ((h _ hε).and (eventually_ge_atTop 1)).exists
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk'
  apply linearLower_of_loss (zeros k) (by simp; omega) (d := τ*k/4) (by positivity)
  filter_upwards [hk, eventually_ge_atTop (2*k)] with n hn hn'
  have hc : (n:ℝ) ≤ 2 * ((starts n k).card:ℝ) := by
    exact_mod_cast (show n ≤ 2 * (starts n k).card by simp; omega)
  refine le_trans ?_ (sum_loss_lower (τ := τ) n k)
  have hb := mul_le_mul_of_nonneg_right hn (show (0:ℝ) ≤ (τ+1)*k by positivity)
  rw [show τ/(4*(τ+1))*n*((τ+1)*k) = τ*k*n/4 by field_simp] at hb
  linarith only [hb, mul_le_mul_of_nonneg_right hc (mul_pos hτ hk0).le]

/-- The variance reduction of Section 5. -/
theorem linearLower_of_prices_cut (π : Prices) (hc : CutEstimate) : LinearLower :=
  linearLower_of_rare π.tau_pos (loss_rare π hc)

end Waterman
