module

public import Formalization.Room
public import Formalization.Information

/-!
# The clipped likelihood test in Section 9

For a candidate output law Q we test a clipped square root of its density.
We use unit bins of log likelihood, so there is no integration over a
continuous parameter. The value off the support of Q is chosen below zero.
-/

@[expose] public section
noncomputable section
open Real Filter Finset
namespace Waterman

variable {b m q : ℕ} {Q : Law Input} {p : Input} {r : ℝ}

def statistic (b : ℕ) (Q : Law Input) (p : Input) :=
  open Classical in
  if p ∈ Q.supp then min (6*b:ℝ) ((log (Q.mass p) + bits p)/2) else -1

theorem statistic_cap (b : ℕ) (Q : Law Input) (p : Input) : statistic b Q p ≤ 6*b := by
  unfold statistic
  split
  · exact min_le_left ..
  · linarith [Nat.cast_nonneg (α := ℝ) b]

theorem statistic_mass (hr : 0 ≤ r) (hp : p ∈ (pair m b).supp) (ht : r ≤ statistic b Q p) :
    exp (2*r) * (pair m b).mass p ≤ Q.mass p := by
  unfold statistic at ht
  split at ht
  next h =>
    rw [mass_pair hp,← exp_add,← le_log_iff_exp_le ((Law.mem_supp _).mp h)]
    linarith [ht.trans (min_le_right ..)]
  next => linarith

theorem statistic_slice (Q : Law Input) (b m : ℕ) (hr : 0 ≤ r) :
    exp (2*r) * (pair m b).P (fun p ↦ r ≤ statistic b Q p) ≤
      Q.P (fun p ↦ p.1.length = m) := by
  let s := (pair m b).supp ∪ Q.supp
  rw [Law.P,Law.P,Law.sum_E_of_subset _ (show (pair m b).supp ⊆ s from subset_union_left),
    Law.sum_E_of_subset _ (show Q.supp ⊆ s from subset_union_right),mul_sum]
  apply sum_le_sum
  intro p _
  have hn := mul_nonneg (Q.mass_nonneg p) (ind_nonneg (p.1.length = m))
  by_cases hp : p ∈ (pair m b).supp
  · by_cases h : r ≤ statistic b Q p
    · rw [ind_of_true h,ind_of_true (mem_pair.mp hp).1,mul_one,mul_one]
      exact statistic_mass hr hp h
    · simpa [h] using hn
  · simpa [(pair m b).mass_eq_zero hp] using hn

theorem statistic_ref (Q : Law Input) (b n : ℕ) (hr : 0 ≤ r) :
    exp (2*r) * refMass b n (fun p ↦ r ≤ statistic b Q p.swap) ≤ 1 := by
  rw [refMass,mul_sum]
  refine (sum_le_sum (fun m _ ↦ ?_)).trans (b := ∑ m ∈ range (n+1),
    Q.P (fun p ↦ p.1.length = m)) ?_
  · unfold Law.P
    rw [E_swap b m (fun p ↦ ind (r ≤ statistic b Q p))]
    exact statistic_slice Q b m hr
  · simp only [Law.P,← Law.E_sum]
    apply Q.E_le_const
    intro p _
    refine le_trans (b := ∑ i ∈ insert p.1.length (range (n+1)), ind (p.1.length = i)) ?_ ?_
    · exact sum_le_sum_of_subset_of_nonneg (subset_insert ..) (fun _ _ _ ↦ ind_nonneg _)
    · rw [sum_eq_single_of_mem p.1.length (mem_insert_self ..) (fun i _ hi ↦ ind_of_false (Ne.symm hi))]
      exact ind_le_one _

theorem statistic_tail (hq : 0 < q) (hb : 0 < b) (hm : m ≤ 2*(b*q)) (Q : Law Input)
    (hr : 0 ≤ r) :
    exp r * (pooled m b q).P (fun p ↦ r ≤ statistic b Q p) ≤ 6*b*exp 1 := by
  let u := 2*exp 1 / exp r
  have hu : 0 < u := by unfold u; positivity
  have he : exp r * u = 2*exp 1 := mul_div_cancel₀ _ (exp_pos _).ne'
  have hp : (pooled m b q).P (fun p ↦ r ≤ statistic b Q p) ≤ 3*b*u := by
    by_cases h : u ≤ 1
    · apply pooled_hits (E := fun p ↦ r ≤ statistic b Q p.swap) hq hb hm hu
      intro n
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (half_le_exp_gap hu.le h) 2)
      apply le_of_mul_le_mul_left _ (exp_pos (2*r))
      have ht := mul_le_mul_of_nonneg_left (statistic_ref Q b n hr) (exp_pos 1).le
      rw [mul_one,mul_left_comm] at ht
      refine ht.trans ?_
      rw [two_mul,exp_add,show exp r * exp r * (u/2)^2 = (exp r * u / 2)^2 by ring,he]
      nlinarith [Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)]
    · refine (Law.P_le_one _ _).trans ?_
      have h' : (1:ℝ) ≤ b := by exact_mod_cast hb
      nlinarith
  refine (mul_le_mul_of_nonneg_left hp (exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,he]; ring

theorem exp_bins (b : ℕ) (Q : Law Input) (p : Input) :
    exp (statistic b Q p) ≤ 1 + ∑ i ∈ range (6*b+1),
      exp 1 * (exp i * ind ((i:ℝ) ≤ statistic b Q p)) := by
  have h₀ (i : ℕ) : 0 ≤ exp 1 * (exp i * ind ((i:ℝ) ≤ statistic b Q p)) :=
    mul_nonneg (exp_pos _).le (mul_nonneg (exp_pos _).le (ind_nonneg _))
  rcases le_total (statistic b Q p) 0 with h|h
  · exact le_add_of_le_of_nonneg (exp_le_one_iff.mpr h) (sum_nonneg fun i _ ↦ h₀ i)
  let i := ⌊statistic b Q p⌋₊
  have hi : (i:ℝ) ≤ statistic b Q p := Nat.floor_le h
  have hv : i ∈ range (6*b+1) := mem_range.mpr (Nat.lt_succ_of_le
    (by exact_mod_cast (hi.trans (statistic_cap b Q p))))
  refine le_add_of_nonneg_of_le zero_le_one (le_trans ?_ (single_le_sum (fun j _ ↦ h₀ j) hv))
  rw [ind_of_true hi,mul_one,← exp_add,exp_le_exp,add_comm]
  exact (Nat.lt_floor_add_one _).le

def testBudget (b : ℕ) := 2 + (6*b+1:ℝ)*(exp 1*(6*b*exp 1))

def thinRate (b : ℕ) (hb : 0 < b) : Rate :=
  ⟨exp (-(6*b)),exp_pos _,exp_lt_one_iff.mpr (by simp [hb])⟩

theorem E_test (hq : 0 < q) (hb : 0 < b) (hm : m ≤ 2*(b*q)) (Q : Law Input) :
    ((thinRate b hb).mix (pooled m b q) Q).E (fun p ↦ exp (statistic b Q p)) ≤
      testBudget b := by
  let P := pooled m b q
  let f := fun p ↦ exp (statistic b Q p)
  let t := thinRate b hb
  have he := P.E_mono (exp_bins b Q)
  simp only [Law.E_add, Law.E_const, Law.E_sum, Law.mul_E] at he
  have hv : P.E f ≤ 1 + ∑ _i ∈ range (6*b+1), exp 1 * (6*b*exp 1) :=
    he.trans (add_le_add_right (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (statistic_tail hq hb hm Q (Nat.cast_nonneg i)) (exp_pos _).le) 1)
  rw [sum_const,card_range,nsmul_eq_mul] at hv
  push_cast at hv
  have hx : t.s * Q.E f ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (Q.E_le_const (fun p _ ↦ exp_le_exp.mpr (statistic_cap b Q p))) t.pos.le) ?_
    change exp (-(6*b)) * exp (6*b) ≤ 1
    rw [← exp_add,neg_add_cancel,exp_zero]
  have hg : (1-t.s)*P.E f ≤ P.E f :=
    mul_le_of_le_one_left (P.E_nonneg fun _ ↦ (exp_pos _).le) (by linarith [t.pos])
  change (1-t.s)*P.E f + t.s*Q.E f ≤ _
  unfold testBudget
  linarith only [hx,hg,hv]

theorem log_budget {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, testBudget b ≤ exp (ε*b) := by
  let C := 2+42*exp 1*exp 1
  have h := (exp_beats_pow hε 2).const_mul C
  filter_upwards [h.eventually (gt_mem_nhds (show C*0 < 1 by simp)),eventually_ge_atTop 1]
    with b he hb
  change C * ((b:ℝ)^2 * exp (-(ε*b))) < 1 at he
  rw [exp_neg,← mul_assoc,← div_eq_mul_inv,div_lt_one (exp_pos _)] at he
  have hu : (1:ℝ) ≤ b := by exact_mod_cast hb
  refine le_trans ?_ he.le
  unfold C testBudget
  have h₀ : (b:ℝ) ≤ b^2 := by nlinarith
  linarith only [hu,h₀,mul_le_mul_of_nonneg_right h₀ (show 0 ≤ exp 1*exp 1 by positivity)]

end Waterman
