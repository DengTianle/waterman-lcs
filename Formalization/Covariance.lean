module

public import Formalization.Words
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# A covariance lower bound (Section 5)

The witness below can be *any* fixed binary word. We use the negative of the
paper's centered occurrence count and do not divide by the number of starts.
-/

@[expose] public section
noncomputable section
open Filter Finset
namespace Waterman

/-- All cuts after which a full block of size `k` fits. -/
def starts (n k : ℕ) := range (n + 1 - k)

variable {i j k n : ℕ} {z : Word}

@[simp] theorem mem_starts : i ∈ starts n k ↔ i+k ≤ n := by
  simp only [starts, mem_range]
  omega

@[simp] theorem card_starts (n k : ℕ) : (starts n k).card = n+1-k := card_range _

/-- Change of score (old minus new) when we force the word `z` at cut `i`. -/
def loss (z : Word) (i : ℕ) (p : Word × Word) :=
  L p.1 p.2 - L (splice p.1 i z.length z) p.2

def totalLoss (n : ℕ) (z : Word) :=
  ∑ i ∈ starts n z.length, (pair n n).E (loss z i)

def weight (z : Word) (i : ℕ) (x : Word) :=
  1 - (2:ℝ)^z.length * ind (win x i z.length = z)

def witness (n : ℕ) (z : Word) (x : Word) :=
  ∑ i ∈ starts n z.length, weight z i x

theorem loss_lower (z : Word) (i : ℕ) (p : Word × Word) :
    -(z.length : ℝ) ≤ loss z i p := by
  have h := L_replace (p.1.take i) z (win p.1 i z.length) (p.1.drop (i+z.length)) p.2
  change L (splice _ _ _ _) _ ≤ L (splice _ _ _ _) _ + _ at h
  rw [splice_win] at h
  unfold loss
  linarith

/-- Conditioning on a specified block is the same as forcing it and integrating
over the independent outside letters. -/
theorem E_weight (hi : i ∈ starts n z.length) (f : Word → ℝ) :
    (U n).E (fun x ↦ f x * weight z i x) =
      (U n).E f - (U n).E (fun x ↦ f (splice x i z.length z)) := by
  simp only [weight, mul_sub, mul_one, Law.E_sub]
  congr 1
  have h := mem_starts.mp hi
  rw [E_split_three h, E_splice h]
  apply Law.E_congr
  intro a ha
  rw [Law.comm]
  apply Law.E_congr
  intro b _
  refine Eq.trans ?_ (E_point_weight (k := z.length) rfl (fun u ↦ f (a ++ u ++ b)))
  apply Law.E_congr
  intro w hw
  rw [win_eq _ _ _ (mem_U.mp ha) (mem_U.mp hw)]

theorem E_weight_zero (hi : i ∈ starts n z.length) : (U n).E (weight z i) = 0 := by
  simpa using E_weight hi (fun _ ↦ 1)

theorem win_splice_before {x w : Word} (h : j+k ≤ i) (hx : i ≤ x.length) :
    win (splice x i k w) j k = win x j k := by
  rw [splice, List.append_assoc, win_before (by rwa [List.length_take_of_le hx])]
  rw [win, win, List.take_drop, List.take_drop, List.take_take, min_eq_left h]

theorem weight_orthogonal (hi : i ∈ starts n z.length) (hj : j ∈ starts n z.length)
    (h : j + z.length ≤ i) :
    (U n).E (fun x ↦ weight z j x * weight z i x) = 0 := by
  rw [E_weight hi, E_weight_zero hj, zero_sub]
  have hi' := mem_starts.mp hi
  rw [← E_weight_zero hj]
  have e : (U n).E (fun x ↦ weight z j (splice x i z.length z)) = (U n).E (weight z j) := by
    apply Law.E_congr
    intro x hx
    simp only [weight, win_splice_before h (by rw [mem_U.mp hx]; omega)]
  rw [e, E_weight_zero hj, neg_zero]

theorem weight_product_le (hi : i ∈ starts n z.length) (hj : j ∈ starts n z.length) :
    (U n).E (fun x ↦ weight z j x * weight z i x) ≤ (2:ℝ)^z.length - 1 := by
  rw [E_weight hi, E_weight_zero hj, zero_sub, neg_le]
  apply Law.const_le_E
  intro x _
  unfold weight
  have := mul_le_mul_of_nonneg_left (ind_le_one (win (splice x i z.length z) j z.length = z))
    (show 0 ≤ (2:ℝ)^z.length by positivity)
  linarith

theorem weight_sum_le (hi : i ∈ starts n z.length) :
    ∑ j ∈ starts n z.length, (U n).E (fun x ↦ weight z j x * weight z i x) ≤
      ((2:ℝ)*z.length - 1) * (2^z.length - 1) := by
  let t := Ico (i + 1 - z.length) (i + z.length)
  have hk : 0 < z.length ∨ z.length = 0 := by omega
  rcases hk with hk|hk
  · have c : 0 ≤ (2:ℝ)^z.length - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    calc
      _ ≤ ∑ j ∈ starts n z.length, if j ∈ t then (2:ℝ)^z.length - 1 else 0 := by
        apply sum_le_sum
        intro j hj
        split
        · exact weight_product_le hi hj
        · rename_i hj'
          simp only [t, mem_Ico] at hj'
          rcases (show j + z.length ≤ i ∨ i + z.length ≤ j by omega) with e|e
          · exact le_of_eq (weight_orthogonal hi hj e)
          · conv_lhs => arg 2; ext x; rw [mul_comm]
            exact le_of_eq (weight_orthogonal hj hi e)
      _ ≤ _ := by
        rw [sum_ite_mem _ _ (fun _ ↦ (2:ℝ)^z.length - 1), sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ c
        have hcard := card_le_card (inter_subset_right (s₁ := starts n z.length) (s₂ := t))
        have hn : (starts n z.length ∩ t).card + 1 ≤ 2 * z.length := by
          simp only [t, Nat.card_Ico] at hcard ⊢
          omega
        have hr : ((starts n z.length ∩ t).card : ℝ) + 1 ≤ 2 * (z.length : ℝ) := by
          exact_mod_cast hn
        linarith
  · apply le_trans (b := ∑ _j ∈ starts n z.length, ((2:ℝ)^z.length - 1))
    · exact sum_le_sum fun j hj ↦ weight_product_le hi hj
    simp [hk]

/-- The variance of the unnormalised witness, including overlapping starts. -/
theorem witness_sq_le (n : ℕ) (z : Word) :
    (U n).E (fun x ↦ witness n z x ^ 2) ≤
      ((starts n z.length).card : ℝ) * ((2*z.length-1) * (2^z.length-1)) := by
  simp only [witness, sq, mul_sum, sum_mul, Law.E_sum]
  exact (sum_le_card_nsmul _ _ _ (fun _ h ↦ weight_sum_le h)).trans_eq (by rw [nsmul_eq_mul])

theorem score_witness (n : ℕ) (z : Word) :
    (pair n n).E (fun p ↦ (L p.1 p.2 - M n n) * witness n z p.1) = totalLoss n z := by
  simp only [witness, mul_sum, Law.E_sum, totalLoss]
  apply sum_congr rfl
  intro i hi
  rw [E_pair, E_pair, Law.comm, (U n).comm (U n) (fun a b ↦ loss z i (a,b))]
  apply Law.E_congr
  intro y _
  rw [E_weight hi (fun x ↦ L x y - M n n)]
  simp only [loss, Law.E_sub, Law.E_const]
  ring

/-- Finite form of the covariance estimate, with the constant of the paper. -/
theorem covariance_bound (n : ℕ) (z : Word) :
    totalLoss n z ^ 2 ≤ variance n *
      (((starts n z.length).card : ℝ) * ((2*z.length-1) * (2^z.length-1))) := by
  rw [← score_witness]
  refine ((pair n n).cauchy (fun p ↦ L p.1 p.2 - M n n) (fun p ↦ witness n z p.1)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (variance_nonneg n)
  rw [E_pair]
  simp only [Law.E_const]
  exact witness_sq_le _ _

/-- The linear lower bound in the fair binary case of Waterman's conjecture. -/
def LinearLower : Prop := ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * n ≤ variance n

theorem linearLower_of_loss (z : Word) (hz : 0 < z.length) {d : ℝ} (hd : 0 < d)
    (h : ∀ᶠ n : ℕ in atTop, d * n ≤ totalLoss n z) : LinearLower := by
  let K := (2*(z.length:ℝ)-1) * (2^z.length-1)
  have hc : (1:ℝ) ≤ z.length := by exact_mod_cast hz
  have hk : 0 < K :=
    mul_pos (by linarith) (sub_pos.mpr (one_lt_pow₀ (by norm_num) hz.ne'))
  refine ⟨d^2/K, by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn'
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn'
  have hcard : ((starts n z.length).card : ℝ) ≤ n := by
    exact_mod_cast (show (starts n z.length).card ≤ n by rw [card_starts]; omega)
  have e : (d * n)^2 ≤ variance n * ((n:ℝ) * K) :=
    (pow_le_pow_left₀ (by positivity) hn 2).trans ((covariance_bound n z).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hk.le) (variance_nonneg n)))
  rw [div_mul_eq_mul_div, div_le_iff₀ hk]
  apply le_of_mul_le_mul_right _ hp
  linarith only [e]

end Waterman
