module

public import Formalization.ScaleCut

/-!
# Summable error budgets for slab scales

Take all integer widths s ≥ m⁴. The factor exp(-√s) absorbs both
polynomial overhead and the repeated-visit factor exponential in m.
-/

@[expose] public section
noncomputable section
open Real Filter Finset
namespace Waterman

variable {m s n B : ℕ} {c ε : ℝ}

def toll (s : ℕ) : ℝ := 1/((s:ℝ)+1) - 1/((↑(s+1):ℝ)+1)

theorem toll_eq (s : ℕ) : toll s = 1 / (((s:ℝ)+1)*(s+2)) := by
  unfold toll
  push_cast
  field_simp
  ring

theorem toll_pos (s : ℕ) : 0 < toll s := by rw [toll_eq]; positivity

theorem sum_toll (B n : ℕ) :
    ∑ s ∈ Ico B n, toll s ≤ 1/(B+1:ℝ) := by
  rcases le_total B n with h|h
  · have he := sum_Ico_sub (fun i : ℕ ↦ 1/((i:ℝ)+1)) h
    simp only [toll,sum_sub_distrib] at he ⊢
    linarith [show 0 < 1/((n:ℝ)+1) by positivity]
  · rw [Ico_eq_empty_of_le h,sum_empty]; positivity

theorem eventually_toll (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, 1/((↑(m^4):ℝ)+1) ≤ ε := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (1/ε))] with m hm
  have he : (m:ℝ) ≤ (↑(m^4):ℝ) := Nat.cast_le.mpr (Nat.le_self_pow (by decide) m)
  rw [div_le_iff₀ (by positivity),mul_comm,← div_le_iff₀ hε]
  exact (show 1/ε ≤ (m:ℝ) from hm).trans (he.trans (le_add_of_nonneg_right zero_le_one))

theorem sqrt_power (h : m^4 ≤ s) : (m:ℝ)^2 ≤ √s := by
  rw [← sqrt_sq (sq_nonneg (m:ℝ))]
  apply sqrt_le_sqrt
  rw [← pow_mul]
  exact_mod_cast h

theorem eventually_poly_sqrt (C : ℝ) (d : ℕ) :
    ∀ᶠ s : ℕ in atTop, C*(s:ℝ)^d ≤ exp (√s/2) := by
  have ht : Tendsto (fun s : ℕ ↦ √(s:ℝ)/2) atTop atTop :=
    (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_div_const
      (by norm_num : (0:ℝ) < 2)
  filter_upwards [((tendsto_exp_div_pow_atTop (2*d)).comp ht).eventually
    (eventually_ge_atTop (C*4^d)),eventually_gt_atTop 0] with s he hs
  change C*4^d ≤ exp (√(s:ℝ)/2)/(√s/2)^(2*d) at he
  rw [le_div_iff₀ (by positivity),pow_mul,div_pow,sq_sqrt (by positivity),
    mul_assoc,← mul_pow,show 4*((s:ℝ)/2^2) = s by ring] at he
  exact he

theorem eventually_scale {P : ℕ → Prop} (h : ∀ᶠ s : ℕ in atTop, P s) :
    ∀ᶠ m : ℕ in atTop, ∀ s ≥ m^4, P s := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop K] with m hm s hs
  exact hK _ (hm.trans ((Nat.le_self_pow (by decide) _).trans hs))

def rate (s : ℕ) := exp (-√(s:ℝ))

theorem rate_pos (s : ℕ) : 0 < rate s := exp_pos _

theorem rate_le (s : ℕ) : rate s ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (sqrt_nonneg _))

theorem eventually_visit_factor :
    ∀ᶠ m : ℕ in atTop, ∀ s ≥ m^4, (256:ℝ)^(m+1) ≤ exp (√s/2) := by
  filter_upwards [eventually_ge_atTop 1024] with m hm s hs
  have h₀ : (1024:ℝ) ≤ m := by exact_mod_cast hm
  have h : (256:ℝ) ≤ exp 256 := by linarith [add_one_le_exp 256]
  refine (pow_le_pow_left₀ (by norm_num) h (m+1)).trans ?_
  rw [← exp_natCast_mul,exp_le_exp,Nat.cast_succ]
  nlinarith [sqrt_power hs]

theorem eventually_rate_toll (C : ℝ) (hC : 0 ≤ C) (d : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ s ≥ m^4, C*(s:ℝ)^d*256^(m+1)*rate s ≤ toll s := by
  filter_upwards [eventually_scale (eventually_poly_sqrt (C*6) (d+2)),
    eventually_visit_factor,eventually_ge_atTop 1] with m ht hg hm s hs
  have h₁ : (1:ℝ) ≤ s := by exact_mod_cast hm.trans ((Nat.le_self_pow (by decide) _).trans hs)
  have he : ((s:ℝ)+1)*(s+2) ≤ 6*s^2 := by nlinarith
  rw [toll_eq,rate,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have h₂ := mul_le_mul (ht s hs) (hg s hs) (by positivity) (exp_pos _).le
  rw [← exp_add,add_halves,pow_add] at h₂
  linarith only [h₂,mul_le_mul_of_nonneg_left he
    (show 0 ≤ C*(s:ℝ)^d*256^(m+1) by positivity)]

theorem eventually_sqrt_le (hc : 0 < c) :
    ∀ᶠ s : ℕ in atTop, √(s:ℝ) ≤ c*s := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (1/c^2))] with s hs
  have hh := (div_le_iff₀ (by positivity : 0 < c^2)).mp (show 1/c^2 ≤ (s:ℝ) from hs)
  rw [sqrt_le_iff]
  exact ⟨by positivity,by linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) s)]⟩

theorem eventually_rate (hc : 0 < c) : ∀ᶠ s : ℕ in atTop, exp (-(c*s)) ≤ rate s :=
  (eventually_sqrt_le hc).mono fun _ he ↦ exp_le_exp.mpr (neg_le_neg he)

theorem eventually_root_budget (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, ∀ s ≥ m^4, m*√(s:ℝ) ≤ c*s := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (1/c))] with m hm s hs
  have he := (div_le_iff₀ hc).mp (show 1/c ≤ (m:ℝ) from hm)
  have h₁ : (m:ℝ) ≤ c*√s := by
    linarith [mul_le_mul_of_nonneg_left (sqrt_power hs) hc.le,
      mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) m)]
  exact (mul_le_mul_of_nonneg_right h₁ (sqrt_nonneg _)).trans_eq
    (by rw [mul_assoc,mul_self_sqrt (by positivity)])

end Waterman
