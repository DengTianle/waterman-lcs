module

public import Formalization.CutCount

/-!
# Choosing the simultaneous scales

The lane count is the ceiling of exp(bt/10). Round the coefficient of
the linear block size up once, so k is an exact multiple of t. The
information tolerance is fixed before choosing the gain g.
-/

@[expose] public section
noncomputable section
open Real Filter
namespace Waterman.Slab

variable {b C g c η τ : ℝ} {a t : ℕ} {pr : Prices}

def lanes (b : ℝ) (t : ℕ) := ⌈exp (b/10*t)⌉₊

theorem lanes_grow (hb : 0 < b) : Tendsto (lanes b) atTop atTop :=
  tendsto_nat_ceil_atTop.comp (tendsto_exp_atTop.comp (Tendsto.const_mul_atTop
    (by positivity : 0 < b/10) tendsto_natCast_atTop_atTop))

theorem lanes_lower (b : ℝ) (t : ℕ) : exp (b/10*t) ≤ lanes b t := Nat.le_ceil _

theorem lanes_upper (hb : 0 < b) (t : ℕ) : (lanes b t:ℝ) ≤ 2*exp (b/10*t) := by
  have hh := Nat.ceil_lt_add_one (exp_pos (b/10*t)).le
  unfold lanes
  linarith only [hh,one_le_exp_iff.mpr (show 0 ≤ b/10*t by positivity)]

theorem threshold_le {m : ℕ} (h : 1 ≤ m) : (threshold m:ℝ) ≤ 65*(m:ℝ)^5 := by
  have he : (1:ℝ) ≤ m := by exact_mod_cast h
  have ht : (1:ℝ) ≤ (m:ℝ)^4 := one_le_pow₀ he
  unfold threshold
  push_cast
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) m)]

theorem eventually_threshold (hb : 0 < b) :
    ∀ᶠ t : ℕ in atTop, (threshold (lanes b t):ℝ) < exp (b*t) := by
  have hg : Tendsto (fun t : ℕ ↦ exp (b/2*t)) atTop atTop :=
    tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (by positivity : 0 < b/2)
      tendsto_natCast_atTop_atTop)
  filter_upwards [hg.eventually (eventually_gt_atTop (65*2^5)),
    (lanes_grow hb).eventually (eventually_ge_atTop 1)] with t ht hm
  refine lt_of_le_of_lt (threshold_le hm) ?_
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (lanes_upper hb t) 5) (by norm_num)) ?_
  rw [mul_pow,← mul_assoc,← exp_natCast_mul]
  have e : (↑(5:ℕ):ℝ)*(b/10*t) = b/2*t := by push_cast; ring
  rw [e]
  exact (mul_lt_mul_of_pos_right ht (exp_pos _)).trans_eq (by rw [← exp_add]; congr 1; ring)

theorem eventually_block (hb : 0 < b) (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, 4*(a*t) ≤ (lanes b t)^4 := by
  filter_upwards [eventually_mul_le_exp (4*a) (by positivity : 0 < b/10)] with t h
  apply le_trans _ (Nat.le_self_pow (by decide) _)
  rw [← mul_assoc]
  exact_mod_cast h.trans (lanes_lower b t)

theorem coefficient (hC : 0 < C) (hg : 0 < g) (ht : g ≤ τ) :
    ∃ a : ℕ, 0 < a ∧ 2*C ≤ g*a ∧ g*a ≤ 2*C+τ := by
  have h : 0 < 2*C/g := by positivity
  refine ⟨⌈2*C/g⌉₊,Nat.ceil_pos.mpr h,?_,?_⟩
  · rw [mul_comm g,← div_le_iff₀ hg]
    exact Nat.le_ceil _
  · have hh := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one h.le).le hg.le
    rw [add_mul,div_mul_cancel₀ _ hg.ne'] at hh
    linarith

theorem eventually_settings (hb : 0 < b) (hg : 0 < g) (ht : g ≤ pr.τ)
    (ha : 0 < a) (hu : 2*C ≤ g*a) :
    ∀ᶠ t : ℕ in atTop, Settings pr (a*t) (lanes b t) g (C*t) := by
  have hK : Tendsto (fun t : ℕ ↦ a*t) atTop atTop :=
    tendsto_atTop_mono (fun t ↦ Nat.le_mul_of_pos_left t ha) tendsto_id
  filter_upwards [eventually_block hb a,hK.eventually (eventually_gt_atTop 0),
    (lanes_grow hb).eventually (eventually_gt_atTop 0),
    (exp_decay (sq_pos_of_pos hg) |>.comp hK).eventually
      (gt_mem_nhds (show (0:ℝ) < 1/32 by norm_num))] with t hs hk hm he
  refine ⟨hg,ht,hk,hm,?_,hs,he⟩
  rw [Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) t)]

theorem eventually_supply (hg : 0 < g) (hη : 0 < η) (hc : 0 < c) (ha : 0 < a)
    (hz : 8*η*(g*a) ≤ b/10)
    (h : ∀ᶠ k : ℕ in atTop, ∀ v, Band pr.ρ v k → ∃ Q, Strong η g c k v Q) :
    ∀ᶠ t : ℕ in atTop, Nonempty (Supply (a*t) (lanes b t) pr.ρ g) := by
  have hK : Tendsto (fun t : ℕ ↦ a*t) atTop atTop :=
    tendsto_atTop_mono (fun t ↦ Nat.le_mul_of_pos_left t ha) tendsto_id
  have hn : Tendsto (fun k : ℕ ↦ η*g*(k:ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
  filter_upwards [hK.eventually h,(hn.comp hK).eventually (eventually_ge_atTop 1),
    ((exp_decay hc).comp hK).eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))]
    with t he ht hp
  have clip : exp (8*(η*g*↑(a*t))) ≤ lanes b t := by
    refine le_trans (exp_le_exp.mpr ?_) (lanes_lower b t)
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg (α := ℝ) t)]
  refine ⟨⟨fun v hv ↦ Classical.choice ?_⟩⟩
  obtain ⟨Q,hQ⟩ := he v hv
  exact hQ.ticket ht clip (le_of_lt hp)

end Waterman.Slab
