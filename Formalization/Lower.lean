module

public import Formalization.Choose

/-!
# Linear variance from below for the fair binary LCS

The uniform coupling and the price estimates supply all parameters of
the slab argument. The resulting cut estimate is the input to the
constant-block covariance inequality.
-/

@[expose] public section
noncomputable section
open Real Filter
namespace Waterman
open Slab

/-- Equation (1) of the paper, in expected row-count form. -/
theorem cut_estimate : CutEstimate := by
  intro b C ε hb hC hε
  obtain ⟨pr⟩ := prices_exist
  let η := b/(80*(2*C+pr.τ))
  have hτ := pr.tau_pos
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨g,c,hg,hgτ,hc,hstrong⟩ := uniform_coupling pr.rho_pos hη hτ
  obtain ⟨a,ha,hu,hg'⟩ := coefficient hC hg hgτ
  have hz : 8*η*(g*a) ≤ b/10 := by
    refine (mul_le_mul_of_nonneg_left hg' (by positivity : 0 ≤ 8*η)).trans_eq ?_
    unfold η
    field_simp
    ring
  have hK : Tendsto (fun t : ℕ ↦ a*t) atTop atTop :=
    tendsto_atTop_mono (fun t ↦ Nat.le_mul_of_pos_left t ha) tendsto_id
  filter_upwards [count_small pr hg hε _ _ (lanes_grow hb) hK,
    eventually_settings hb hg hgτ ha hu,eventually_threshold hb,
    eventually_supply (pr := pr) hg hη hc ha hz hstrong] with t h hset ht hsup
  exact h b C hset ht hsup.some

/-- The new lower bound. The two length-n binary words are independently uniform. -/
theorem waterman_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * n ≤ variance n :=
  linearLower_of_cut cut_estimate

end Waterman
