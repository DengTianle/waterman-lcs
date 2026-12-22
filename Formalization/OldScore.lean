module

public import Formalization.Flood
public import Formalization.Coverage

/-!
# Original scores and prices on a fixed piece

All three deviations have an exponential tail on pieces of length at
most 65536k. For longer pieces the length penalty in the generating sum
already covers the trivial probability bound of one.
-/

@[expose] public section
noncomputable section
open Real Filter Finset
namespace Waterman

theorem Law.P_or {α : Type} (μ : Law α) (A B : α → Prop) :
    μ.P (fun x ↦ A x ∨ B x) ≤ μ.P A + μ.P B := by
  rw [P,P,P,← E_add]
  apply E_mono
  intro x
  by_cases h : A x
  · exact (ind_le_one _).trans (by rw [ind_of_true h]; exact le_add_of_nonneg_right (ind_nonneg _))
  · simp [h]

namespace Grid
open Slab

variable {k l m : ℕ} {g : ℝ} {pr : Prices}

def exponent (g : ℝ) := g^2/1048576

theorem exponent_pos (hg : 0 < g) : 0 < exponent g := by unfold exponent; positivity

structure Fine (pr : Prices) (k : ℕ) (g : ℝ) (x y : Word) : Prop where
  old : L x y ≤ M k y.length + g*k/2
  short : M (pr.h k) y.length ≤ fresh (pr.h k) y + g*k/2
  long : M (pr.l k) y.length ≤ fresh (pr.l k) y + g*k/2

theorem tail_cost (g : ℝ) {d : ℝ} (hd : d ≤ 65537*k) :
    exp ((g/65536)^2*d/8 - g/65536*(g*k/2)) ≤ exp (-(4*exponent g*k)) := by
  rw [exp_le_exp,exponent]
  linarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg g),
    mul_nonneg (sq_nonneg g) (Nat.cast_nonneg (α := ℝ) k)]

theorem short_tail (hg : 0 < g) (hl : l ≤ 65536*k) (a : ℕ) :
    (pair k l).P (fun p ↦ ¬M a p.2.length ≤ fresh a p.2 + g*k/2) ≤
      exp (-(4*exponent g*k)) := by
  simp only [Law.P,E_pair,Law.E_const]
  have he := (bitLip_fresh l a).unit.lower (show 0 ≤ g/65536 by positivity) (g*k/2)
  refine le_trans ((U l).P_le ?_) (he.trans (tail_cost _ ?_))
  · intro y hy h
    rw [E_fresh]
    rw [mem_U.mp hy] at h
    linarith
  · exact_mod_cast (show l ≤ 65537*k by omega)

theorem long_tail (hg : 0 < g) (hl : l ≤ 65536*k) :
    (pair k l).P (fun p ↦ ¬L p.1 p.2 ≤ M k p.2.length + g*k/2) ≤
      exp (-(4*exponent g*k)) := by
  have he := (subG_pair k l).upper (show 0 ≤ g/65536 by positivity) (g*k/2)
  refine le_trans ((pair k l).P_le ?_) (he.trans (tail_cost _ ?_))
  · intro p hp h
    rw [(mem_pair.mp hp).2] at h
    exact (not_le.mp h).le
  · exact_mod_cast (show k+l ≤ 65537*k by omega)

theorem fine_prob (pr : Prices) (hg : 0 < g) (hl : l ≤ 65536*k)
    (hk : 1 ≤ exponent g*k) :
    (pair k l).P (fun p ↦ ¬Fine pr k g p.1 p.2) ≤ exp (-(2*exponent g*k)) := by
  have h₁ := short_tail hg hl (pr.h k)
  have h₂ := short_tail hg hl (pr.l k)
  have h₃ := long_tail hg hl
  refine le_trans ((pair k l).P_le ?_) (((pair k l).P_or _ _).trans
    ((add_le_add h₃ (((pair k l).P_or _ _).trans (add_le_add h₁ h₂))).trans ?_))
  · intro p _ h
    exact or_iff_not_imp_left.mpr fun he ↦ or_iff_not_imp_left.mpr fun he' ↦
      fun e ↦ h ⟨not_not.mp he,not_not.mp he',e⟩
  · have he : 3 ≤ exp (2*exponent g*k) := by linarith [add_one_le_exp (2*exponent g*k)]
    have hh := mul_le_mul_of_nonneg_right he (exp_pos (-(4*exponent g*k))).le
    rw [← exp_add,show 2*exponent g*k+ -(4*exponent g*k) = -(2*exponent g*k) by ring] at hh
    linarith only [hh]

def old (pr : Prices) (k : ℕ) (g : ℝ) : Event 1 :=
  fun _ p ↦ ¬Fine pr k g p.1 (p.2 0)

def new (k : ℕ) (ρ g : ℝ) (m : ℕ) : Event m :=
  fun v p ↦ Miss k ρ g v p.2

theorem old_bound (pr : Prices) (hg : 0 < g) (hk : 1 ≤ exponent g*k) :
    RowBound k (old pr k g) (exponent g) (exponent g/32768) := by
  intro u
  have he := exponent_pos hg
  have h : (law k u).P (old pr k g u) =
      (pair k (u 0)).P (fun p ↦ ¬Fine pr k g p.1 p.2) := by
    rw [Law.P,Law.P,law,Law.E_prod,E_pair]
    exact Law.E_congr _ fun x _ ↦ E_lane u 0 (fun y ↦ ind (¬Fine pr k g x y))
  rw [h,Nat.cast_one,mul_one]
  rcases le_or_gt (u 0) (65536*k) with hl|hl
  · exact (fine_prob pr hg hl hk).trans (exp_le_exp.mpr (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (size_nonneg _))))
  · refine (Law.P_le_one ..).trans (one_le_exp_iff.mpr ?_)
    have hh : 65536*(k:ℝ) ≤ size u := by simpa [size] using
      (show 65536*(k:ℝ) ≤ (u 0:ℝ) by exact_mod_cast hl.le)
    linarith only [mul_le_mul_of_nonneg_left hh he.le]

theorem new_bound (T : Supply k m pr.ρ g) (hm : 0 < m) (hg : 0 < g) :
    RowBound k (new k pr.ρ g m) (exponent g) (exponent g/32768) := by
  intro u
  simp only [new,Law.P,law,Law.E_prod,Law.E_const]
  refine (T.miss_prob hm hg pr.rho_pos u).trans (exp_le_exp.mpr ?_)
  apply le_add_of_le_of_nonneg _ (mul_nonneg (div_nonneg (exponent_pos hg).le
    (by norm_num)) (size_nonneg _))
  unfold exponent
  linarith only [show 0 ≤ g^2*k*m by positivity]

end Grid
end Waterman
