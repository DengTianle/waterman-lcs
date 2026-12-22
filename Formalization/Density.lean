module

public import Formalization.Uniform

/-!
# Truncating a high-score coupling

We use a constant coverage target. This permits truncation at m and a
direct second-moment estimate. The negative part of the log likelihood
ratio costs at most one in the information bound.
-/

@[expose] public section
noncomputable section
open Real Finset Classical
namespace Waterman

variable {α β : Type}

namespace Law
variable {μ ν : Law α} {t : ℝ}

def density (μ ν : Law α) (x : α) := μ.mass x / ν.mass x

theorem density_nonneg (μ ν : Law α) (x : α) : 0 ≤ μ.density ν x :=
  div_nonneg (μ.mass_nonneg x) (ν.mass_nonneg x)

theorem AC.change (h : μ.AC ν) (f : α → ℝ) :
    ν.E (fun x ↦ f x * μ.density ν x) = μ.E f := by
  rw [ν.sum_E,μ.sum_E_of_subset h]
  apply sum_congr rfl
  intro x hx
  have hν := ν.mem_supp.mp hx
  rw [density]
  field_simp

theorem density_reverse (μ ν : Law α) : μ.E (ν.density μ) ≤ 1 := by
  rw [μ.sum_E]
  refine le_trans ?_ (ν.sum_mass_le μ.supp)
  apply sum_le_sum
  intro x hx
  have hμ := μ.mem_supp.mp hx
  rw [density,mul_div_cancel₀ _ hμ.ne']

theorem AC.density_tail (h : μ.AC ν) (t : ℝ) :
    t * μ.P (fun x ↦ exp t < μ.density ν x) ≤ μ.KL ν + 1 := by
  refine le_trans ?_ (add_le_add_right (density_reverse μ ν) _)
  rw [P,KL,← mul_E,← E_add]
  apply μ.E_le
  intro x hx
  have hμ := μ.mem_supp.mp hx
  have hν := ν.mem_supp.mp (h hx)
  by_cases he : exp t < μ.density ν x
  · rw [ind_of_true he,mul_one]
    have hh := log_lt_log (exp_pos _) he
    rw [log_exp,density,log_div hμ.ne' hν.ne'] at hh
    exact le_add_of_le_of_nonneg hh.le (density_nonneg ..)
  · rw [ind_of_false he,mul_zero,density]
    have hh := log_le_sub_one_of_pos (div_pos hν hμ)
    rw [log_div hν.ne' hμ.ne'] at hh
    linarith

end Law

namespace Couples
variable {Q : Law (α × β)} {μ : Law α} {ν : Law β}

theorem density_left (h : Couples Q μ ν) {x : α} (hx : x ∈ μ.supp) :
    ν.E (fun y ↦ Q.density (μ.prod ν) (x,y)) = 1 := by
  have he := h.ac.change (fun p ↦ ind (p.1 = x))
  rw [Law.E_prod,h.E_fst (fun a ↦ ind (a = x))] at he
  simp only [Law.mul_E] at he
  rw [Law.E_at] at he
  exact mul_left_cancel₀ (μ.mem_supp.mp hx).ne' (he.trans (mul_one (μ.mass x)).symm)

theorem density_right (h : Couples Q μ ν) {y : β} (hy : y ∈ ν.supp) :
    μ.E (fun x ↦ Q.density (μ.prod ν) (x,y)) = 1 := by
  have he := h.ac.change (fun p ↦ ind (p.2 = y))
  rw [Law.E_prod,Law.comm,h.E_snd (fun b ↦ ind (b = y))] at he
  simp only [Law.mul_E] at he
  rw [Law.E_at] at he
  exact mul_left_cancel₀ (ν.mem_supp.mp hy).ne' (he.trans (mul_one (ν.mass y)).symm)

end Couples

/-- A subdensity supported on high-scoring pairs, with both conditional
means at most one. -/
structure Ticket (k v m : ℕ) (g : ℝ) where
  ψ : Word → Word → ℝ
  nonneg : ∀ w y, 0 ≤ ψ w y
  cap : ∀ w y, ψ w y ≤ m
  high : ∀ w y, 0 < ψ w y → M k v + 4*g*k ≤ L w y
  left : ∀ w ∈ (U k).supp, (U v).E (ψ w) ≤ 1
  right : ∀ y ∈ (U v).supp, (U k).E (fun w ↦ ψ w y) ≤ 1
  total : 1/2 ≤ (pair k v).E (fun p ↦ ψ p.1 p.2)

variable {k m v : ℕ} {η g c ρ : ℝ} {Q : Law Input}

theorem Strong.ticket (h : Strong η g c k v Q) (h₁ : 1 ≤ η*g*k)
    (h₂ : exp (8*(η*g*k)) ≤ m) (h₃ : exp (-(c*k)) ≤ 1/4) : Nonempty (Ticket k v m g) := by
  let q := Q.density (pair k v)
  let good := fun p ↦ ¬(score p < G k v + 4*g*k) ∧ ¬(exp (8*(η*g*k)) < q p)
  let ψ := fun w y ↦ ind (good (w,y)) * q (w,y)
  have hp (p : Input) : 0 ≤ q p := Law.density_nonneg ..
  have le (w y : Word) : ψ w y ≤ q (w,y) :=
    mul_le_of_le_one_left (hp _) (ind_le_one _)
  refine ⟨ψ,fun w y ↦ mul_nonneg (ind_nonneg _) (hp _),?_,?_,?_,?_,?_⟩
  · intro w y
    by_cases hg : good (w,y)
    · exact (le w y).trans ((le_of_not_gt hg.2).trans h₂)
    · simp [ψ,hg]
  · intro w y ht
    have hh : good (w,y) := by_contra fun e ↦ by simp [ψ,e] at ht
    exact (add_le_add_left (M_le_G k v) _).trans (le_of_not_gt hh.1)
  · intro w hw
    exact ((U v).E_mono (le w)).trans_eq (h.laws.density_left hw)
  · intro y hy
    exact ((U k).E_mono (fun w ↦ le w y)).trans_eq (h.laws.density_right hy)
  · have hh : Q.P (fun p ↦ exp (8*(η*g*k)) < q p) ≤ 1/4 := by
      have he := h.laws.ac.density_tail (8*(η*g*k))
      rw [h.laws.KL] at he
      apply le_of_mul_le_mul_left _ (show 0 < 8*(η*g*k) by linarith)
      exact he.trans (by linarith [h.info])
    change 1/2 ≤ (pair k v).E (fun p ↦ ind (good p) * q p)
    rw [show (pair k v).E (fun p ↦ ind (good p)*q p) = Q.P good from
      h.laws.ac.change (fun p ↦ ind (good p))]
    have hmass : 1 ≤ Q.P good + Q.P (fun p ↦ score p < G k v + 4*g*k) +
        Q.P (fun p ↦ exp (8*(η*g*k)) < q p) := by
      rw [Law.P,Law.P,Law.P,← Law.E_add,← Law.E_add,← Q.E_const 1]
      apply Q.E_mono
      intro p
      unfold good ind
      split_ifs <;> norm_num
      tauto
    linarith [h.tail]

end Waterman
