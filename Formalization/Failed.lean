module

public import Formalization.Conflicts

/-!
# Simultaneous bound on the number of failed starting rows

The estimate holds for any family of local tests whose fixed-location
failure probabilities decrease exponentially in the width.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Classical
namespace Waterman.Slab

variable {s m n : ℕ} {c u : ℝ} {p : Input} {D : ℕ → Data m → Prop}

theorem overhead_le (hs : 1 ≤ s) (hm : m ≤ s) :
    overhead m s ≤ 100000*s^3*256^(m+1) := by
  have ht : 1 ≤ 256^(m+1) := one_le_pow₀ (by decide)
  have h₁ : 2*s+1 ≤ 3*s^3*256^(m+1) := by
    have := Nat.le_self_pow (by decide : 3 ≠ 0) s
    exact le_trans (by omega) (Nat.le_mul_of_pos_right _ ht)
  unfold overhead visitCap
  calc
    _ ≤ 3*s^3*256^(m+1) + s*((17*s)*(256^(m+1)*(64*(66*s)))) := by
      exact Nat.add_le_add h₁ (Nat.mul_le_mul hm (Nat.mul_le_mul (by omega)
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))))
    _ = 71811*s^3*256^(m+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

def someFailed (m : ℕ) (D : ℕ → Data m → Prop) (u : ℝ) (i : ℕ) (p : Input) :=
  ∃ s ≥ m^4, failed s (D s) u i p

theorem failed_sum (n : ℕ) (D : ℕ → Data m → Prop) (u : ℝ) :
    rows n 0 (someFailed m D u) ≤ ∑ s ∈ Ico (m^4) (n+1), rows n 0 (failed s (D s) u) := by
  unfold rows Law.P
  rw [sum_comm (s := Ico _ _)]
  apply sum_le_sum
  intro i _
  rw [← Law.E_sum]
  apply Law.E_le
  intro p hp
  apply indicator_sum
  rintro ⟨s,hs,z,h⟩
  have he := h.ready.room.trans_eq (mem_pair.mp hp).1
  exact ⟨s,mem_Ico.mpr ⟨hs,by omega⟩,z,h⟩

theorem failed_rare (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, ∀ n (u : ℝ) (D : ℕ → Data m → Prop),
      (∀ s ≥ m^4, TestBound n s (D s) c) →
      rows n 0 (someFailed m D u) ≤ (↑(2*n+1):ℝ)*(1/((↑(m^4):ℝ)+1)) := by
  filter_upwards [eventually_ge_atTop 1,affordable hc,
    eventually_rate_toll 100000 (by norm_num) 3] with m hm ha ht n u D hd
  refine (failed_sum n D u).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_toll (m^4) (n+1)) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro s hs
  have h := (mem_Ico.mp hs).1
  have hms := (Nat.le_self_pow (by decide : 4 ≠ 0) m).trans h
  have hs' := hm.trans hms
  refine (failed_rows hm hs' (hd s h) (ha s h) u).trans ?_
  rw [mul_comm (rate s),mul_assoc,mul_comm (rate s)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (ht s h)
  apply mul_le_mul_of_nonneg_right _ (rate_pos _).le
  exact_mod_cast overhead_le hs' hms

end Waterman.Slab
