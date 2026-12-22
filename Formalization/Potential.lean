module

public import Formalization.Fractional

/-!
# A Lipschitz lower bound for coverage

Maximize over the finite collection of weights obtained from all lane
tuples of the given lengths. At the actual tuple the corresponding
weights give a high mean. For arbitrary weights changing one letter in
an active lane changes the potential by at most one.
-/

@[expose] public section
noncomputable section
open Real Finset Classical
namespace Waterman

variable {k m l : ℕ} {g ρ : ℝ} {w y z : Word}

def ramp (k l : ℕ) (g : ℝ) (w y : Word) :=
  min (g*k) (max 0 (L w y - (M k l + 3*g*k)))

theorem ramp_lip (k l : ℕ) (g : ℝ) (w : Word) : BitLip l (ramp k l g w) := by
  intro a b t u h
  have he := bitLip_L_right l w a b t u h
  unfold ramp
  rw [← min_add_add_right,← max_add_add_right]
  apply min_le_min (by linarith)
  apply max_le_max <;> linarith

namespace Supply
variable (T : Supply k m ρ g) (v : Widths m) {Z Y : Bundle m}

def value (Y Z : Bundle m) :=
  (U k).E fun w ↦ ∑ i, T.share v w Z i * ramp k (v i) g w (Y i)

def potential (Y : Bundle m) :=
  (draw v).supp.sup' (draw v).supp_nonempty (T.value v Y)

theorem potential_ge (hz : Z ∈ (draw v).supp) (Y : Bundle m) :
    T.value v Y Z ≤ T.potential v Y := le_sup' _ hz

theorem potential_eq (Y : Bundle m) :
    ∃ Z ∈ (draw v).supp, T.potential v Y = T.value v Y Z :=
  exists_mem_eq_sup' _ _

theorem value_self (Y : Bundle m) :
    T.value v Y Y = ((U k).E fun w ↦ ∑ i, T.share v w Y i) * (g*k) := by
  rw [value,← Law.E_mul]
  apply Law.E_congr
  intro w _
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rcases (T.share_nonneg v w Y i).eq_or_lt with e|e
  · rw [← e,zero_mul,zero_mul]
  · have hh := (T.good (e.trans_le (T.share_le ..))).2
    rw [ramp,min_eq_left (le_max_of_le_right (by linarith))]

theorem mean_potential (hm : 0 < m) (hg : 0 < g) (he : Eligible k ρ v) :
    m/8*(g*k) ≤ (draw v).E (T.potential v) := by
  refine le_trans (mul_le_mul_of_nonneg_right (T.mean_total v hm he) (by positivity)) ?_
  rw [← Law.E_mul]
  apply Law.E_le
  intro y hy
  rw [← T.value_self v]
  exact T.potential_ge v hy y

theorem share_zero (w : Word) (Z : Bundle m) (i : Fin m) (h : ¬Band ρ (v i) k) :
    T.share v w Z i = 0 :=
  le_antisymm (le_of_not_gt (fun e ↦ h (T.good (e.trans_le (T.share_le ..))).1))
    (T.share_nonneg ..)

theorem value_lip (hz : Z ∈ (draw v).supp) (Y : Bundle m) (i : Fin m) :
    BitLip (v i) (fun y ↦ T.value v (Function.update Y i y) Z) (ind (Band ρ (v i) k)) := by
  intro a b t u he
  dsimp only
  have hh : (U k).E (fun w ↦ T.share v w Z i) ≤ ind (Band ρ (v i) k) := by
    by_cases h : Band ρ (v i) k
    · rw [ind_of_true h]
      exact T.share_right v hz i
    · simp only [T.share_zero v _ Z i h,Law.E_const,ind_of_false h,le_refl]
  refine le_trans ?_ (add_le_add_right hh _)
  rw [value,value,← Law.E_add]
  apply Law.E_mono
  intro w
  conv_rhs => rhs; rw [← show (∑ j, if j = i then T.share v w Z j else 0) =
    T.share v w Z i by simp]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases e : j = i
  · subst j
    rw [Function.update_self,Function.update_self,ite_eq_left rfl]
    exact (mul_le_mul_of_nonneg_left (ramp_lip k _ g w a b t u he)
      (T.share_nonneg v w Z i)).trans_eq (by ring)
  · simp only [Function.update_of_ne e,ite_eq_right e,add_zero,le_refl]

theorem potential_lip (i : Fin m) (Y : Bundle m) :
    BitLip (v i) (fun y ↦ T.potential v (Function.update Y i y)) (ind (Band ρ (v i) k)) := by
  intro a b t u he
  dsimp only
  obtain ⟨Z,hZ,h⟩ := T.potential_eq v (Function.update Y i (a ++ [t] ++ b))
  rw [h]
  exact (T.value_lip v hZ Y i a b t u he).trans (add_le_add_left (T.potential_ge v hZ _) _)

theorem subG (hρ : 0 < ρ) :
    SubG (draw v) (T.potential v) (2*k*m) := by
  refine (subG_draw v _ _ (T.potential_lip v)).mono ?_
  calc
    _ ≤ ∑ _ : Fin m, 2*(k:ℝ) := by
      apply sum_le_sum
      intro i _
      by_cases he : Band ρ (v i) k
      · rw [ind_of_true he,one_pow,mul_one]
        exact_mod_cast he.upper hρ
      · rw [ind_of_false he,zero_pow (by decide),mul_zero]
        positivity
    _ = _ := by simp [mul_comm]

end Supply
end Waterman
