module

public import Formalization.Pieces

/-!
# A sum over all ordered disjoint assignments

Instead of enumerating grids and their nondecreasing endpoint lists,
we sum over gaps and lengths of successive failing blocks. A small
exponential penalty on used letters pays for all the choices. In the
one-lane test part of the penalty also pays for very long pieces.
-/

@[expose] public section
noncomputable section
open Real Finset
namespace Waterman.Grid
open Slab

abbrev Event (m : ℕ) := Widths m → Data m → Prop

variable {m n k d i : ℕ} {a u v : Widths m} {b r : ℝ} {D : Event m}

def RowBound (k : ℕ) (D : Event m) (b r : ℝ) :=
  ∀ u, (law k u).P (D u) ≤ exp (-(2*b*k*m) + r*size u)

def fee (k : ℕ) (b r : ℝ) (i : ℕ) (a u : Widths m) :=
  exp (b*k*m - 2*r*(i+size a+size u))

def term (k : ℕ) (D : Event m) (b r : ℝ) (i : ℕ) (a u : Widths m)
    (F : Data m → ℝ) (p : Data m) :=
  fee k b r i a u * (ind (D u (piece p i k a u)) * F (rest p (i+k) (a+u)))

def Z (k : ℕ) (D : Event m) (b r : ℝ) : ℕ → ℕ → Widths m → Data m → ℝ
  | 0, _, _, _ => 1
  | d+1, n, v, p => 1 +
    ∑ i ∈ starts n k, ∑ a ∈ options v, ∑ u ∈ options (v-a), term k D b r i a u
      (Z k D b r d (n-(i+k)) (v-a-u)) p

theorem term_nonneg {F : Data m → ℝ} (h : ∀ p, 0 ≤ F p)
    (k : ℕ) (D : Event m) (b r : ℝ) (i : ℕ) (a u : Widths m) (p : Data m) :
    0 ≤ term k D b r i a u F p :=
  mul_nonneg (exp_pos _).le (mul_nonneg (ind_nonneg _) (h _))

theorem Z_base (k : ℕ) (D : Event m) (b r : ℝ) (d n : ℕ) (v : Widths m) (p : Data m) :
    1 ≤ Z k D b r d n v p := by
  induction d generalizing n v p with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Z]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
      sum_nonneg fun _ _ ↦ term_nonneg (fun p ↦ zero_le_one.trans (ih _ _ p)) ..)

theorem Z_nonneg (k : ℕ) (D : Event m) (b r : ℝ) (d n : ℕ) (v : Widths m) (p : Data m) :
    0 ≤ Z k D b r d n v p := zero_le_one.trans (Z_base ..)

theorem E_term (hr : 0 < r) (h : RowBound k D b r) (hi : i+k ≤ n)
    (ha : a ≤ v) (hu : u ≤ v-a) {F : Data m → ℝ}
    (he : (law (n-(i+k)) (v-a-u)).E F ≤ 2) :
    (law n v).E (term k D b r i a u F) ≤
    exp (-(r*i)) * (exp (-(r*size a)) * (exp (-(r*size u))*exp (1-b*k*m))) := by
  unfold term
  rw [Law.mul_E,E_piece hi ha hu (fun x ↦ ind (D u x)) F]
  have ht := he.trans (show 2 ≤ exp 1 by linarith [add_one_le_exp 1])
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht
    (Law.P_nonneg _ (D u))) (exp_pos _).le) ?_
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (h u) (exp_pos _).le) (exp_pos _).le) ?_
  simp only [fee,← exp_add,exp_le_exp]
  linarith only [mul_nonneg hr.le (size_nonneg a),mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) i)]

theorem total_fee (hm : 0 < m) (hr : 0 < r) (hc : 3*geomCost r + 1 ≤ b*k)
    (n : ℕ) (v : Widths m) :
    ∑ i ∈ starts n k, ∑ a ∈ options v, ∑ u ∈ options (v-a),
      exp (-(r*i)) * (exp (-(r*size a)) * (exp (-(r*size u))*exp (1-b*k*m))) ≤ 1 := by
  have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₀ := geomCost_nonneg hr
  have gap : ∑ i ∈ starts n k, exp (-(r*i)) ≤ exp (geomCost r) := by
    rw [exp_geomCost hr]; exact geom_exp_le hr _
  calc
    _ ≤ ∑ i ∈ starts n k, exp (-(r*i)) *
          (exp (m*geomCost r) * (exp (m*geomCost r)*exp (1-b*k*m))) := by
      apply sum_le_sum
      intro i _
      simp only [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_options hr v) (by positivity))
      rw [sum_mul]
      apply sum_le_sum
      intro a _
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (sum_options hr _) (exp_pos _).le)
        (exp_pos _).le
    _ ≤ _ := by
      rw [← sum_mul]
      refine le_trans (mul_le_mul_of_nonneg_right gap (by positivity)) ?_
      simp only [← exp_add,exp_le_one_iff]
      nlinarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) m)]

theorem E_Z (hm : 0 < m) (hr : 0 < r) (hc : 3*geomCost r + 1 ≤ b*k)
    (h : RowBound k D b r) (d n : ℕ) (v : Widths m) :
    (law n v).E (Z k D b r d n v) ≤ 2 := by
  induction d generalizing n v with
  | zero => simp [Z]
  | succ d ih =>
    simp only [Z,Law.E_add,Law.E_const,Law.E_sum]
    rw [show (2:ℝ) = 1+1 by norm_num]
    apply add_le_add_right
    refine le_trans ?_ (total_fee hm hr hc n v)
    exact sum_le_sum fun i hi ↦ sum_le_sum fun a ha ↦ sum_le_sum fun u hu ↦
      E_term hr h (mem_starts.mp hi) (mem_options.mp ha) (mem_options.mp hu) (ih ..)

end Waterman.Grid
