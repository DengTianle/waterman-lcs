module

public import Formalization.Words
public import Mathlib.Analysis.Subadditive
public import Mathlib.Tactic.FieldSimp

/-!
# The mean and the asymptotic shape on integer rays (Section 2)

It suffices to use the restriction of the homogeneous shape to pairs of natural
numbers. All interpolation inequalities can then be proved by clearing the
denominators and concatenating rectangles. The finite net argument gives an
error uniform even at the two axes.
-/

@[expose] public section
noncomputable section
open Filter Finset
namespace Waterman

variable {m n k l : ℕ} {ε : ℝ}

@[simp] theorem M_zero_left (n : ℕ) : M 0 n = 0 := by simp [M, E_pair]
@[simp] theorem M_zero_right (m : ℕ) : M m 0 = 0 := by rw [M_comm]; simp

theorem M_mono (hm : m ≤ k) (hn : n ≤ l) : M m n ≤ M k l := by
  have h := M_super m n (k-m) (l-n)
  rw [Nat.add_sub_of_le hm, Nat.add_sub_of_le hn] at h
  exact (le_add_of_nonneg_right (M_nonneg ..)).trans h

theorem M_add_left (m n k : ℕ) : M (m+k) n ≤ M m n + k := by
  rw [M, M, E_pair, E_pair, E_append]
  refine le_trans ((U m).E_le fun x _ ↦ (U k).E_le fun z hz ↦
    (U n).E_mono fun y ↦ show L (x ++ z) y ≤ L x y + k by
      simpa [mem_U.mp hz] using L_replace x z [] [] y) ?_
  rw [show (fun x ↦ (U k).E (fun _ ↦ (U n).E (fun y ↦ L x y + k))) =
      (fun x ↦ (U n).E (fun y ↦ L x y) + k) by simp [Law.E_add]]
  simp [Law.E_add]

theorem M_add_right (m n l : ℕ) : M m (n+l) ≤ M m n + l := by
  rw [M_comm, M_comm m n]
  exact M_add_left ..

theorem M_add_le (m n k l : ℕ) : M (m+k) (n+l) ≤ M m n + k + l :=
  (M_add_right ..).trans (add_le_add_left (M_add_left ..) _)

theorem M_lip_left (hm : m ≤ k) (n : ℕ) : M k n + m ≤ M m n + k := by
  have h := M_add_left m n (k-m)
  rw [Nat.add_sub_of_le hm, Nat.cast_sub hm] at h
  linarith

theorem M_lip_right (hn : n ≤ l) (m : ℕ) : M m l + n ≤ M m n + l := by
  rw [M_comm, M_comm m n]
  exact M_lip_left hn m

theorem M_mul (r m n : ℕ) : r * M m n ≤ M (r*m) (r*n) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul, Nat.succ_mul, Nat.cast_succ, add_mul, one_mul]
    exact (add_le_add_left ih _).trans (M_super ..)

theorem negM_subadd (m n : ℕ) : Subadditive (fun r : ℕ ↦ -M (r*m) (r*n)) := by
  intro r s
  simp only [add_mul, ← neg_add, neg_le_neg_iff]
  exact M_super ..

theorem negM_bdd (m n : ℕ) : BddBelow (Set.range fun r : ℕ ↦ -M (r*m) (r*n) / r) := by
  refine ⟨-(m:ℝ), ?_⟩
  rintro _ ⟨r,rfl⟩
  rcases r.eq_zero_or_pos with rfl|hr
  · simp
  rw [le_div_iff₀ (by positivity : (0:ℝ) < r)]
  have h := M_le_left (r*m) (r*n)
  push_cast at h
  linarith

/-- The shape function on rectangles with integral side lengths. -/
def G (m n : ℕ) : ℝ := -(negM_subadd m n).lim

def gamma := G 1 1

theorem tendsto_shape (m n : ℕ) :
    Tendsto (fun r : ℕ ↦ M (r*m) (r*n) / r) atTop (nhds (G m n)) := by
  simpa only [G, neg_div, neg_neg] using ((negM_subadd m n).tendsto_lim (negM_bdd m n)).neg

theorem M_le_G (m n : ℕ) : M m n ≤ G m n := by
  have h := (negM_subadd m n).lim_le_div (negM_bdd m n) (n := 1) one_ne_zero
  simpa [G] using neg_le_neg h

theorem G_nonneg (m n : ℕ) : 0 ≤ G m n := (M_nonneg ..).trans (M_le_G ..)

theorem G_comm (m n : ℕ) : G m n = G n m := by
  apply tendsto_nhds_unique (tendsto_shape m n)
  simpa only [M_comm] using tendsto_shape n m

theorem G_le_left (m n : ℕ) : G m n ≤ m := by
  apply le_of_tendsto (tendsto_shape m n)
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [div_le_iff₀ (by positivity : (0:ℝ) < r)]
  simpa [mul_comm] using M_le_left (r*m) (r*n)

theorem G_le_right (m n : ℕ) : G m n ≤ n := by rw [G_comm]; exact G_le_left ..

@[simp] theorem G_zero_left (n : ℕ) : G 0 n = 0 :=
  le_antisymm (by simpa using G_le_left 0 n) (G_nonneg ..)
@[simp] theorem G_zero_right (m : ℕ) : G m 0 = 0 := by rw [G_comm]; simp

theorem G_mul (r m n : ℕ) : G (r*m) (r*n) = r * G m n := by
  rcases r.eq_zero_or_pos with rfl|hr
  · simp
  have ht : Tendsto (fun j : ℕ ↦ j*r) atTop atTop :=
    tendsto_atTop_mono (fun j ↦ Nat.le_mul_of_pos_right j hr) tendsto_id
  apply tendsto_nhds_unique (tendsto_shape _ _)
  apply (((tendsto_shape m n).comp ht).const_mul (r:ℝ)).congr'
  filter_upwards [eventually_gt_atTop 0] with j hj
  simp only [Function.comp_apply, Nat.cast_mul, Nat.mul_assoc]
  field_simp

theorem G_super (m n k l : ℕ) : G m n + G k l ≤ G (m+k) (n+l) := by
  refine le_of_tendsto_of_tendsto ((tendsto_shape m n).add (tendsto_shape k l))
    (tendsto_shape _ _) ?_
  filter_upwards with r
  simp only [Nat.mul_add, ← add_div]
  exact div_le_div_of_nonneg_right (M_super ..) (by positivity)

theorem G_mono (hm : m ≤ k) (hn : n ≤ l) : G m n ≤ G k l := by
  have h := G_super m n (k-m) (l-n)
  rw [Nat.add_sub_of_le hm, Nat.add_sub_of_le hn] at h
  exact (le_add_of_nonneg_right (G_nonneg ..)).trans h

theorem G_add_le (m n k l : ℕ) : G (m+k) (n+l) ≤ G m n + k + l := by
  refine le_of_tendsto_of_tendsto (tendsto_shape _ _)
    (((tendsto_shape m n).add_const (k:ℝ)).add_const (l:ℝ)) ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  simp only [Nat.mul_add]
  have h := M_add_le (r*m) (r*n) (r*k) (r*l)
  push_cast at h
  field_simp
  linarith

theorem G_lip (hm : m ≤ k) (hn : n ≤ l) : G k l ≤ G m n + (k-m:ℝ) + (l-n:ℝ) := by
  have h := G_add_le m n (k-m) (l-n)
  rwa [Nat.add_sub_of_le hm, Nat.add_sub_of_le hn, Nat.cast_sub hm, Nat.cast_sub hn] at h

theorem G_diag (n : ℕ) : G n n = n * gamma := by simpa [gamma] using G_mul n 1 1

theorem G_plane (m n : ℕ) : G m n ≤ gamma / 2 * (m+n) := by
  have h := G_super m n n m
  rw [G_comm n m, Nat.add_comm n m, G_diag, Nat.cast_add] at h
  linarith

theorem M_plane (m n : ℕ) : M m n ≤ gamma / 2 * (m+n) :=
  (M_le_G ..).trans (G_plane ..)

theorem eventually_ray (m n : ℕ) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, G (r*m) (r*n) ≤ M (r*m) (r*n) + ε*r := by
  have h := (tendsto_shape m n).eventually (lt_mem_nhds (sub_lt_self _ hε))
  filter_upwards [h, eventually_gt_atTop 0] with r hr hr'
  change G m n - ε < M (r*m) (r*n) / r at hr
  rw [lt_div_iff₀ (by positivity : (0:ℝ) < r)] at hr
  rw [G_mul]
  linarith

/-- Compact-uniform estimate (2), in a form that avoids floor functions. -/
theorem shape_approx (D : ℕ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m ≤ D*n, ∀ l ≤ D*n, G m l ≤ M m l + ε*n := by
  obtain ⟨K,hK⟩ := exists_nat_gt (3/ε)
  have hk : 0 < K := Nat.cast_pos.mp (lt_trans (by positivity) hK)
  have hke : 3 ≤ ε*K := by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hK |>.le
  let I := range (2*D*K+1)
  have hgrid : ∀ᶠ r : ℕ in atTop, ∀ i ∈ I, ∀ j ∈ I,
      G (r*i) (r*j) ≤ M (r*i) (r*j) + 1*r := by
    rw [I.eventually_all]
    intro i _
    rw [I.eventually_all]
    exact fun j _ ↦ eventually_ray i j one_pos
  have hdiv : Tendsto (fun n : ℕ ↦ n / K) atTop atTop := by
    refine tendsto_atTop.2 fun a ↦ ?_
    filter_upwards [eventually_ge_atTop (a*K)] with n hn
    exact (Nat.le_div_iff_mul_le hk).mpr hn
  filter_upwards [hdiv.eventually hgrid, eventually_ge_atTop K] with n hr hn
  intro m hm l hl
  let r := n / K
  have hr' : 0 < r := Nat.div_pos hn hk
  have hs (u : ℕ) (hu : u ≤ D*n) : u / r ∈ I := by
    rw [mem_range, Nat.div_lt_iff_lt_mul hr']
    have hnr : n ≤ 2*K*r := by
      have e := Nat.lt_mul_div_succ n hk
      change n < K*(r+1) at e
      nlinarith
    nlinarith
  have h₁ := hr _ (hs m hm) _ (hs l hl)
  have h₂ := G_lip (Nat.mul_div_le m r) (Nat.mul_div_le l r)
  have h₃ := M_mono (Nat.mul_div_le m r) (Nat.mul_div_le l r)
  have h₄ (u : ℕ) : (u:ℝ) - (↑(r * (u/r)) : ℝ) ≤ r := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show u ≤ r + r * (u/r) by
      have h := Nat.lt_mul_div_succ u hr'
      nlinarith)
  have h₅ : 3 * (r:ℝ) ≤ ε*n := by
    have e : (K:ℝ) * r ≤ n := by exact_mod_cast Nat.mul_div_le n K
    calc
      _ ≤ (ε*K)*r := mul_le_mul_of_nonneg_right hke (by positivity)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left e hε.le
  change G (r*(m/r)) (r*(l/r)) ≤ M (r*(m/r)) (r*(l/r)) + 1*r at h₁
  linarith only [h₁,h₂,h₃,h₄ m,h₄ l,h₅]

end Waterman
