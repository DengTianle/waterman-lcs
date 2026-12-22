module

public import Formalization.SlabLaw
public import Formalization.Information

/-!
# Independent pieces in several lanes

One step skips i letters of X, then uses a block of length k. In each
Y lane the skip and the piece length can be chosen separately. Fixed
choices leave an independent tuple of suffixes.
-/

@[expose] public section
noncomputable section
open Real Finset
namespace Waterman.Grid
open Slab

variable {m n i k : ℕ} {u v a : Widths m} {p : Data m}

def law (n : ℕ) (v : Widths m) := (U n).prod (draw v)

def piece (p : Data m) (i k : ℕ) (a u : Widths m) : Data m :=
  (win p.1 i k,front u (back a p.2))

def rest (p : Data m) (i : ℕ) (a : Widths m) : Data m :=
  (p.1.drop i,back a p.2)

theorem back_back (a u : Widths m) (y : Bundle m) :
    back u (back a y) = back (a+u) y := by
  funext i
  simp [back]

theorem E_draw_piece (ha : a ≤ v) (hu : u ≤ v-a) (f : Bundle m → Bundle m → ℝ) :
    (draw v).E (fun y ↦ f (front u (back a y)) (back (a+u) y)) =
      (draw u).E fun x ↦ (draw (v-a-u)).E fun y ↦ f x y := by
  simp only [← back_back]
  rw [E_draw_split (u := a) ha (fun _ z ↦ f (front u z) (back u z)),Law.E_const]
  exact E_draw_split (u := u) hu f

theorem E_piece (hi : i+k ≤ n) (ha : a ≤ v) (hu : u ≤ v-a)
    (f g : Data m → ℝ) :
    (law n v).E (fun p ↦ f (piece p i k a u) * g (rest p (i+k) (a+u))) =
      (law k u).E f * (law (n-(i+k)) (v-a-u)).E g := by
  unfold law piece rest
  rw [Law.E_prod,E_win_drop hi (fun x z ↦ (draw v).E fun y ↦
    f (x,front u (back a y))*g (z,back (a+u) y)),Law.E_prod,Law.E_prod,← Law.E_mul]
  apply Law.E_congr
  intro x _
  rw [← Law.mul_E]
  apply Law.E_congr
  intro z _
  rw [E_draw_piece ha hu (fun b d ↦ f (x,b)*g (z,d)),← Law.E_mul]
  exact Law.E_congr _ (fun _ _ ↦ Law.mul_E ..)

def options (v : Widths m) := Fintype.piFinset (fun i ↦ range (v i+1))

@[simp] theorem mem_options : u ∈ options v ↔ u ≤ v := by
  simp only [options,Fintype.mem_piFinset,mem_range,Nat.lt_succ_iff]
  rfl

def size (v : Widths m) : ℝ := ∑ i, (v i:ℝ)

theorem size_nonneg (v : Widths m) : 0 ≤ size v := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

theorem size_const (l : ℕ) : size (fun _ : Fin m ↦ l) = (m:ℝ)*l := by simp [size]

theorem size_add (v a : Widths m) : size (v+a) = size v + size a := by
  simp [size,sum_add_distrib]

theorem size_sub (ha : a ≤ v) : size (v-a) = size v - size a := by
  simp only [size,Pi.sub_apply,Nat.cast_sub (ha _),sum_sub_distrib]

theorem exp_geomCost {r : ℝ} (hr : 0 < r) :
    exp (geomCost r) = (1-exp (-r))⁻¹ := by
  have he := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
  exact exp_log (inv_pos.mpr he)

theorem sum_options {r : ℝ} (hr : 0 < r) (v : Widths m) :
    ∑ u ∈ options v, exp (-(r*size u)) ≤ exp (m*geomCost r) := by
  simp only [options,size,mul_sum,← sum_neg_distrib,exp_sum]
  rw [← prod_univ_sum (fun i ↦ range (v i+1)) (fun _ j ↦ exp (-(r*j)))]
  refine le_trans (prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦ (exp_pos _).le)
    (fun i _ ↦ geom_exp_le hr (v i+1))) ?_
  rw [prod_const,card_univ,Fintype.card_fin,exp_natCast_mul,exp_geomCost hr]

end Waterman.Grid
