module

public import Formalization.Segments
public import Formalization.Concentration

/-!
# Independence of fixed rectangles

The test locations in these identities are deterministic. The bounds for
locations chosen using the data will be derived by taking a sum over locations.
-/

@[expose] public section
noncomputable section
open Filter Real Finset
namespace Waterman

variable {m n i j b v k l : ℕ}

theorem E_win_drop (hi : i+b ≤ n) (f : Word → Word → ℝ) :
    (U n).E (fun x ↦ f (win x i b) (x.drop (i+b))) =
      (U b).E (fun u ↦ (U (n-(i+b))).E fun w ↦ f u w) := by
  rw [E_split_three hi]
  conv_rhs => rw [← (U i).E_const ((U b).E _)]
  apply Law.E_congr
  intro a ha
  apply Law.E_congr
  intro u hu
  apply Law.E_congr
  intro w _
  have e : i+b = (a ++ u).length := by simp [mem_U.mp ha, mem_U.mp hu]
  rw [win_eq _ _ _ (mem_U.mp ha) (mem_U.mp hu), e, List.drop_left]

def rect (p : Input) (i j b v : ℕ) := (win p.1 i b, win p.2 j v)
def after (p : Input) (i j : ℕ) := (p.1.drop i,p.2.drop j)

theorem rect_after (p : Input) (hi : i ≤ k) (hj : j ≤ l) (b v : ℕ) :
    rect (after p i j) (k-i) (l-j) b v = rect p k l b v := by
  simp [rect,after,win,List.drop_drop,Nat.add_sub_of_le hi,Nat.add_sub_of_le hj]

theorem E_rect_after (hi : i+b ≤ m) (hj : j+v ≤ n) (f : Input → Input → ℝ) :
    (pair m n).E (fun p ↦ f (rect p i j b v) (after p (i+b) (j+v))) =
      (pair b v).E (fun u ↦ (pair (m-(i+b)) (n-(j+v))).E fun z ↦ f u z) := by
  simp only [E_pair, rect, after]
  simp_rw [show ∀ x, (U n).E (fun y ↦ f (win x i b,win y j v)
      (List.drop (i+b) x,List.drop (j+v) y)) =
      (U v).E (fun a ↦ (U (n-(j+v))).E fun c ↦ f (win x i b,a) (List.drop (i+b) x,c))
    from fun x ↦ E_win_drop hj (fun a c ↦ f (win x i b,a) (List.drop (i+b) x,c))]
  rw [E_win_drop hi (fun x z ↦ (U v).E fun y ↦
    (U (n-(j+v))).E fun w ↦ f (x,y) (z,w))]
  exact Law.E_congr _ fun x _ ↦ Law.comm _ _ _

theorem E_rect_mul (hi : i+b ≤ m) (hj : j+v ≤ n) (f g : Input → ℝ) :
    (pair m n).E (fun p ↦ f (rect p i j b v) * g (after p (i+b) (j+v))) =
      (pair b v).E f * (pair (m-(i+b)) (n-(j+v))).E g := by
  rw [E_rect_after hi hj (fun u z ↦ f u * g z)]
  simp only [Law.mul_E, Law.E_mul]

theorem E_rect (hi : i+b ≤ m) (hj : j+v ≤ n) (f : Input → ℝ) :
    (pair m n).E (fun p ↦ f (rect p i j b v)) = (pair b v).E f := by
  simpa only [Law.E_const, mul_one] using E_rect_mul hi hj f (fun _ ↦ 1)

theorem geom_exp (r : ℝ) (n : ℕ) :
    (∑ i ∈ range n, exp (-(r*i))) * (1-exp (-r)) = 1-exp (-(r*n)) := by
  simpa only [← exp_natCast_mul, mul_neg, mul_comm r] using geom_sum_mul_neg (exp (-r)) n

theorem geom_exp_le {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (∑ i ∈ range n, exp (-(r*i))) ≤ (1-exp (-r))⁻¹ := by
  rw [← one_div, le_div_iff₀ (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))),
    geom_exp]
  exact sub_le_self _ (exp_pos _).le

end Waterman
