module

public import Formalization.Discard
public import Formalization.Along

/-!
# Counting the next description

After a gap of g+1 each coordinate has at most m(130s+16g+17) choices.
We spend half the exponential weight of the gap on this polynomial, and
sum the other half geometrically. The estimates are uniform in the gap.
-/

@[expose] public section
noncomputable section
open Finset Real Filter
namespace Waterman.Slab

variable {m s i j g n : ℕ} {p : Input} {u c : ℝ} {z w : Tag m}

def near (z : Tag m) (s g : ℕ) : Finset (Tag m) :=
  let S := univ.biUnion (fun a ↦ ballN (z.2 a) (65*s+8*(g+1)))
  let T := Fintype.piFinset (fun _ : Fin m ↦ S)
  T ×ˢ T

theorem mem_near (z w : Tag m) (s g : ℕ) :
    w ∈ near z s g ↔
      (∀ b, ∃ a, gapN (z.2 a) (w.1 b) ≤ 65*s+8*(g+1)) ∧
      (∀ b, ∃ a, gapN (z.2 a) (w.2 b) ≤ 65*s+8*(g+1)) := by
  simp [near,Fintype.mem_piFinset]

theorem next_near (hz : Describes p u s i z) (hw : Describes p u s j w)
    (hi : Inside p i u) (hj : Inside p j u) (hx : Ordinary p.1 j s)
    (hy : ∀ a ∈ cuts p j u, Ordinary p.2 a s) (hg : gapN j i ≤ g+1) :
    w ∈ near z s g := by
  have h (b : ℕ) (hb : b ∈ cuts p j u) : ∃ a, gapN (z.2 a) b ≤ 65*s+8*(g+1) := by
    obtain ⟨d,hd,ht,_⟩ := travel_bounds hj.lt.le hb hi hx (hy b hb)
    obtain ⟨a,ha⟩ := hz.cover d hd
    rw [gapN_comm] at ht
    exact ⟨a,(gapN_triangle _ d _).trans (by omega)⟩
  exact (mem_near ..).mpr ⟨fun b ↦ h _ (hw.lane b),fun b ↦ h _ (hw.center b)⟩

def initial (m : ℕ) : Tag m := (fun _ ↦ 0,fun _ ↦ 0)

theorem first_near (hm : 0 < m) (hw : Describes p u s j w)
    (hg : p.2.length ≤ g+1) : w ∈ near (initial m) s g := by
  have h (b : ℕ) (hb : b ∈ cuts p j u) : ∃ a, gapN ((initial m).2 a) b ≤ 65*s+8*(g+1) := by
    refine ⟨⟨0,hm⟩,?_⟩
    have := (mem_cuts.mp hb).1
    simp only [initial,gapN]
    omega
  exact (mem_near ..).mpr ⟨fun b ↦ h _ (hw.lane b),fun b ↦ h _ (hw.center b)⟩

theorem near_card (z : Tag m) (s g : ℕ) :
    (near z s g).card ≤ (m*(130*s+16*g+17))^(2*m) := by
  let S := univ.biUnion (fun a ↦ ballN (z.2 a) (65*s+8*(g+1)))
  have h : S.card ≤ m*(130*s+16*g+17) := by
    refine card_biUnion_le.trans ((sum_le_sum fun a _ ↦ ballN_card (z.2 a) _).trans ?_)
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    apply Nat.mul_le_mul_left
    omega
  simp only [near,card_product,Fintype.card_piFinset_const,← pow_add,← two_mul]
  exact Nat.pow_le_pow_left h _

private theorem choice_cost (hm : 0 < m) (hs : m ≤ s) (g : ℕ)
    (hpoly : 200*(s:ℝ)^2 ≤ exp (√s/2)) :
    (m:ℝ)*(130*s+16*g+17) ≤ exp (2*√s + rate s*g/(4*m)) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hs' : (m:ℝ) ≤ s := by exact_mod_cast hs
  have hr := rate_pos s
  have h₀ : (m:ℝ)*(130*s+17) ≤ 200*(s:ℝ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg (α := ℝ) s)]
  have h₁ : 16*(m:ℝ)*g*rate s ≤ 200*(s:ℝ)^2*(rate s*g/(4*m)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    have ht : 64*(m:ℝ)^2 ≤ 200*(s:ℝ)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ rate s*g by positivity)]
  apply le_of_mul_le_mul_right _ hr
  calc
    _ ≤ 200*(s:ℝ)^2 * (rate s*g/(4*m)+1) := by
      linarith only [h₁,(mul_le_of_le_one_right
        (by positivity : 0 ≤ (m:ℝ)*(130*s+17)) (rate_le s)).trans h₀]
    _ ≤ exp (√s/2) * exp (rate s*g/(4*m)) :=
      mul_le_mul hpoly (add_one_le_exp _) (by positivity) (exp_pos _).le
    _ ≤ _ := by
      rw [rate,← exp_add,← exp_add,exp_le_exp]
      linarith [sqrt_nonneg (s:ℝ)]

theorem near_cost (hm : 0 < m) (hs : m ≤ s)
    (hp : 200*(s:ℝ)^2 ≤ exp (√s/2)) (z : Tag m) (g : ℕ) :
    ((near z s g).card:ℝ) ≤ exp (4*m*√s + rate s/2*g) := by
  refine (Nat.cast_le.mpr (near_card z s g)).trans ?_
  push_cast
  refine (pow_le_pow_left₀ (by positivity) (choice_cost hm hs g hp) (2*m)).trans_eq ?_
  rw [← exp_natCast_mul,Nat.cast_mul,Nat.cast_ofNat]
  congr 1
  field_simp
  ring

def Affordable (m s : ℕ) (c : ℝ) : Prop :=
  ∀ (z : Tag m) (g : ℕ), (near z s g).card * exp (-(rate s*(↑(g+1):ℝ)) + 1 - c*s) ≤
    exp (-(rate s/2*g)) * (1-exp (-(rate s/2)))

theorem affordable (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, ∀ s ≥ m^4, Affordable m s c := by
  filter_upwards [eventually_ge_atTop 1,eventually_scale (eventually_poly_sqrt 200 2),
    eventually_root_budget (show 0 < c/10 by positivity)] with m hm hp hb s hs z g
  have hms := (Nat.le_self_pow (by decide : 4 ≠ 0) m).trans hs
  have hr := rate_pos s
  have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₂ : (1:ℝ) ≤ √s := by nlinarith [sqrt_power hs]
  have h₃ : 4*m*√s + 1 - c*s ≤ -√s - 4 := by nlinarith [hb s hs]
  refine (mul_le_mul_of_nonneg_right (near_cost hm hms (hp s hs) z g) (exp_pos _).le).trans ?_
  rw [← exp_add]
  calc
    _ ≤ exp (-(rate s/2*g) + (-√s - 4)) := by
      rw [exp_le_exp,Nat.cast_succ]
      linarith
    _ ≤ _ := by
      rw [exp_add,exp_sub]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      refine le_trans ?_ (half_le_exp_gap (by positivity : 0 ≤ rate s/2)
        (by linarith [rate_le s]))
      change rate s / exp 4 ≤ _
      rw [div_le_iff₀ (exp_pos _)]
      nlinarith [add_one_le_exp 4]

end Waterman.Slab
