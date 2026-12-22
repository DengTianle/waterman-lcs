module

public import Formalization.OldScore

/-!
# The combined slab test

Original scores are checked one lane at a time. Fresh coverage is
checked across all lanes jointly. Both tests quantify over every
monotone choice of the endpoints within the observed windows.
-/

@[expose] public section
noncomputable section
open Real Filter Finset
namespace Waterman.Slab
open Grid

variable {k m n s : ℕ} {g : ℝ} {pr : Prices}

def lone (p : Data m) (a : Fin m) : Data 1 := (p.1,fun _ ↦ p.2 a)

theorem P_lone (a : Fin m) (s : ℕ) (D : Data 1 → Prop) :
    (sample s m).P (fun p ↦ D (lone p a)) = (sample s 1).P D := by
  rw [Law.P,Law.P,sample,sample,Law.E_prod,Law.E_prod]
  apply Law.E_congr
  intro x _
  let f := fun y ↦ ind (D (x,fun _ ↦ y))
  rw [show (draw (fun _ : Fin m ↦ 8*s)).E (fun y ↦ ind (D (lone (x,y) a))) =
    (U (8*s)).E f from E_lane _ a f,← E_lane (fun _ : Fin 1 ↦ 8*s) 0 f]
  apply Law.E_congr
  intro y _
  have he : (fun _ : Fin 1 ↦ y 0) = y := funext fun i ↦ congrArg y (Subsingleton.elim ..)
  unfold f
  rw [he]

def Fails (pr : Prices) (k m : ℕ) (g : ℝ) (s : ℕ) (p : Data m) :=
  Flood s k (Grid.new k pr.ρ g m) p ∨
    ∃ a, Flood s k (old pr k g) (lone p a)

theorem fail_prob (T : Supply k m pr.ρ g) (hm : 0 < m) (hg : 0 < g) (hk : 0 < k)
    (hc : 3*geomCost (exponent g/32768)+1 ≤ exponent g*k)
    (s : ℕ) :
    (sample s m).P (Fails pr k m g s) ≤
      (2+2*m)*exp (-(exponent g/1024*s)) := by
  have hb := exponent_pos hg
  have h₀ := geomCost_nonneg (by positivity : 0 < exponent g/32768)
  have h₁ := flood_prob hb hm hk hc (new_bound (pr := pr) T hm hg) s
  have h₂ := flood_prob hb (by decide : 0 < 1) hk hc (old_bound pr hg (by linarith)) s
  have he (a : Fin m) : (sample s m).P (fun p ↦ Flood s k (old pr k g) (lone p a)) ≤
      2*exp (-(exponent g/1024*s)) := (P_lone a s _).trans_le h₂
  unfold Fails
  refine (Law.P_or ..).trans ((add_le_add h₁
    (((sample s m).union_bound univ (fun a p ↦ Flood s k (old pr k g) (lone p a))
      (fun _ _ h ↦ by simpa using h)).trans (sum_le_sum fun a _ ↦ he a))).trans ?_)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith

theorem test_ready (pr : Prices) (hg : 0 < g) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 0 < k → 3*geomCost (exponent g/32768)+1 ≤ exponent g*k →
      ∀ _ : Supply k m pr.ρ g, ∀ n s, m^4 ≤ s →
        TestBound n s (Fails pr k m g s) (exponent g/2048) := by
  have hb := exponent_pos hg
  filter_upwards [eventually_ge_atTop 1,
    eventually_scale (eventually_mul_le_exp 4 (by positivity : 0 < exponent g/2048))]
    with m hm he k hk hc T n s hs
  apply testBound
  refine (fail_prob (pr := pr) T hm hg hk hc s).trans ?_
  have hms : (m:ℝ) ≤ s := by exact_mod_cast (Nat.le_self_pow (by decide : 4 ≠ 0) m).trans hs
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have ht : 2+2*(m:ℝ) ≤ exp (exponent g/2048*s) := le_trans (by linarith) (he s hs)
  refine (mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

end Waterman.Slab
