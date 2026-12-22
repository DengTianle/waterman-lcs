module

public import Formalization.GridChain

/-!
# A uniform estimate for monotone assignments

If more than s/512 starts fail on any one monotone assignment, its
greedily selected chain outweighs the cost of all letters used. The same
bound applies to a single lane and to the joint coverage test.
-/

@[expose] public section
noncomputable section
open Real Finset Filter Classical
namespace Waterman.Grid
open Slab

variable {s k m : ℕ} {b : ℝ} {D : Event m} {p : Data m}
  {f : ℕ → Widths m}

def lengths (f : ℕ → Widths m) (i k : ℕ) := f (i+k)-f i

def row (p : Data m) (f : ℕ → Widths m) (i k : ℕ) :=
  piece p i k (f i) (lengths f i k)

def hit (k : ℕ) (D : Event m) (p : Data m) (f : ℕ → Widths m) (i : ℕ) :=
  D (lengths f i k) (row p f i k)

def laneSize (m s : ℕ) : Widths m := fun _ ↦ 8*s

structure Admissible (s : ℕ) (f : ℕ → Widths m) : Prop where
  mono : Monotone f
  fit : f s ≤ laneSize m s

def Flood (s k : ℕ) (D : Event m) (p : Data m) :=
  ∃ f, Admissible s f ∧ (s:ℝ)/512 < ∑ i ∈ starts s k, ind (hit k D p f i)

theorem no_flood (h : ¬Flood s k D p) (ha : Admissible s f) :
    ∑ i ∈ starts s k, ind (hit k D p f i) ≤ (s:ℝ)/512 :=
  le_of_not_gt fun e ↦ h ⟨f,ha,e⟩

theorem spend (hb : 0 < b) (hm : 0 < m) {x : ℕ} (hx : (s:ℝ)/512 < x) :
    b/1024*s ≤ b*m*x - 2*(b/32768)*(s+size (laneSize m s)) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  unfold laneSize
  rw [size_const]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hx.le (by positivity : 0 ≤ b*m),
    mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ b*s),
    show 0 ≤ b*s by positivity]

theorem flood_weight (hb : 0 < b) (hm : 0 < m) (hk : 0 < k) (h : Flood s k D p) :
    exp (b/1024*s) ≤ Z k D b (b/32768) (s+1) s (laneSize m s) p := by
  obtain ⟨f,ha,h⟩ := h
  rw [← card_ind] at h
  let S := (starts s k).filter (hit k D p f)
  have hh : S.card ≤ s+1 := by
    refine (card_filter_le ..).trans ?_
    rw [starts,card_range]
    omega
  have he := chain_le (p := p) hb (show 0 < b/32768 by positivity) hk ha.mono
    (t := 0) (z := 0) (n := s) (v := laneSize m s) (D := D) (by
      intro i hi
      obtain ⟨hi,hg⟩ := mem_filter.mp hi
      have ht := mem_starts.mp hi
      exact ⟨Nat.zero_le _,ht,fun _ ↦ Nat.zero_le _,(ha.mono ht).trans ha.fit,hg⟩) hh
  have heq : rest p 0 0 = p := by exact Prod.ext (by simp [rest]) (funext fun i ↦ by simp [rest,back])
  rw [heq,Nat.sub_zero,show laneSize m s - 0 = laneSize m s by funext; simp] at he
  exact (exp_le_exp.mpr (spend hb hm h)).trans he

theorem flood_prob (hb : 0 < b) (hm : 0 < m) (hk : 0 < k)
    (hc : 3*geomCost (b/32768)+1 ≤ b*k) (hd : RowBound k D b (b/32768)) (s : ℕ) :
    (sample s m).P (Flood s k D) ≤ 2*exp (-(b/1024*s)) := by
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
  refine le_trans ((sample s m).markov
    (f := Z k D b (b/32768) (s+1) s (laneSize m s)) (fun _ _ ↦ Z_nonneg ..)
    (fun _ _ ↦ flood_weight hb hm hk)) ?_
  exact E_Z hm (by positivity) hc hd .. 

theorem eventually_fees (hb : 0 < b) :
    ∀ᶠ k : ℕ in atTop, 3*geomCost (b/32768)+1 ≤ b*k := by
  have ht : Tendsto (fun k : ℕ ↦ b*(k:ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hb tendsto_natCast_atTop_atTop
  exact ht.eventually (eventually_ge_atTop _)

end Waterman.Grid
