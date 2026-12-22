module

public import Formalization.Embedding

/-!
# Concatenating finite renewal experiments

`Reads μ` means that adding enough fresh letters to the stopped word gives
a fair word. `Cycle K μ` is the two-word analogue with exactly `K` letters
of the first input consumed. We concatenate independent cycles, then charge
the expected overshoot in the second word by its standard deviation.
-/

@[expose] public section
noncomputable section
open Filter Real
namespace Waterman

def concat (p q : Input) : Input := (p.1 ++ q.1, p.2 ++ q.2)

def catLaw (μ ν : Law Input) := (μ.prod ν).map (fun p ↦ concat p.1 p.2)

def copies (μ : Law Input) : ℕ → Law Input
  | 0 => Law.point ([], [])
  | r+1 => catLaw (copies μ r) μ

@[simp] theorem E_catLaw (μ ν : Law Input) (f : Input → ℝ) :
    (catLaw μ ν).E f = μ.E (fun p ↦ ν.E (fun q ↦ f (concat p q))) := rfl

def score (p : Input) := L p.1 p.2
def cost (p : Input) := (p.2.length:ℝ)

theorem copies_score (μ : Law Input) (r : ℕ) :
    r * μ.E score ≤ (copies μ r).E score := by
  induction r with
  | zero => simp [copies, score]
  | succ r ih =>
    rw [copies, E_catLaw, Nat.cast_succ, add_mul, one_mul]
    refine le_trans ?_ ((copies μ r).E_mono (fun p ↦ μ.E_mono fun q ↦
      show score p + score q ≤ score (concat p q) from L_append ..))
    simp only [Law.E_add, Law.E_const]
    exact add_le_add_left ih _

@[simp] theorem cost_concat (p q : Input) : cost (concat p q) = cost p + cost q := by
  simp [cost, concat]

theorem copies_cost (μ : Law Input) (r : ℕ) :
    (copies μ r).E cost = r * μ.E cost := by
  induction r with
  | zero => simp [copies, cost]
  | succ r ih => simp only [copies, E_catLaw, cost_concat, Law.E_add, Law.E_const, ih]; push_cast; ring

theorem var_catLaw (μ ν : Law Input) :
    (catLaw μ ν).var cost = μ.var cost + ν.var cost := by
  simp only [Law.var_eq, E_catLaw, cost_concat, add_sq, Law.E_add, Law.E_const, Law.mul_E, Law.E_mul]
  ring

theorem copies_var (μ : Law Input) (r : ℕ) :
    (copies μ r).var cost = r * μ.var cost := by
  induction r with
  | zero => simp [copies, Law.var]
  | succ r ih => rw [copies, var_catLaw, ih, Nat.cast_succ]; ring

/-- A law of stopped prefixes of an independent fair bit stream. -/
def Reads (μ : Law Word) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ f : Word → ℝ,
    (U n).E f = μ.E (fun y ↦ (U (n-y.length)).E (fun b ↦ f (y ++ b)))

/-- The input pair consumed by a bounded cycle. -/
structure Cycle (K : ℕ) (μ : Law Input) : Prop where
  len : ∀ p ∈ μ.supp, p.1.length = K
  reads : ∀ᶠ n : ℕ in atTop, ∀ f : Input → ℝ,
    (pair K n).E f = μ.E (fun p ↦ (U (n-p.2.length)).E (fun b ↦ f (p.1, p.2 ++ b)))

theorem reads_nil : Reads (Law.point []) :=
  Eventually.of_forall fun _ _ ↦ by simp

theorem Cycle.of_reads {K : ℕ} {f : Word → Law Word} (h : ∀ x ∈ (U K).supp, Reads (f x)) :
    Cycle K ((U K).bind (fun x ↦ (f x).map fun y ↦ (x,y))) where
  len := by
    intro p hp
    obtain ⟨x,hx,hp⟩ := (Law.mem_bind _).mp hp
    obtain ⟨y,_,rfl⟩ := (Law.mem_map _).mp hp
    exact mem_U.mp hx
  reads := by
    have hr := ((U K).supp.eventually_all).mpr (show ∀ x ∈ (U K).supp, Reads (f x) from h)
    filter_upwards [hr] with n hn g
    rw [E_pair, Law.E_bind]
    exact Law.E_congr _ fun x hx ↦ hn x hx (fun y ↦ g (x,y))

variable {K D m n : ℕ} {μ ν : Law Input}

theorem Cycle.cat (hμ : Cycle K μ) (hν : Cycle D ν) : Cycle (K+D) (catLaw μ ν) where
  len := by
    intro p hp
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := (Law.mem_map _).mp hp
    obtain ⟨ha,hb⟩ := (Law.mem_prod _ _).mp hab
    simp only [concat, List.length_append, hμ.len _ ha, hν.len _ hb]
  reads := by
    have ht := (μ.supp.eventually_all (p := fun p (n : ℕ) ↦ ∀ f : Input → ℝ,
        (pair D (n-p.2.length)).E f = ν.E (fun q ↦
          (U (n-p.2.length-q.2.length)).E fun b ↦ f (q.1, q.2 ++ b)))).mpr
      (fun p _ ↦ (tendsto_sub_atTop_nat p.2.length).eventually hν.reads)
    filter_upwards [hμ.reads, ht] with n hn hn' f
    let g : Input → ℝ := fun p ↦ (U D).E fun x ↦ f (p.1 ++ x, p.2)
    have he : (pair (K+D) n).E f = (pair K n).E g := by
      simp only [E_pair, E_append, g]
      exact Law.E_congr _ fun x _ ↦ Law.comm _ _ _
    rw [he, hn, E_catLaw]
    apply Law.E_congr
    intro p hp
    simp only [g, concat, List.length_append, ← Nat.sub_sub, List.append_assoc]
    rw [Law.comm]
    exact hn' p hp (fun q ↦ f (p.1 ++ q.1, p.2 ++ q.2))

theorem Cycle.copies (h : Cycle K μ) (r : ℕ) : Cycle (r*K) (Waterman.copies μ r) := by
  induction r with
  | zero =>
    rw [zero_mul, Waterman.copies]
    exact ⟨by simp, Eventually.of_forall fun _ _ ↦ by simp [E_pair]⟩
  | succ r ih =>
    rw [Nat.succ_mul, Waterman.copies]
    exact ih.cat h

/-- Truncating the stopped word to a prescribed length loses at most the
positive part of the overshoot. -/
theorem Cycle.truncate (h : Cycle K μ) (n : ℕ) :
    μ.E score ≤ M K n + μ.E (fun p ↦ max (cost p - n) 0) := by
  obtain ⟨N,hN,hN'⟩ := (h.reads.and (eventually_ge_atTop n)).exists
  let f : Input → ℝ := fun p ↦ L p.1 (p.2.take n)
  have he : M K n = (pair K N).E f := by
    rw [E_pair, M, E_pair]
    exact Law.E_congr _ fun x _ ↦ (E_take hN' (L x)).symm
  rw [he, hN, ← Law.E_add]
  apply Law.E_mono
  intro p
  rw [← sub_le_iff_le_add]
  apply Law.const_le_E
  intro b _
  have h₁ : L (p.2.take n) p.1 ≤ L p.1 ((p.2 ++ b).take n) := by
    rw [L_comm, List.take_append]
    exact L_mono (.refl _) (List.sublist_append_left ..)
  have h₂ := L_replace (p.2.take n) (p.2.drop n) [] [] p.1
  simp only [List.append_nil, List.take_append_drop, List.length_drop] at h₂
  rw [L_comm p.2 p.1] at h₂
  change L p.1 p.2 - max ((p.2.length:ℝ)-n) 0 ≤ L p.1 ((p.2 ++ b).take n)
  have hr : (↑(p.2.length - n):ℝ) ≤ max ((p.2.length:ℝ)-n) 0 := by
    rcases le_total n p.2.length with h|h
    · rw [Nat.cast_sub h]
      exact le_max_left _ _
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
      exact le_max_right _ _
  linarith

theorem Cycle.fits (h : Cycle K μ) (he : μ.E cost ≤ n) :
    μ.E score ≤ M K n + √(μ.var cost) := by
  refine h.truncate n |>.trans (add_le_add_right ?_ _)
  refine le_trans (b := μ.E (fun p ↦ |cost p - μ.E cost|)) ?_ ?_
  · exact μ.E_mono fun p ↦ max_le ((sub_le_sub_left he _).trans (le_abs_self _)) (abs_nonneg _)
  · have he' := μ.sq_E_le fun p ↦ |cost p - μ.E cost|
    simp only [sq_abs] at he'
    exact le_of_sq_le_sq ((show μ.E _ ^ 2 ≤ μ.var cost from he').trans_eq
      (sq_sqrt (μ.var_nonneg cost)).symm) (sqrt_nonneg _)

/-- A deterministic comparison between a cycle and the shape at any slope. -/
theorem Cycle.shape (h : Cycle K μ) (m n : ℕ) (hfit : m * μ.E cost ≤ K * (n:ℝ)) :
    m * μ.E score ≤ K * G m n := by
  have tile (r : ℕ) :
      (r:ℝ) * (m * μ.E score - K * G m n) ≤ √(r * (m * μ.var cost)) := by
    have t := h.copies (r*m)
    have h₀ : (Waterman.copies μ (r*m)).E cost ≤ ↑(r*(K*n)) := by
      rw [copies_cost]
      push_cast
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hfit (by positivity)
    have e := (copies_score μ (r*m)).trans (t.fits (n := r*(K*n)) h₀)
    have e' := e.trans (add_le_add_left (M_le_G ..) _)
    rw [copies_var, Nat.mul_assoc, Nat.mul_comm m K, G_mul, G_mul] at e'
    push_cast at e'
    rw [mul_assoc (r:ℝ) _ (μ.var cost)] at e'
    linarith
  by_contra! hbad
  let δ := m*μ.E score - K*G m n
  have hd : 0 < δ := sub_pos.mpr hbad
  have hv := μ.var_nonneg cost
  obtain ⟨r,hr⟩ := exists_nat_gt ((m*μ.var cost) / δ^2)
  have hp : 0 < (r:ℝ) := lt_of_le_of_lt (by positivity) hr
  have hsq : ((r:ℝ)*δ)^2 ≤ (r:ℝ) * (m*μ.var cost) :=
    (pow_le_pow_left₀ (by positivity) (tile r) 2).trans_eq (sq_sqrt (by positivity))
  linarith only [hsq,mul_lt_mul_of_pos_left ((div_lt_iff₀ (by positivity : 0 < δ^2)).mp hr) hp]

end Waterman
