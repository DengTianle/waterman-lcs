module

public import Formalization.Words
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# Bounded differences on the fair cube

All bounds are for finite laws. We prove the exponential moment estimate by
revealing one bit at a time and using the exact two-point moment generating function.
-/

@[expose] public section
noncomputable section
open Real Finset Filter
namespace Waterman

variable {α β : Type} {μ : Law α} {ν : Law β} {f : α → ℝ} {d b c u : ℝ}

/-- Variance proxy in units of one fair bit of oscillation one. -/
def SubG (μ : Law α) (f : α → ℝ) (b : ℝ) : Prop :=
  ∀ s : ℝ, μ.E (fun x ↦ exp (s * (f x - μ.E f))) ≤ exp (s^2 * b / 8)

theorem SubG.mono (h : SubG μ f b) (hc : b ≤ c) : SubG μ f c :=
  fun s ↦ (h s).trans (exp_le_exp.mpr (by gcongr))

theorem SubG.neg (h : SubG μ f b) : SubG μ (fun x ↦ - f x) b := by
  intro s
  simpa only [Law.E_neg, neg_sub_neg, ← neg_sub (f _) (μ.E f), mul_neg, neg_mul, neg_sq]
    using h (-s)

theorem SubG.shift (h : SubG μ f b) (a : ℝ) (s : ℝ) :
    μ.E (fun x ↦ exp (s * (f x - a))) ≤ exp (s^2 * b / 8) * exp (s * (μ.E f - a)) := by
  refine le_trans (b := μ.E (fun x ↦ exp (s * (f x - μ.E f))) * exp (s * (μ.E f - a))) ?_
    (mul_le_mul_of_nonneg_right (h s) (exp_pos _).le)
  rw [← Law.E_mul]
  exact μ.E_mono fun x ↦ by rw [← exp_add]; exact exp_le_exp.mpr (by linarith)

theorem SubG.bind {g : β → ℝ} {k : α → Law β}
    (h : SubG μ (fun x ↦ (k x).E g) b) (hk : ∀ x ∈ μ.supp, SubG (k x) g c) :
    SubG (μ.bind k) g (b+c) := by
  intro s
  simp only [Law.E_bind]
  refine le_trans (μ.E_le fun x hx ↦ (hk x hx).shift _ _) ?_
  rw [Law.mul_E, show s^2 * (b+c) / 8 = s^2 * c / 8 + s^2 * b / 8 by ring, exp_add]
  exact mul_le_mul_of_nonneg_left (h s) (exp_pos _).le

theorem SubG.prod {g : α → β → ℝ}
    (h : SubG μ (fun x ↦ ν.E (g x)) b) (hg : ∀ x ∈ μ.supp, SubG ν (g x) c) :
    SubG (μ.prod ν) (fun p ↦ g p.1 p.2) (b+c) :=
  SubG.bind (k := fun x ↦ ν.map (fun y ↦ (x,y))) h hg

theorem SubG.upper (h : SubG μ f b) {s : ℝ} (hs : 0 ≤ s) (u : ℝ) :
    μ.P (fun x ↦ μ.E f + u ≤ f x) ≤ exp (s^2*b/8 - s*u) := by
  rw [exp_sub, le_div_iff₀ (exp_pos _), mul_comm]
  refine le_trans (μ.markov (f := fun x ↦ exp (s*(f x-μ.E f))) (fun _ _ ↦ (exp_pos _).le) ?_) (h s)
  exact fun x _ hx ↦ exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hs)

theorem SubG.lower (h : SubG μ f b) {s : ℝ} (hs : 0 ≤ s) (u : ℝ) :
    μ.P (fun x ↦ f x ≤ μ.E f - u) ≤ exp (s^2*b/8 - s*u) := by
  refine le_trans (μ.P_le ?_) (h.neg.upper hs u)
  intro x _ hx
  rw [Law.E_neg]
  linarith

theorem SubG.abs (h : SubG μ f b) {s : ℝ} (hs : 0 ≤ s) (u : ℝ) :
    μ.P (fun x ↦ u ≤ |f x - μ.E f|) ≤ 2 * exp (s^2*b/8 - s*u) := by
  rw [two_mul]
  refine le_trans ?_ (add_le_add (h.lower hs u) (h.upper hs u))
  unfold Law.P
  rw [← Law.E_add]
  apply Law.E_mono
  intro x
  rcases le_total (f x) (μ.E f) with e|e
  · apply le_add_of_le_of_nonneg _ (ind_nonneg _)
    exact ind_mono (by dsimp only; rw [abs_of_nonpos (sub_nonpos.mpr e)]; intro; linarith)
  · apply le_add_of_nonneg_of_le (ind_nonneg _) _
    exact ind_mono (by dsimp only; rw [abs_of_nonneg (sub_nonneg.mpr e)]; intro; linarith)

/-- Changing a single bit has cost at most `d` on the length `n` cube. -/
def BitLip (n : ℕ) (f : Word → ℝ) (d : ℝ := 1) : Prop :=
  ∀ (a b : Word) (v w : Bool), a.length + 1 + b.length = n →
    f (a ++ [v] ++ b) ≤ f (a ++ [w] ++ b) + d

variable {n m : ℕ} {F : Word → ℝ}

theorem BitLip.cons (h : BitLip (n+1) F d) (u : Bool) :
    BitLip n (fun x ↦ F (u :: x)) d := by
  intro a b v w e
  exact h (u::a) b v w (by simp only [List.length_cons]; omega)

theorem BitLip.neg (h : BitLip n F d) : BitLip n (fun x ↦ - F x) d := by
  intro a b v w e
  linarith [h a b w v e]

theorem bitLip_E {g : α → Word → ℝ} (h : ∀ x ∈ μ.supp, BitLip n (g x) d) :
    BitLip n (fun y ↦ μ.E fun x ↦ g x y) d := by
  intro a b v w e
  exact (μ.E_le (fun x hx ↦ h x hx a b v w e)).trans_eq (by rw [Law.E_add, Law.E_const])

theorem BitLip.subG (h : BitLip n F d) : SubG (U n) F (n * d^2) := by
  induction n generalizing F with
  | zero => intro s; simp
  | succ n ih =>
    intro s
    let A := (U n).E (fun x ↦ F (false :: x))
    let B := (U n).E (fun x ↦ F (true :: x))
    let D := s * (A-B) / 2
    let E := s^2 * (n*d^2) / 8
    have diff (v w : Bool) :
        (U n).E (fun x ↦ F (v :: x)) ≤ (U n).E (fun x ↦ F (w :: x)) + d :=
      ((U n).E_le (fun x hx ↦ h [] x v w (by simp [mem_U.mp hx, Nat.add_comm]))).trans_eq
        (by rw [Law.E_add, Law.E_const]; rfl)
    have hd : |A-B| ≤ d := abs_le.mpr ⟨by linarith [show B ≤ A + d from diff true false],
      by linarith [show A ≤ B + d from diff false true]⟩
    have hc : cosh D ≤ exp (s^2*d^2/8) := by
      refine (cosh_le_exp_half_sq D).trans (exp_le_exp.mpr ?_)
      have hsq := (sq_le_sq.mpr (hd.trans (le_abs_self d)))
      unfold D
      linarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg s)]
    rw [E_succ, E_succ]
    refine le_trans (div_le_div_of_nonneg_right
      (add_le_add ((ih (h.cons false)).shift _ s) ((ih (h.cons true)).shift _ s)) (by norm_num)) ?_
    change (exp E * exp (s * (A - (A+B)/2)) + exp E * exp (s * (B - (A+B)/2))) / 2 ≤ _
    rw [show s * (A - (A+B)/2) = D by unfold D; ring,
        show s * (B - (A+B)/2) = -D by unfold D; ring,
        ← mul_add, mul_div_assoc, ← cosh_eq,
        show s^2 * (((n+1:ℕ):ℝ)*d^2) / 8 = E + s^2*d^2/8 by unfold E; push_cast; ring, exp_add]
    exact mul_le_mul_of_nonneg_left hc (exp_pos _).le

theorem BitLip.unit (h : BitLip n F) : SubG (U n) F n := by simpa using h.subG

theorem bitLip_L (n : ℕ) (y : Word) : BitLip n (fun x ↦ L x y) := by
  intro a b v w _
  simpa using L_replace a [v] [w] b y

theorem bitLip_L_right (n : ℕ) (x : Word) : BitLip n (L x) := by
  intro a b v w e
  rw [L_comm x, L_comm x]
  exact bitLip_L n x a b v w e

theorem bitLip_fresh (n k : ℕ) : BitLip n (fresh k) :=
  bitLip_E (μ := U k) (g := L) fun _ _ ↦ bitLip_L_right _ _

theorem bitLip_sandwich (n : ℕ) (a b y : Word) :
    BitLip n (fun x ↦ L (a ++ x ++ b) y) := by
  intro p q v w _
  simpa using L_replace (a ++ p) [v] [w] (q ++ b) y

theorem subG_pair (m n : ℕ) : SubG (pair m n) (fun p ↦ L p.1 p.2) ((m:ℝ)+n) := by
  apply SubG.prod (g := L)
  · exact (bitLip_E (μ := U n) (g := fun y x ↦ L x y) (n := m) (d := 1)
      (fun y _ ↦ bitLip_L m y)).unit
  · intro x _
    exact (bitLip_L_right _ _).unit

theorem exp_decay {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ exp (-(c*n))) atTop (nhds 0) := by
  have ht : Tendsto (fun n : ℕ ↦ c*(n:ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop
  exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)

theorem exp_beats_pow {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n:ℝ)^k * exp (-(c*n))) atTop (nhds 0) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt k (one_lt_exp_iff.mpr hc)
  simpa only [exp_neg, mul_comm c, exp_natCast_mul, div_eq_mul_inv] using h

theorem eventually_mul_le_exp (C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, C * n ≤ exp (c*n) := by
  have ht := (exp_beats_pow hc 1).const_mul C
  have h := ht.eventually (gt_mem_nhds (show C * 0 < 1 by simp))
  filter_upwards [h] with n hn
  change C * ((n : ℝ)^1 * exp (-(c*n))) < 1 at hn
  rw [pow_one, exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _), one_mul] at hn
  exact hn.le

end Waterman
