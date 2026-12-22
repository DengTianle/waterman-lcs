module

public import Formalization.Renewal

/-!
# The exceptional greedy cycle of Section 2

We use the exception on one of the two complementary patterns only. Ordinary
greedy attempts are capped separately for each target letter. Both changes
preserve the arbitrarily small ratio of score loss to text savings in (4).
-/

@[expose] public section
noncomputable section
open Filter Real List
namespace Waterman

def fairBit : Law Bool := Law.uniform {false, true} (by simp)

@[simp] theorem E_fairBit (f : Bool → ℝ) : fairBit.E f = (f false + f true)/2 := by
  simp [fairBit, Law.E_uniform]
  ring

def branch (c : Bool) (μ ν : Law Word) :=
  fairBit.bind fun d ↦ (if d = c then μ else ν).map (fun w ↦ d::w)

theorem E_branch (c : Bool) (μ ν : Law Word) (f : Word → ℝ) :
    (branch c μ ν).E f = (μ.E (fun w ↦ f (c::w)) + ν.E (fun w ↦ f ((!c)::w)))/2 := by
  cases c <;> simp [branch, add_comm]

theorem Reads.branch {μ ν : Law Word} (h : Reads μ) (g : Reads ν) (c : Bool) :
    Reads (Waterman.branch c μ ν) := by
  filter_upwards [(tendsto_sub_atTop_nat 1).eventually h, (tendsto_sub_atTop_nat 1).eventually g,
    eventually_gt_atTop 0] with n hn gn hn' f
  obtain _|n := n
  · omega
  change ∀ f, (U n).E f = _ at hn gn
  rw [E_succ, E_branch]
  cases c
  · rw [hn (fun w ↦ f (false :: w)), gn (fun w ↦ f (true :: w))]
    simp
  · rw [gn (fun w ↦ f (false :: w)), hn (fun w ↦ f (true :: w)), add_comm]
    simp

/-- Wait up to `t` bits for `c`, then continue with the success or timeout law. -/
def trial (c : Bool) : ℕ → Law Word → Law Word → Law Word
  | 0, _, ν => ν
  | t+1, μ, ν => branch c μ (trial c t μ ν)

theorem Reads.trial {μ ν : Law Word} (h : Reads μ) (g : Reads ν) (c : Bool) (t : ℕ) :
    Reads (Waterman.trial c t μ ν) := by
  induction t with
  | zero => exact g
  | succ t ih => exact h.branch ih c

def size (x : Word) : ℝ := x.length

def timeout (t : ℕ) := (2:ℝ)⁻¹ ^ t

theorem timeout_pos (t : ℕ) : 0 < timeout t := by unfold timeout; positivity

theorem timeout_le (t : ℕ) : timeout t ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem timeout_succ (t : ℕ) : timeout (t+1) = timeout t / 2 := by
  simp only [timeout, pow_succ, div_eq_mul_inv]

/-- The mean length includes the continuation chosen at the end of the trial. -/
theorem trial_size (c : Bool) (t : ℕ) (μ ν : Law Word) :
    (trial c t μ ν).E size = (1-timeout t)*(2+μ.E size) + timeout t * ν.E size := by
  induction t with
  | zero => simp [trial, timeout]
  | succ t ih =>
    have e (d : Bool) (w : Word) : size (d::w) = size w + 1 := by simp [size]
    rw [trial, E_branch, timeout_succ]
    simp only [e, Law.E_add, Law.E_const, ih]
    ring

theorem trial_payoff (c : Bool) (t : ℕ) (μ ν : Law Word) (f g : Word → ℝ)
    (h : ∀ (u w : Word), g w ≤ f (u ++ c::w)) :
    (1-timeout t)*μ.E g + timeout t * ν.E (fun w ↦ f (replicate t (!c) ++ w)) ≤
      (trial c t μ ν).E f := by
  induction t generalizing f with
  | zero => simp [timeout, trial]
  | succ t ih =>
    rw [trial, E_branch, timeout_succ, replicate_succ]
    have e := ih (fun w ↦ f ((!c)::w)) (fun u w ↦ h ((!c)::u) w)
    simp only [cons_append]
    have e' : μ.E g ≤ μ.E (fun w ↦ f (c::w)) := μ.E_mono (fun w ↦ h [] w)
    linarith

def normal (T : ℕ) : Word → Law Word
  | [] => Law.point []
  | c::x => trial c T (normal T x) (normal T x)

theorem normal_reads (T : ℕ) (x : Word) : Reads (normal T x) := by
  induction x with
  | nil => exact reads_nil
  | cons c x ih => exact ih.trial ih c T

theorem normal_size (T : ℕ) (x : Word) :
    (normal T x).E size ≤ 2*x.length := by
  induction x with
  | nil => simp [normal, size]
  | cons c x ih =>
    rw [normal, trial_size, length_cons, Nat.cast_succ]
    linarith [timeout_pos T]

theorem match_head (c : Bool) (u x w : Word) :
    1 + L x w ≤ L (c::x) (u ++ c::w) := by
  have e := L_append [c] x [c] w
  simp only [L_self, singleton_append, length_cons, length_nil, zero_add, Nat.cast_one] at e
  exact e.trans (L_mono (.refl _) (sublist_append_right ..))

theorem normal_score (T : ℕ) (x : Word) :
    (1-timeout T)*x.length ≤ (normal T x).E (L x) := by
  induction x with
  | nil => simp [normal]
  | cons c x ih =>
    rw [normal, length_cons, Nat.cast_succ]
    refine le_trans ?_ (trial_payoff c T (normal T x) (normal T x) (L (c::x))
      (fun w ↦ 1 + L x w) (fun u w ↦ match_head c u x w))
    have e := (normal T x).E_mono (fun w ↦ show L x w ≤
      L (c::x) (replicate T (!c) ++ w) from
        L_mono (sublist_cons_self _ _) (sublist_append_right ..))
    rw [Law.E_add, Law.E_const]
    linarith [mul_le_mul_of_nonneg_left e (timeout_pos T).le]

def pattern (r : ℕ) : Word := false :: replicate r true

@[simp] theorem pattern_len (r : ℕ) : (pattern r).length = r+1 := by simp [pattern]

def play (r T : ℕ) (x : Word) : Law Word :=
  if x = pattern r then trial false r (normal T (replicate r true)) (Law.point [])
  else normal T x

theorem play_reads (r T : ℕ) (x : Word) : Reads (play r T x) := by
  unfold play
  split
  · exact (normal_reads ..).trial reads_nil _ _
  · exact normal_reads ..

theorem play_size (r T : ℕ) (x : Word) :
    (play r T x).E size ≤
      2*x.length - 2*((r:ℝ)+1)*timeout r * ind (x = pattern r) := by
  by_cases e : x = pattern r
  · subst x
    simp only [play, ite_true, trial_size, Law.E_point, ind_of_true trivial, pattern_len,
      mul_one, Nat.cast_succ]
    have h := normal_size T (replicate r true)
    rw [length_replicate] at h
    rw [show size [] = 0 by simp [size]]
    linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (timeout_le r))]
  · simpa [play,e] using normal_size T x

theorem play_score (r T : ℕ) (x : Word) :
    (1-timeout T)*x.length - timeout r * ind (x = pattern r) ≤ (play r T x).E (L x) := by
  by_cases e : x = pattern r
  · subst x
    rw [play, ite_eq_left rfl, ind_of_true rfl, pattern_len, Nat.cast_succ]
    let y := replicate r true
    refine le_trans ?_ (trial_payoff false r (normal T y) (Law.point []) (L (pattern r))
      (fun w ↦ 1 + L y w) (fun u w ↦ match_head false u y w))
    have he : (r:ℝ) ≤ L (pattern r) y := by
      have h := L_mono (sublist_cons_self false y) (.refl y)
      simpa only [L_self, y, pattern, length_replicate] using h
    rw [Law.E_add, Law.E_const, Law.E_point, Bool.not_false, append_nil]
    have h' := normal_score T y
    rw [show y.length = r from length_replicate] at h'
    change _ ≤ _ + timeout r * L (pattern r) y
    linarith only [mul_le_mul_of_nonneg_left he (timeout_pos r).le,
      mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr (timeout_le r)),
      mul_nonneg (mul_pos (timeout_pos T) (timeout_pos r)).le (Nat.cast_nonneg (α := ℝ) r),
      timeout_pos T]
  · simpa [play, e] using normal_score T x

def renewal (r T : ℕ) : Law Input :=
  (U (r+1)).bind (fun x ↦ (play r T x).map fun y ↦ (x,y))

def freq (r : ℕ) := timeout r * timeout (r+1)

theorem freq_pos (r : ℕ) : 0 < freq r := mul_pos (timeout_pos _) (timeout_pos _)

theorem freq_le (r : ℕ) : freq r ≤ 1 := by
  exact (mul_le_mul_of_nonneg_right (timeout_le r) (timeout_pos (r+1)).le).trans
    (by rw [one_mul]; exact timeout_le _)

theorem renewal_cycle (r T : ℕ) : Cycle (r+1) (renewal r T) :=
  Cycle.of_reads (f := play r T) (fun x _ ↦ play_reads r T x)

theorem E_pattern (r : ℕ) :
    (U (r+1)).E (fun x ↦ ind (x = pattern r)) = timeout (r+1) := by
  change (U (r+1)).mass (pattern r) = _
  simp [mass_U, timeout]

theorem E_len (k : ℕ) : (U k).E (fun x ↦ (x.length:ℝ)) = k := by
  rw [← (U k).E_const (k:ℝ)]
  exact Law.E_congr _ fun x hx ↦ by rw [mem_U.mp hx]

theorem renewal_cost (r T : ℕ) :
    (renewal r T).E cost ≤ 2*((r:ℝ)+1)*(1-freq r) := by
  refine ((U (r+1)).E_mono (play_size r T)).trans ?_
  rw [Law.E_sub, Law.mul_E, E_len, Law.mul_E, E_pattern, Nat.cast_succ]
  unfold freq
  linarith

theorem renewal_gain (r T : ℕ) :
    (1-timeout T)*((r:ℝ)+1) - freq r ≤ (renewal r T).E score := by
  refine le_trans ?_ ((U (r+1)).E_mono (play_score r T))
  rw [Law.E_sub, Law.mul_E, E_len, Law.mul_E, E_pattern, Nat.cast_succ]
  exact le_rfl

/-- An integral-ray form of (4). The unused factor of two in the text
saving absorbs rounding and permits any smaller positive perturbation. -/
theorem renewal_shape (r m n : ℕ) (hh : 2*(m:ℝ) ≤ n + 2*freq r*m) :
    (m:ℝ) * ((r:ℝ)+1 - 2*freq r) ≤ ((r:ℝ)+1) * G m n := by
  have ht : Tendsto timeout atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨T,hT⟩ := ((ht.mul_const ((r:ℝ)+1)).eventually
    (gt_mem_nhds (show 0*((r:ℝ)+1) < freq r by simpa using freq_pos r))).exists
  change timeout T * ((r:ℝ)+1) < freq r at hT
  have hfit : (m:ℝ) * (renewal r T).E cost ≤ ((r+1:ℕ):ℝ) * n := by
    rw [Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_left (renewal_cost r T) (Nat.cast_nonneg (α := ℝ) m),
      mul_le_mul_of_nonneg_left hh (show 0 ≤ (r:ℝ)+1 by positivity)]
  have hg := (renewal_cycle r T).shape m n hfit
  rw [Nat.cast_succ] at hg
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)) hg
  linarith [renewal_gain r T]

theorem near_embedding {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/4 ∧ ∀ m n : ℕ, 2*(m:ℝ) ≤ n + 2*d*m →
      (m:ℝ) ≤ G m n + ε*d*m := by
  obtain ⟨r,hr⟩ := exists_nat_gt (2/ε)
  have hp : 0 < r := Nat.cast_pos.mp (lt_trans (by positivity) hr)
  have h₁ : timeout r ≤ 1/2 := by
    cases r with
    | zero => omega
    | succ r => rw [timeout_succ]; linarith [timeout_le r]
  have h₂ : timeout (r+1) ≤ 1/2 := by rw [timeout_succ]; linarith [timeout_le r]
  refine ⟨freq r, freq_pos r, ?_, ?_⟩
  · unfold freq
    linarith [mul_le_mul h₁ h₂ (timeout_pos _).le (by norm_num)]
  · intro m n h
    apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ)+1 by positivity)
    have hs : 2 ≤ ((r:ℝ)+1) * ε := by linarith [(div_lt_iff₀ hε).mp hr]
    linarith only [renewal_shape r m n h, mul_le_mul_of_nonneg_right hs
      (mul_nonneg (freq_pos r).le (Nat.cast_nonneg (α := ℝ) m))]

end Waterman
