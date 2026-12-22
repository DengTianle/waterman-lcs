module

public import Formalization.ZeroBlock
public import Formalization.Shape

/-!
# Greedy embedding and the strict gap

At each text bit, test the next required symbol (or a dummy symbol when done).
For the gap we sum over all deletion masks with weight `exp (-a)` per
deletion. This is the generating-function version of the union bound in (3).
-/

@[expose] public section
noncomputable section
open Real Filter List
namespace Waterman

variable {α : Type} {s a ρ ε : ℝ} {m n : ℕ} {x y z : Word}

/-- The elementary exponential Jensen inequality on a finite space. -/
theorem Law.exp_E_le (μ : Law α) (f : α → ℝ) :
    exp (μ.E f) ≤ μ.E (fun x ↦ exp (f x)) := by
  have h := μ.E_mono (fun x ↦ Real.add_one_le_exp (f x - μ.E f))
  simp only [Law.E_add, Law.E_sub, Law.E_const, sub_self, zero_add, exp_sub, Law.E_div] at h
  simpa using (le_div_iff₀ (exp_pos _)).mp h

theorem Law.E_le_of_exp {μ : Law α} {f : α → ℝ} {b : ℝ}
    (h : μ.E (fun x ↦ exp (f x)) ≤ exp b) : μ.E f ≤ b :=
  exp_le_exp.mp ((μ.exp_E_le f).trans h)

/-- Number of successful tests in `x` while looking for `y`. -/
def greedy : Word → Word → ℕ
  | [], _ => 0
  | c::x, y =>
    if c = y.headD false then greedy x y.tail + 1 else greedy x y

theorem greedy_law (n : ℕ) (y : Word) (f : ℕ → ℝ) :
    (U n).E (fun x ↦ f (greedy x y)) = (U n).E (fun x ↦ f (x.count false)) := by
  induction n generalizing y f with
  | zero => simp [greedy]
  | succ n ih =>
    rw [E_succ, E_succ]
    cases he : y.headD false <;>
      simp only [greedy, he, Bool.false_eq_true, Bool.true_eq_false,
        ite_true, ite_false, count_cons, beq_iff_eq, add_zero]
    · rw [ih y.tail (fun a ↦ f (a+1)), ih y f]
    · rw [ih y.tail (fun a ↦ f (a+1)), ih y f, add_comm]

theorem greedy_sublist (x y : Word) : y.take (greedy x y) <+ x := by
  induction x generalizing y with
  | nil => simp [greedy]
  | cons c x ih =>
    cases y with
    | nil => simp
    | cons d y =>
      by_cases h : c = d
      · subst d
        simpa only [greedy, headD_cons, ite_true, tail_cons, take_succ_cons] using
          (ih y).cons_cons c
      · simpa only [greedy, headD_cons, h, ite_false] using (ih (d::y)).cons c

theorem greedy_ge_of_sublist (h : y <+ x) : y.length ≤ greedy x y := by
  induction x generalizing y with
  | nil => simp_all
  | cons c x ih =>
    cases y with
    | nil => simp
    | cons d y =>
      by_cases e : c = d
      · subst d
        simpa [greedy] using ih (cons_sublist_cons.mp h)
      · have h' : d :: y <+ x := (sublist_cons_iff.mp h).resolve_right (by simp [Ne.symm e])
        simpa [greedy, e] using ih h'

theorem greedy_le_lcs (x y : Word) : min (greedy x y) y.length ≤ lcs x y := by
  simpa only [length_take] using le_lcs (greedy_sublist x y) (take_sublist _ y)

theorem count_second (n : ℕ) :
    (U n).E (fun x ↦ ((x.count false:ℝ) - (n:ℝ)/2)^2) = (n:ℝ)/4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [E_succ, ← Law.E_add]
    have e (x : Word) :
        (((false::x).count false:ℝ) - ((n+1 : ℕ):ℝ)/2)^2 +
          (((true::x).count false:ℝ) - ((n+1 : ℕ):ℝ)/2)^2 =
        2*((x.count false:ℝ) - (n:ℝ)/2)^2 + 1/2 := by simp; ring
    simp only [e, Law.E_add, Law.mul_E, Law.E_const, ih]
    push_cast
    ring

theorem fresh_greedy (n : ℕ) (y : Word) :
    min (y.length:ℝ) ((n:ℝ)/2) - √(n:ℝ)/2 ≤ fresh n y := by
  have e : (U n).E (fun x ↦ |(greedy x y:ℝ) - (n:ℝ)/2|) ≤ √(n:ℝ)/2 := by
    rw [greedy_law n y (fun a ↦ |(a:ℝ) - n/2|)]
    have h := (U n).sq_E_le fun x ↦ |(x.count false:ℝ) - (n:ℝ)/2|
    simp only [sq_abs, count_second] at h
    exact le_of_sq_le_sq (by rw [div_pow, sq_sqrt (by positivity)]; linarith) (by positivity)
  refine le_trans (sub_le_sub_left e _) ?_
  rw [← (U n).E_const (min _ _), ← Law.E_sub]
  apply Law.E_mono
  intro x
  have h : min (greedy x y:ℝ) y.length ≤ L x y := by
    unfold L
    exact_mod_cast greedy_le_lcs x y
  refine le_trans (le_min ?_ ?_) h
  · linarith [min_le_right (y.length:ℝ) ((n:ℝ)/2), neg_le_abs ((greedy x y:ℝ) - n/2)]
  · exact (sub_le_self _ (abs_nonneg _)).trans (min_le_left _ _)

theorem M_greedy (n m : ℕ) : min (m:ℝ) ((n:ℝ)/2) - √(n:ℝ)/2 ≤ M n m := by
  rw [← E_fresh]
  exact (U m).const_le_E fun y hy ↦ by simpa [mem_U.mp hy] using fresh_greedy n y

theorem G_two_one : G 2 1 = 1 := by
  refine le_antisymm (by simpa using G_le_right 2 1) ?_
  by_contra! h
  let d := 1 - G 2 1
  have hd : 0 < d := sub_pos.mpr h
  obtain ⟨r,hr⟩ := exists_nat_gt (1/d^2)
  have hp : 0 < (r:ℝ) := lt_trans (by positivity) hr
  have hg := (M_greedy (r*2) (r*1)).trans (M_le_G _ _)
  rw [G_mul] at hg
  push_cast at hg
  rw [show (r:ℝ)*1 = r by ring, show (r:ℝ)*2/2 = r by ring, min_self] at hg
  have h₁ : (r:ℝ)*d ≤ √((r:ℝ)*2)/2 := by unfold d; linarith
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  rw [div_pow, sq_sqrt (by positivity)] at h₂
  have h₃ := mul_lt_mul_of_pos_left ((div_lt_iff₀ (by positivity : 0 < d^2)).mp hr) hp
  linarith

theorem G_one_two : G 1 2 = 1 := by rw [G_comm, G_two_one]

/-- Sum over deletion masks. Equal subsequences coming from different masks
are counted separately. -/
def deletions (q : ℝ) : Word → (Word → ℝ) → ℝ
  | [], f => f []
  | c::y, f => q * deletions q y f + deletions q y (fun w ↦ f (c::w))

theorem deletions_mono {q : ℝ} (hq : 0 ≤ q) (y : Word) {f g : Word → ℝ}
    (h : ∀ w, f w ≤ g w) : deletions q y f ≤ deletions q y g := by
  induction y generalizing f g with
  | nil => exact h []
  | cons b y ih =>
    rw [deletions, deletions]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih h) hq) (ih (fun _ ↦ h _))

theorem deletions_nonneg {q : ℝ} (hq : 0 ≤ q) (y : Word) {f : Word → ℝ}
    (hf : ∀ w, 0 ≤ f w) : 0 ≤ deletions q y f := by
  induction y generalizing f with
  | nil => exact hf []
  | cons b y ih =>
    rw [deletions]
    exact add_nonneg (mul_nonneg hq (ih hf)) (ih (fun _ ↦ hf _))

theorem deletions_const (q c : ℝ) (y : Word) :
    deletions q y (fun _ ↦ c) = (q+1)^y.length * c := by
  induction y with
  | nil => simp [deletions]
  | cons b y ih => rw [deletions, ih, length_cons, pow_succ]; ring

theorem deletions_le (h : z <+ y) {f : Word → ℝ} (hf : ∀ w, 0 ≤ f w) (a : ℝ) :
    exp (-a * ((y.length:ℝ) - z.length)) * f z ≤ deletions (exp (-a)) y f := by
  induction h generalizing f with
  | slnil => simp [deletions]
  | @cons z y b h ih =>
    rw [deletions, length_cons, Nat.cast_succ, show -a * ((y.length:ℝ) + 1 - z.length) =
      -a + -a * ((y.length:ℝ) - z.length) by ring, exp_add, mul_assoc]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (ih hf) (exp_pos _).le)
      (deletions_nonneg (exp_pos _).le _ (fun _ ↦ hf _))
  | @cons_cons z y b h ih =>
    rw [deletions, length_cons, length_cons, Nat.cast_succ, Nat.cast_succ, add_sub_add_right_eq_sub]
    exact le_add_of_nonneg_of_le (mul_nonneg (exp_pos _).le (deletions_nonneg (exp_pos _).le _ hf))
      (ih (fun _ ↦ hf _))

theorem E_deletions (μ : Law α) (q : ℝ) (y : Word) (f : α → Word → ℝ) :
    μ.E (fun x ↦ deletions q y (f x)) = deletions q y (fun z ↦ μ.E fun x ↦ f x z) := by
  induction y generalizing f with
  | nil => rfl
  | cons b y ih =>
    simp only [deletions, Law.E_add, Law.mul_E, ih f, ih (fun x z ↦ f x (b::z))]

theorem greedy_mgf (n : ℕ) (y : Word) (s : ℝ) :
    (U n).E (fun x ↦ exp (s*((greedy x y:ℝ) - (n:ℝ)/2))) ≤ exp (s^2*n/8) := by
  rw [greedy_law n y (fun a ↦ exp (s*((a:ℝ) - (n:ℝ)/2)))]
  simpa only [count_mean] using (bitLip_count n).unit s

theorem fresh_embedding (n : ℕ) (y : Word) (hs : 0 ≤ s) (a : ℝ) :
    s * (fresh n y - n/2) - a * (y.length - fresh n y) ≤
      (y.length:ℝ) * exp (-a) + s^2*n/8 := by
  let F := fun (x z : Word) ↦ exp (s * ((greedy x z:ℝ) - n/2))
  have h (x : Word) : exp (s*(L x y - n/2) - a*(y.length - L x y)) ≤
      deletions (exp (-a)) y (F x) := by
    obtain ⟨z,hx,hy,he⟩ := lcs_spec x y
    refine le_trans ?_ (deletions_le hy (f := F x) (fun _ ↦ (exp_pos _).le) a)
    have hz : L x y = z.length := by rw [L,he]
    unfold F
    rw [← exp_add, exp_le_exp, hz]
    have ht : (z.length:ℝ) ≤ greedy x z := by exact_mod_cast greedy_ge_of_sublist hx
    linarith [mul_le_mul_of_nonneg_left ht hs]
  have hb := (U n).E_mono h
  rw [E_deletions] at hb
  have hc := hb.trans (deletions_mono (exp_pos _).le y (g := fun _ ↦ exp (s^2*n/8))
    (fun z ↦ greedy_mgf n z s))
  rw [deletions_const] at hc
  have hd := hc.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by positivity) (add_one_le_exp (exp (-a))) y.length) (exp_pos _).le)
  rw [← exp_natCast_mul, ← exp_add] at hd
  simpa only [Law.E_sub, Law.E_const, Law.mul_E, fresh] using Law.E_le_of_exp hd

theorem M_embedding (n m : ℕ) (hs : 0 ≤ s) (a : ℝ) :
    s * (M n m - n/2) - a * (m - M n m) ≤ m * exp (-a) + s^2*n/8 := by
  have h := (U m).E_le (fun y _ ↦ fresh_embedding n y hs a)
  have hlen : (U m).E (fun y ↦ (y.length:ℝ)) = m := by
    rw [← (U m).E_const (m:ℝ)]
    exact Law.E_congr _ fun y hy ↦ by rw [mem_U.mp hy]
  simpa only [Law.E_add, Law.E_sub, Law.mul_E, Law.E_mul, Law.E_const, E_fresh, hlen] using h

/-- Uniform version of (3), also valid at finite lengths. -/
theorem embedding_gap (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n m : ℕ, (1/2+ρ)*n ≤ (m:ℝ) → m ≤ 2*n →
      M n m + δ*n ≤ m := by
  obtain ⟨a,ha,ha'⟩ := (((exp_decay one_pos).eventually
    (gt_mem_nhds (show 0 < ρ^2/8 by positivity))).and (eventually_gt_atTop 0)).exists
  change exp (-(1*(a:ℝ))) < ρ^2/8 at ha
  rw [one_mul] at ha
  refine ⟨(ρ^2/2)/(ρ+a), by positivity, ?_⟩
  intro n m hm hm'
  have he := M_embedding n m hρ.le a
  have hb : (m:ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast hm'
  have hc : (m:ℝ)*exp (-a) ≤ 2*n*(ρ^2/8) :=
    mul_le_mul hb ha.le (exp_pos _).le (by positivity)
  rw [div_mul_eq_mul_div, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  linarith only [he,hc,mul_le_mul_of_nonneg_left hm hρ.le,
    mul_nonneg (sq_nonneg ρ) (Nat.cast_nonneg (α := ℝ) n)]

end Waterman
