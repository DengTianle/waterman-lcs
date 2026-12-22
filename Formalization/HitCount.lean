module

public import Formalization.Windows

/-!
# Counting ordered disjoint rectangles (Sections 3 and 7)

We use a generating function instead of stars and bars. A term pays geometric
weights for the two gaps before its first rectangle, then starts a fresh sum in
the suffix. A hit contributes a factor `exp 1`. Thus a selected chain gives a
lower bound for the sum without any independence hypothesis on its selection.
-/

@[expose] public section
noncomputable section
open Filter Real Finset
namespace Waterman

/-- Total reference mass, summed over all possible second lengths up to `n`. -/
def refMass (b n : ℕ) (E : Input → Prop) :=
  ∑ v ∈ range (n+1), (pair b v).P E

namespace Hit
variable {b n m i j v d : ℕ} {E : Input → Prop} {r : ℝ} {p : Input}

def test (E : Input → Prop) (p : Input) := exp 1 * ind (E p)
def base (r : ℝ) (p : Input) := exp (-(r*p.1.length))
def term (b : ℕ) (E : Input → Prop) (r : ℝ) (F : Input → ℝ)
    (i j v : ℕ) (p : Input) :=
  exp (-(r*i)) * (exp (-(r*j)) *
    (test E (rect p i j b v) * F (after p (i+b) (j+v))))

def Z (b : ℕ) (E : Input → Prop) (r : ℝ) : ℕ → Input → ℝ
  | 0, p => base r p
  | d+1, p => base r p + ∑ i ∈ starts p.1.length b, ∑ j ∈ range (p.2.length+1),
      ∑ v ∈ range (p.2.length-j+1), term b E r (Z b E r d) i j v p

theorem term_nonneg {F : Input → ℝ} (h : ∀ p, 0 ≤ F p) (b : ℕ) (E : Input → Prop)
    (r : ℝ) (i j v : ℕ) (p : Input) : 0 ≤ term b E r F i j v p :=
  mul_nonneg (exp_pos _).le (mul_nonneg (exp_pos _).le (mul_nonneg
    (mul_nonneg (exp_pos _).le (ind_nonneg _)) (h _)))

theorem Z_base (b : ℕ) (E : Input → Prop) (r : ℝ) (d : ℕ) (p : Input) :
    base r p ≤ Z b E r d p := by
  induction d generalizing p with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Z]
    apply le_add_of_nonneg_right
    exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
      term_nonneg (fun p ↦ (exp_pos _).le.trans (ih p)) .. 

theorem Z_pos (b : ℕ) (E : Input → Prop) (r : ℝ) (d : ℕ) (p : Input) :
    0 < Z b E r d p := (exp_pos _).trans_le (Z_base ..)

theorem term_le_Z (hi : i+b ≤ p.1.length) (hj : j+v ≤ p.2.length) :
    term b E r (Z b E r d) i j v p ≤ Z b E r (d+1) p := by
  rw [Z]
  have ha := fun i j v ↦ term_nonneg (fun x ↦ (Z_pos b E r d x).le) b E r i j v p
  refine le_add_of_nonneg_of_le (exp_pos _).le ?_
  refine le_trans ?_ (single_le_sum (fun i _ ↦ sum_nonneg fun j _ ↦ sum_nonneg fun v _ ↦
    ha i j v) (mem_starts.mpr hi))
  refine le_trans ?_ (single_le_sum (fun j _ ↦ sum_nonneg fun v _ ↦ ha i j v)
    (mem_range.mpr (show j < p.2.length+1 by omega)))
  exact single_le_sum (fun v _ ↦ ha i j v) (mem_range.mpr (by omega))

theorem E_term (hi : i+b ≤ m) (hj : j+v ≤ n) (F : Input → ℝ)
    (hf : ∀ a c, (pair a c).E F ≤ 1) :
    (pair m n).E (term b E r F i j v) ≤
      exp (-(r*i)) * (exp (-(r*j)) * (exp 1 * (pair b v).P E)) := by
  unfold term
  rw [Law.mul_E, Law.mul_E, E_rect_mul hi hj]
  have ht : (pair b v).E (test E) = exp 1 * (pair b v).P E := Law.mul_E .. 
  rw [ht]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact mul_le_of_le_one_right (mul_nonneg (exp_pos _).le (Law.P_nonneg _ _)) (hf ..)

theorem E_Z_succ (m n b d : ℕ) (E : Input → Prop) (r : ℝ) :
    (pair m n).E (Z b E r (d+1)) = exp (-(r*m)) +
      ∑ i ∈ starts m b, ∑ j ∈ range (n+1), ∑ v ∈ range (n-j+1),
        (pair m n).E (term b E r (Z b E r d) i j v) := by
  simp only [← Law.E_sum]
  conv_rhs => lhs; rw [← (pair m n).E_const (exp _)]
  rw [← Law.E_add]
  apply Law.E_congr
  intro p hp
  obtain ⟨hx,hy⟩ := mem_pair.mp hp
  rw [Z, base, hx, hy]

/-- The key two-gap estimate. Each of the two sums over possible starting
positions costs a factor at most `1/(1-exp(-r))`. -/
theorem E_Z (hb : 0 < b) (hr : 0 < r)
    (he : ∀ n, exp 1 * refMass b n E ≤ (1-exp (-r))^2) (d m n : ℕ) :
    (pair m n).E (Z b E r d) ≤ 1 := by
  induction d generalizing m n with
  | zero =>
    apply Law.E_le_const
    intro p _
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr.le (Nat.cast_nonneg _)))
  | succ d ih =>
    rw [E_Z_succ]
    have hgap := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
    have row (i : ℕ) (hi : i ∈ starts m b) :
        ∑ j ∈ range (n+1), ∑ v ∈ range (n-j+1),
          (pair m n).E (term b E r (Z b E r d) i j v) ≤
        exp (-(r*i)) * (1-exp (-r)) := by
      have hi' := mem_starts.mp hi
      calc
        _ ≤ ∑ j ∈ range (n+1), exp (-(r*i)) * (exp (-(r*j)) * (1-exp (-r))^2) := by
          apply sum_le_sum
          intro j hj
          have hj' := mem_range.mp hj
          refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (he (n-j)) (exp_pos _).le) (exp_pos _).le)
          simp only [refMass, mul_sum]
          apply sum_le_sum
          intro v hv
          have hv' := mem_range.mp hv
          exact E_term hi' (by omega) _ ih
        _ ≤ _ := by
          rw [← mul_sum, ← sum_mul]
          apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
          rw [sq, ← mul_assoc, geom_exp]
          exact mul_le_of_le_one_left hgap.le (sub_le_self _ (exp_pos _).le)
    refine le_trans (add_le_add_right (sum_le_sum row) _) ?_
    rw [← sum_mul, starts, geom_exp]
    have hle : (↑(m+1-b):ℝ) ≤ (m:ℝ) := by exact_mod_cast (show m+1-b ≤ m by omega)
    linarith [exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hle hr.le))]

theorem exp_count_of_first {u : ℝ} (hr : 0 < r) (hi : i+b ≤ p.1.length)
    (hj : j+v ≤ p.2.length) (hit : E (rect p i j b v))
    (h : exp (u - r*((after p (i+b) (j+v)).1.length + (after p (i+b) (j+v)).2.length)) ≤
      Z b E r d (after p (i+b) (j+v))) :
    exp (u+1 - r*(p.1.length + p.2.length)) ≤ Z b E r (d+1) p := by
  refine le_trans ?_ (term_le_Z hi hj)
  rw [term, test, ind_of_true hit, mul_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (exp_pos _).le) (exp_pos _).le) (exp_pos _).le)
  simp only [after, List.length_drop, Nat.cast_sub hi, Nat.cast_sub hj, Nat.cast_add, ← exp_add]
  apply exp_le_exp.mpr
  linarith [mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) b),
    mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) v)]

/-- Disjointness only within the chosen chain is required. -/
theorem chain_le (hr : 0 < r) (s : Finset ℕ) (I J V : ℕ → ℕ) (hd : s.card ≤ d)
    (hx : ∀ a ∈ s, I a + b ≤ p.1.length)
    (hy : ∀ a ∈ s, J a + V a ≤ p.2.length)
    (ox : ∀ a ∈ s, ∀ c ∈ s, a < c → I a + b ≤ I c)
    (oy : ∀ a ∈ s, ∀ c ∈ s, a < c → J a + V a ≤ J c)
    (he : ∀ a ∈ s, E (rect p (I a) (J a) b (V a))) :
    exp (s.card - r*(p.1.length + p.2.length)) ≤ Z b E r d p := by
  induction d generalizing p s I J V with
  | zero =>
    have h : s.card = 0 := by omega
    rw [h, Nat.cast_zero, Z, base]
    apply exp_le_exp.mpr
    linarith [mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) p.2.length)]
  | succ d ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · refine le_trans ?_ (Z_base ..)
      rw [card_empty,Nat.cast_zero,base]
      apply exp_le_exp.mpr
      linarith [mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) p.2.length)]
    let a := s.min' hs
    have ha : a ∈ s := s.min'_mem hs
    let i := I a + b
    let j := J a + V a
    have hh (c : ℕ) (hc : c ∈ s.erase a) : c ∈ s ∧ i ≤ I c ∧ j ≤ J c := by
      obtain ⟨hne,hc⟩ := mem_erase.mp hc
      have hlt : a < c := lt_of_le_of_ne (s.min'_le _ hc) (Ne.symm hne)
      exact ⟨hc, ox _ ha _ hc hlt, oy _ ha _ hc hlt⟩
    have hc := card_erase_add_one ha
    rw [← hc, Nat.cast_add, Nat.cast_one]
    apply exp_count_of_first hr (hx a ha) (hy a ha) (he a ha)
    apply ih (s.erase a) (fun c ↦ I c - i) (fun c ↦ J c - j) V (by omega)
    · intro c h
      obtain ⟨h₀,h₁,_⟩ := hh c h
      have := hx c h₀
      change I c - i + b ≤ (p.1.drop i).length
      rw [List.length_drop]
      omega
    · intro c h
      obtain ⟨h₀,_,h₁⟩ := hh c h
      have := hy c h₀
      change J c - j + V c ≤ (p.2.drop j).length
      rw [List.length_drop]
      omega
    · intro c h c' h' hlt
      have h₁ := (hh c h).2.1
      have := ox c (hh c h).1 c' (hh c' h').1 hlt
      omega
    · intro c h c' h' hlt
      have h₁ := (hh c h).2.2
      have := oy c (hh c h).1 c' (hh c' h').1 hlt
      omega
    · intro c h
      obtain ⟨h₀,h₁,h₂⟩ := hh c h
      rw [rect_after p h₁ h₂]
      exact he c h₀

/-- A nonnegative upper bound for every adaptively chosen chain of hits. -/
def cap (b : ℕ) (E : Input → Prop) (r : ℝ) (d : ℕ) (p : Input) :=
  log (Z b E r d p) + r*(p.1.length+p.2.length)

theorem le_cap {u : ℝ}
    (h : exp (u - r*(p.1.length+p.2.length)) ≤ Z b E r d p) : u ≤ cap b E r d p :=
  sub_le_iff_le_add.mp ((le_log_iff_exp_le (Z_pos ..)).mpr h)

theorem E_cap (hb : 0 < b) (hr : 0 < r) (he : ∀ n, exp 1 * refMass b n E ≤ (1-exp (-r))^2)
    (d m n : ℕ) :
    (pair m n).E (cap b E r d) ≤ r*(m+n) := by
  unfold cap
  rw [Law.E_add]
  have hl : (pair m n).E (fun p ↦ log (Z b E r d p)) ≤ 0 := by
    refine le_trans ((pair m n).E_mono fun p ↦ log_le_sub_one_of_pos (Z_pos b E r d p)) ?_
    rw [Law.E_sub, Law.E_const]
    exact sub_nonpos.mpr (E_Z hb hr he d m n)
  refine le_trans (add_le_add_left hl _) ?_
  rw [zero_add]
  apply Law.E_le_const
  intro p hp
  obtain ⟨h₁,h₂⟩ := mem_pair.mp hp
  rw [h₁,h₂]

end Hit

end Waterman
