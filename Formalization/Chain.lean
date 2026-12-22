module

public import Formalization.Neighbors

/-!
# A generating sum over disjoint failed slabs

The first candidate row is reached from a dummy point n units before
the first real row. At subsequent steps the auxiliary centers bound the
number of choices. The allowed set shrinks to maintain disjointness in
both words, even when the Y coordinates occur out of order.
-/

@[expose] public section
noncomputable section
open Real Finset Classical
namespace Waterman.Slab

abbrev Data (m : ℕ) := Word × (Fin m → Word)
variable {s m n g t d R : ℕ} {c : ℝ} {w v : Place m} {z : Tag m}
    {A : Place m → Prop} {F : Input → ℝ} {D : Data m → Prop}

def read (s : ℕ) (w : Place m) (p : Input) : Data m :=
  (win p.1 w.1 s,fun a ↦ win p.2 (w.2.1 a) (8*s))

structure Fits (n s : ℕ) (w : Place m) : Prop where
  x : w.1+s ≤ n
  y : ∀ a, w.2.1 a + 8*s ≤ n
  apart : ∀ a b, a ≠ b → 8*s ≤ gapN (w.2.1 a) (w.2.1 b)

def Away (s : ℕ) (w v : Place m) :=
  s ≤ gapN w.1 v.1 ∧ ∀ a b, 8*s ≤ gapN (w.2.1 a) (v.2.1 b)

theorem Away.symm (h : Away s w v) : Away s v w :=
  ⟨by rw [gapN_comm]; exact h.1,fun a b ↦ by rw [gapN_comm]; exact h.2 b a⟩

def Uses (s : ℕ) (A : Place m → Prop) (F : Input → ℝ) :=
  ∀ p q, (∀ w, A w → read s w p = read s w q) → F p = F q

/-- Independence and one fixed-location probability bound suffice. -/
def TestBound (n s : ℕ) (D : Data m → Prop) (c : ℝ) : Prop :=
  ∀ w, Fits n s w → ∀ F : Input → ℝ, (∀ p, 0 ≤ F p) → Uses s (Away s w) F →
    (pair n n).E (fun p ↦ ind (D (read s w p)) * F p) ≤ exp (-(c*s)) * (pair n n).E F

def extend (s : ℕ) (A : Place m → Prop) (w : Place m) :=
  fun v ↦ A v ∧ Away s w v

def weight (s g : ℕ) := exp (-(rate s*(↑(g+1):ℝ)) + 1)

def term (n s : ℕ) (D : Data m → Prop) (A : Place m → Prop) (w : Place m)
    (g : ℕ) (F : Input → ℝ) (p : Input) :=
  if Fits n s w ∧ A w then weight s g * (ind (D (read s w p)) * F p) else 0

def Z (n s : ℕ) (D : Data m → Prop) :
    ℕ → ℕ → ℕ → Tag m → (Place m → Prop) → Input → ℝ
  | 0, _, R, _, _, _ => exp (-(rate s*R))
  | d+1, t, R, z, A, p => exp (-(rate s*R)) +
    ∑ g ∈ range R, ∑ v ∈ near z s g, term n s D A (t+g-n,v) g
      (Z n s D d (t+g+1) (R-(g+1)) v (extend s A (t+g-n,v))) p

theorem term_nonneg (h : ∀ p, 0 ≤ F p) (n s : ℕ) (D : Data m → Prop)
    (A : Place m → Prop) (w : Place m) (g : ℕ) (p : Input) : 0 ≤ term n s D A w g F p := by
  unfold term
  split
  · exact mul_nonneg (exp_pos _).le (mul_nonneg (ind_nonneg _) (h _))
  · exact le_rfl

theorem Z_base (n s : ℕ) (D : Data m → Prop) (d t R : ℕ) (z : Tag m)
    (A : Place m → Prop) (p : Input) : exp (-(rate s*R)) ≤ Z n s D d t R z A p := by
  induction d generalizing t R z A p with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Z]
    apply le_add_of_nonneg_right
    apply sum_nonneg
    intro g _
    apply sum_nonneg
    intro v _
    apply term_nonneg
    intro q
    exact (exp_pos _).le.trans (ih ..)

theorem Z_nonneg (n s : ℕ) (D : Data m → Prop) (d t R : ℕ) (z : Tag m)
    (A : Place m → Prop) (p : Input) : 0 ≤ Z n s D d t R z A p :=
  (exp_pos _).le.trans (Z_base ..)

theorem Z_uses (n s : ℕ) (D : Data m → Prop) (d t R : ℕ) (z : Tag m)
    (A : Place m → Prop) : Uses s A (Z n s D d t R z A) := by
  induction d generalizing t R z A with
  | zero => exact fun _ _ _ ↦ rfl
  | succ d ih =>
    intro p q h
    rw [Z,Z]
    congr 1
    apply sum_congr rfl
    intro g _
    apply sum_congr rfl
    intro v _
    unfold term
    split
    next ha =>
      rw [h _ ha.2,ih _ _ _ (extend s A (t+g-n,v)) p q (fun w hw ↦ h w hw.1)]
    next => rfl

theorem E_term (ht : TestBound n s D c) (hp : ∀ p, 0 ≤ F p)
    (hu : Uses s (Away s w) F) (he : (pair n n).E F ≤ 1) (A : Place m → Prop) (g : ℕ) :
    (pair n n).E (term n s D A w g F) ≤ exp (-(rate s*(↑(g+1):ℝ)) + 1 - c*s) := by
  unfold term
  by_cases hw : Fits n s w ∧ A w
  · simp only [ite_eq_left hw,Law.mul_E,weight]
    conv_rhs => rw [sub_eq_add_neg,exp_add]
    exact mul_le_mul_of_nonneg_left ((ht _ hw.1 F hp hu).trans
      (mul_le_of_le_one_right (exp_pos _).le he)) (exp_pos _).le
  · simp only [ite_eq_right hw,Law.E_const]
    exact (exp_pos _).le

theorem E_Z (ht : TestBound n s D c) (hc : Affordable m s c)
    (d t R : ℕ) (z : Tag m) (A : Place m → Prop) :
    (pair n n).E (Z n s D d t R z A) ≤ 1 := by
  induction d generalizing t R z A with
  | zero =>
    apply Law.E_le_const
    exact fun _ _ ↦ exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg (rate_pos _).le (Nat.cast_nonneg _)))
  | succ d ih =>
    simp only [Z,Law.E_add,Law.E_const,Law.E_sum]
    have bound (g : ℕ) (_ : g ∈ range R) :
        ∑ v ∈ near z s g, (pair n n).E (term n s D A (t+g-n,v) g
          (Z n s D d (t+g+1) (R-(g+1)) v (extend s A (t+g-n,v)))) ≤
          exp (-(rate s/2*g)) * (1-exp (-(rate s/2))) := by
      refine le_trans ?_ (hc z g)
      rw [← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro v _
      refine E_term ht (fun p ↦ Z_nonneg ..) ?_ (ih ..) _ _
      intro p q h
      exact Z_uses _ _ _ _ _ _ _ _ p q fun w hw ↦ h w hw.2
    refine le_trans (add_le_add_right (sum_le_sum bound) _) ?_
    rw [← sum_mul,geom_exp]
    have hr := rate_pos s
    have h : exp (-(rate s*R)) ≤ exp (-(rate s/2*R)) := by
      rw [exp_le_exp]
      nlinarith [Nat.cast_nonneg (α := ℝ) R]
    linarith

end Waterman.Slab
