module

public import Formalization.Basic
public import Formalization.Law

/-!
# Uniform binary words

`U n` is the uniform law on the `2^n` words of length `n`. The main splitting
lemmas express this law by concatenation of independent words.
-/

@[expose] public section
noncomputable section
open Finset List
namespace Waterman

def words : ℕ → Finset Word
  | 0 => {[]}
  | n+1 => (({false, true} : Finset Bool) ×ˢ words n).image (fun p ↦ p.1 :: p.2)

variable {x y z : Word} {m n i j k : ℕ}

@[simp] theorem mem_words : x ∈ words n ↔ x.length = n := by
  induction n generalizing x with
  | zero => simp [words]
  | succ n ih =>
    cases x with
    | nil => simp [words]
    | cons b x =>
      cases b <;> simp [words, ih]

theorem words_nonempty (n : ℕ) : (words n).Nonempty :=
  ⟨replicate n false, by simp⟩

@[simp] theorem card_words (n : ℕ) : (words n).card = 2^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words, card_image_of_injective, card_product, ih, pow_succ]
    · simp [Nat.mul_comm]
    · rintro ⟨a,b⟩ ⟨c,d⟩
      simp

def U (n : ℕ) : Law Word := Law.uniform (words n) (words_nonempty n)

@[simp] theorem mem_U : x ∈ (U n).supp ↔ x.length = n := by simp [U]
@[simp] theorem supp_U (n : ℕ) : (U n).supp = words n := by ext; simp

theorem mass_U (x : Word) (n : ℕ) :
    (U n).mass x = if x.length = n then (2:ℝ)⁻¹ ^ n else 0 := by
  simp [U, Law.mass_uniform, inv_pow]

theorem E_U (n : ℕ) (f : Word → ℝ) :
    (U n).E f = (2:ℝ)⁻¹ ^ n * ∑ x ∈ words n, f x := by
  simp [U, Law.E_uniform, inv_pow]

@[simp] theorem E_zero (f : Word → ℝ) : (U 0).E f = f [] := by simp [E_U, words]

theorem E_succ (n : ℕ) (f : Word → ℝ) :
    (U (n+1)).E f =
      ((U n).E (fun x ↦ f (false :: x)) + (U n).E (fun x ↦ f (true :: x))) / 2 := by
  rw [E_U, words, sum_image]
  · rw [sum_product]
    simp [E_U, pow_succ]
    ring
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _
    simp

theorem U_append (m n : ℕ) :
    ((U m).prod (U n)).map (fun p ↦ p.1 ++ p.2) = U (m+n) := by
  unfold U
  rw [Law.uniform_prod]
  apply Law.map_uniform_of_bij
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x,y⟩ h
    simp only [mem_coe, Finset.mem_product, mem_words] at h ⊢
    simp [h.1, h.2]
  · rintro ⟨x,y⟩ h ⟨a,b⟩ g e
    simp only [mem_coe, Finset.mem_product, mem_words] at h g
    exact Prod.ext (append_inj_left e (h.1.trans g.1.symm)) (append_inj_right e (h.1.trans g.1.symm))
  · intro x hx
    simp only [mem_coe, mem_words] at hx
    exact ⟨(x.take m, x.drop m), by simp [hx], take_append_drop _ _⟩

theorem E_append (m n : ℕ) (f : Word → ℝ) :
    (U (m+n)).E f = (U m).E fun a ↦ (U n).E fun b ↦ f (a ++ b) := by
  rw [← U_append]
  rfl

theorem E_split (h : i ≤ n) (f : Word → ℝ) :
    (U n).E f = (U i).E fun a ↦ (U (n-i)).E fun b ↦ f (a ++ b) := by
  conv_lhs => rw [← Nat.add_sub_of_le h, E_append]

theorem E_split_three (h : i + k ≤ n) (f : Word → ℝ) :
    (U n).E f = (U i).E fun a ↦ (U k).E fun w ↦
      (U (n-(i+k))).E fun b ↦ f (a ++ w ++ b) := by
  rw [E_split h, E_append]

theorem E_point_weight (h : z.length = k) (f : Word → ℝ) :
    (U k).E (fun w ↦ f w * ((2:ℝ)^k * ind (w = z))) = f z := by
  have hz : z ∈ (U k).supp := mem_U.mpr h
  rw [Law.sum_E, sum_eq_single_of_mem z hz]
  · rw [mass_U, ite_eq_left h, ind_of_true rfl, inv_pow]
    have ha : (2:ℝ)^k ≠ 0 := by positivity
    rw [mul_one, mul_left_comm, inv_mul_cancel₀ ha, mul_one]
  · intro a _ ne
    simp [ne]

/-- A window of `k` letters immediately after cut `i`, shortened at the right boundary. -/
def win (x : Word) (i k : ℕ) := (x.drop i).take k

@[simp] theorem len_win (x : Word) (i k : ℕ) :
    (win x i k).length = min k (x.length - i) := by simp [win]

theorem win_eq (a w b : Word) (ha : a.length = i) (hw : w.length = k) :
    win (a ++ w ++ b) i k = w := by
  subst i k
  rw [win, append_assoc, drop_left, take_left]

theorem win_before (h : i + k ≤ x.length) (z : Word) :
    win (x ++ z) i k = win x i k := by
  rw [win, win, drop_append_of_le_length (by omega), take_append_of_le_length]
  simp; omega

theorem win_after (h : x.length ≤ i) (z : Word) :
    win (x ++ z) i k = win z (i - x.length) k := by
  rw [win, drop_append, drop_eq_nil_of_le h, nil_append]
  rfl

/-- Splice out the `k` letters after a cut and insert a word, possibly of a different length. -/
def splice (x : Word) (i k : ℕ) (w : Word) :=
  x.take i ++ w ++ x.drop (i+k)

theorem splice_eq (a u b w : Word) (ha : a.length = i) (hu : u.length = k) :
    splice (a ++ u ++ b) i k w = a ++ w ++ b := by
  subst i k
  rw [splice, ← length_append, drop_left, append_assoc a u b, take_left]

theorem splice_win (x : Word) (i k : ℕ) : splice x i k (win x i k) = x := by
  rw [splice, win, ← take_add, take_append_drop]

theorem E_window (h : i + k ≤ n) (f : Word → ℝ) :
    (U n).E (fun x ↦ f (win x i k)) = (U k).E f := by
  rw [E_split_three h]
  conv_rhs => rw [← (U i).E_const ((U k).E f)]
  apply Law.E_congr
  intro a ha
  apply Law.E_congr
  intro w hw
  simp only [win_eq _ _ _ (mem_U.mp ha) (mem_U.mp hw), Law.E_const]

theorem E_splice (h : i + k ≤ n) (w : Word) (f : Word → ℝ) :
    (U n).E (fun x ↦ f (splice x i k w)) =
      (U i).E (fun a ↦ (U (n-(i+k))).E fun b ↦ f (a ++ w ++ b)) := by
  rw [E_split_three h]
  apply Law.E_congr
  intro a ha
  conv_rhs => rw [← (U k).E_const ((U (n-(i+k))).E _)]
  apply Law.E_congr
  intro u hu
  simp only [splice_eq _ _ _ _ (mem_U.mp ha) (mem_U.mp hu)]

theorem E_resample (h : i + k ≤ n) (f : Word → ℝ) :
    (U n).E (fun x ↦ (U k).E fun w ↦ f (splice x i k w)) = (U n).E f := by
  rw [Law.comm]
  simp only [E_splice h]
  rw [Law.comm, ← E_split_three h]

/-- Joint law of two independent fair words. -/
def pair (m n : ℕ) := (U m).prod (U n)

@[simp] theorem mem_pair {p : Word × Word} :
    p ∈ (pair m n).supp ↔ p.1.length = m ∧ p.2.length = n := by simp [pair]

theorem E_pair (m n : ℕ) (f : Word × Word → ℝ) :
    (pair m n).E f = (U m).E (fun a ↦ (U n).E fun b ↦ f (a,b)) := rfl

/-- Mean score against a fixed word. -/
def fresh (k : ℕ) (v : Word) := (U k).E (fun w ↦ L w v)

/-- Mean of the score for independent fair words. -/
def M (m n : ℕ) := (pair m n).E (fun p ↦ L p.1 p.2)

/-- Variance of LCS length for two independent uniform length-`n` binary words. -/
def variance (n : ℕ) := (pair n n).var (fun p ↦ L p.1 p.2)

theorem variance_nonneg (n : ℕ) : 0 ≤ variance n := Law.var_nonneg _ _

theorem M_comm (m n : ℕ) : M m n = M n m := by
  rw [M, M, E_pair, E_pair, Law.comm]
  simp only [L_comm]

theorem E_fresh (m n : ℕ) : (U n).E (fresh m) = M m n := by
  unfold M fresh
  rw [E_pair, Law.comm]

theorem M_nonneg (m n : ℕ) : 0 ≤ M m n :=
  Law.E_nonneg _ fun _ ↦ L_nonneg _ _

theorem M_le_left (m n : ℕ) : M m n ≤ m := by
  apply Law.E_le_const
  intro p hp
  simpa only [(mem_pair.mp hp).1] using L_le_left p.1 p.2

theorem M_le_right (m n : ℕ) : M m n ≤ n := by rw [M_comm]; exact M_le_left ..

theorem M_super (m n k l : ℕ) : M m n + M k l ≤ M (m+k) (n+l) := by
  simp only [M, E_pair, E_append]
  conv_rhs => arg 2; ext a; rw [Law.comm]
  refine le_trans ?_ ((U m).E_mono (fun a ↦ (U n).E_mono (fun b ↦
    (U k).E_mono (fun u ↦ (U l).E_mono (fun v ↦ L_append a u b v)))))
  simp only [Law.E_add, Law.E_const]
  rfl

end Waterman
