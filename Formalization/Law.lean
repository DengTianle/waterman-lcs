module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
public import Mathlib.Data.Finset.Union
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Finite probability laws

The space of all words is infinite, but every experiment below has finite range.
Using laws as expectation functionals keeps independent composition and deterministic
pushforwards simple. `Law.sum_E` connects the functional to its point masses.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace Waterman

variable {α β γ : Type}

def ind (p : Prop) : ℝ := if p then 1 else 0

@[simp] theorem ind_of_true {p : Prop} (h : p) : ind p = 1 := ite_eq_left h
@[simp] theorem ind_of_false {p : Prop} (h : ¬p) : ind p = 0 := ite_eq_right h
theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> simp
theorem ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split <;> simp
theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · simp [hp, h hp]
  · rw [ind_of_false hp]
    exact ind_nonneg _
theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases h : p <;> simp [h]
theorem ind_not (p : Prop) : ind (¬p) = 1 - ind p := by
  by_cases h : p <;> simp [h]

/-- An expectation realized by finitely many nonnegative weights of sum one. -/
@[ext] structure Law (α : Type) where
  E : (α → ℝ) → ℝ
  norm : E (fun _ ↦ 1) = 1
  finite : ∃ (s : Finset α) (w : α → ℝ), (∀ x ∈ s, 0 ≤ w x) ∧
    ∀ f, E f = ∑ x ∈ s, w x * f x

namespace Law

variable (μ : Law α) (ν : Law β) {f g : α → ℝ}

def P (p : α → Prop) : ℝ := μ.E fun x ↦ ind (p x)
def mass (x : α) : ℝ := μ.P (· = x)

theorem E_nonneg (hf : ∀ x, 0 ≤ f x) : 0 ≤ μ.E f := by
  obtain ⟨s, w, hw, h⟩ := μ.finite
  rw [h]
  exact sum_nonneg fun x hx ↦ mul_nonneg (hw x hx) (hf x)

theorem mass_nonneg (x : α) : 0 ≤ μ.mass x := μ.E_nonneg fun _ ↦ ind_nonneg _

private theorem mass_rep {s : Finset α} {w : α → ℝ}
    (hw : ∀ f, μ.E f = ∑ x ∈ s, w x * f x) (x : α) :
    μ.mass x = if x ∈ s then w x else 0 := by
  simp [mass, P, hw, ind, mul_ite]

theorem supp_exists : ∃ s : Finset α, ∀ x, x ∈ s ↔ 0 < μ.mass x := by
  obtain ⟨s, w, _, hw⟩ := μ.finite
  refine ⟨s.filter (fun x ↦ 0 < μ.mass x), fun x ↦ ?_⟩
  rw [mem_filter, μ.mass_rep hw]
  split <;> simp_all

def supp : Finset α := μ.supp_exists.choose

theorem mem_supp {x : α} : x ∈ μ.supp ↔ 0 < μ.mass x :=
  μ.supp_exists.choose_spec x

theorem mass_eq_zero {x : α} (h : x ∉ μ.supp) : μ.mass x = 0 :=
  le_antisymm (not_lt.mp (mt μ.mem_supp.mpr h)) (μ.mass_nonneg x)

theorem sum_E (f : α → ℝ) : μ.E f = ∑ x ∈ μ.supp, μ.mass x * f x := by
  obtain ⟨s, w, _, hw⟩ := μ.finite
  rw [hw]
  have hs : μ.supp ⊆ s := by
    intro x hx
    rw [mem_supp, μ.mass_rep hw] at hx
    split at hx <;> simp_all
  rw [sum_subset hs fun x _ hx ↦ by simp [μ.mass_eq_zero hx]]
  exact sum_congr rfl fun x hx ↦ by rw [μ.mass_rep hw, ite_eq_left hx]

theorem sum_E_of_subset {s : Finset α} (h : μ.supp ⊆ s) (f : α → ℝ) :
    μ.E f = ∑ x ∈ s, μ.mass x * f x := by
  rw [μ.sum_E]
  exact sum_subset h fun x _ hx ↦ by simp [μ.mass_eq_zero hx]

@[simp] theorem total : ∑ x ∈ μ.supp, μ.mass x = 1 := by
  simpa using (μ.sum_E (fun _ ↦ 1)).symm.trans μ.norm

theorem supp_nonempty : μ.supp.Nonempty := by
  by_contra! h
  have := μ.total
  simp_all

theorem E_congr (h : ∀ x ∈ μ.supp, f x = g x) : μ.E f = μ.E g := by
  rw [μ.sum_E, μ.sum_E]
  exact sum_congr rfl fun x hx ↦ by rw [h x hx]

theorem E_le (h : ∀ x ∈ μ.supp, f x ≤ g x) : μ.E f ≤ μ.E g := by
  rw [μ.sum_E, μ.sum_E]
  exact sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (h x hx) (μ.mass_nonneg x)

theorem E_mono (h : ∀ x, f x ≤ g x) : μ.E f ≤ μ.E g :=
  μ.E_le fun x _ ↦ h x

@[simp] theorem E_const (c : ℝ) : μ.E (fun _ ↦ c) = c := by
  rw [μ.sum_E, ← sum_mul, μ.total, one_mul]

theorem E_le_const {c : ℝ} (h : ∀ x ∈ μ.supp, f x ≤ c) : μ.E f ≤ c :=
  (μ.E_le (g := fun _ ↦ c) h).trans_eq (μ.E_const c)

theorem const_le_E {c : ℝ} (h : ∀ x ∈ μ.supp, c ≤ f x) : c ≤ μ.E f :=
  (μ.E_const c).symm.trans_le (μ.E_le (f := fun _ ↦ c) h)

theorem E_add (f g : α → ℝ) : μ.E (fun x ↦ f x + g x) = μ.E f + μ.E g := by
  simp only [μ.sum_E, mul_add, sum_add_distrib]

theorem E_sub (f g : α → ℝ) : μ.E (fun x ↦ f x - g x) = μ.E f - μ.E g := by
  simp only [μ.sum_E, mul_sub, sum_sub_distrib]

theorem E_neg (f : α → ℝ) : μ.E (fun x ↦ -f x) = -μ.E f := by
  simp only [μ.sum_E, mul_neg, sum_neg_distrib]

theorem E_mul (c : ℝ) (f : α → ℝ) : μ.E (fun x ↦ f x * c) = μ.E f * c := by
  simp only [μ.sum_E, sum_mul, mul_assoc]

theorem mul_E (c : ℝ) (f : α → ℝ) : μ.E (fun x ↦ c * f x) = c * μ.E f := by
  simp only [μ.sum_E, mul_sum, mul_left_comm c]

theorem E_div (c : ℝ) (f : α → ℝ) : μ.E (fun x ↦ f x / c) = μ.E f / c := by
  simp only [div_eq_mul_inv, μ.E_mul]

theorem E_sum (s : Finset β) (f : α → β → ℝ) :
    μ.E (fun x ↦ ∑ y ∈ s, f x y) = ∑ y ∈ s, μ.E fun x ↦ f x y := by
  simp only [μ.sum_E, mul_sum]
  exact sum_comm

theorem comm (f : α → β → ℝ) :
    μ.E (fun x ↦ ν.E (fun y ↦ f x y)) = ν.E (fun y ↦ μ.E (fun x ↦ f x y)) := by
  simp only [ν.sum_E, μ.E_sum, μ.mul_E]

theorem E_abs (f : α → ℝ) : |μ.E f| ≤ μ.E fun x ↦ |f x| := by
  rw [abs_le, neg_le]
  exact ⟨by rw [← μ.E_neg]; exact μ.E_mono fun _ ↦ neg_le_abs _,
    μ.E_mono fun _ ↦ le_abs_self _⟩

theorem E_sq (f : α → ℝ) : 0 ≤ μ.E (fun x ↦ f x ^ 2) :=
  μ.E_nonneg fun _ ↦ sq_nonneg _

theorem cauchy (f g : α → ℝ) :
    μ.E (fun x ↦ f x * g x) ^ 2 ≤ μ.E (fun x ↦ f x ^ 2) * μ.E (fun x ↦ g x ^ 2) := by
  let a := μ.E (fun x ↦ f x ^ 2)
  let b := μ.E (fun x ↦ f x * g x)
  let c := μ.E (fun x ↦ g x ^ 2)
  have key (u v : ℝ) : 0 ≤ u^2 * a - 2*u*v * b + v^2 * c := by
    have h := μ.E_sq fun x ↦ u*f x - v*g x
    simp only [show ∀ x, (u*f x - v*g x)^2 =
      u^2*(f x)^2 - 2*u*v*(f x*g x) + v^2*(g x)^2 from fun x ↦ by ring,
      μ.E_add, μ.E_sub, μ.mul_E] at h
    exact h
  change b^2 ≤ a * c
  rcases (μ.E_sq f).eq_or_lt with h|h
  · change 0 = a at h
    have r := key (c + 1) b
    have hc : 0 ≤ c := μ.E_sq g
    rw [← h] at *
    nlinarith [mul_nonneg hc (sq_nonneg b)]
  · apply le_of_mul_le_mul_left _ (show 0 < a from h)
    nlinarith [key b a]

theorem sq_E_le (f : α → ℝ) : μ.E f ^ 2 ≤ μ.E (fun x ↦ f x ^ 2) := by
  simpa using μ.cauchy f (fun _ ↦ 1)

def var (f : α → ℝ) := μ.E fun x ↦ (f x - μ.E f)^2

theorem var_nonneg (f : α → ℝ) : 0 ≤ μ.var f := μ.E_sq _

theorem var_eq (f : α → ℝ) : μ.var f = μ.E (fun x ↦ f x ^ 2) - μ.E f ^ 2 := by
  unfold var
  simp only [sub_sq, μ.E_add, μ.E_sub, μ.E_mul, μ.mul_E, μ.E_const]
  ring

theorem P_nonneg (p : α → Prop) : 0 ≤ μ.P p := μ.E_nonneg fun _ ↦ ind_nonneg _
theorem P_le_one (p : α → Prop) : μ.P p ≤ 1 := μ.E_le_const fun _ _ ↦ ind_le_one _
theorem P_le {p q : α → Prop} (h : ∀ x ∈ μ.supp, p x → q x) : μ.P p ≤ μ.P q :=
  μ.E_le fun x hx ↦ ind_mono (h x hx)

theorem P_not (p : α → Prop) : μ.P (fun x ↦ ¬p x) = 1 - μ.P p := by
  simp only [P, ind_not, μ.E_sub, μ.E_const]

theorem union_bound {p : α → Prop} (s : Finset β) (q : β → α → Prop)
    (h : ∀ x ∈ μ.supp, p x → ∃ i ∈ s, q i x) :
    μ.P p ≤ ∑ i ∈ s, μ.P (q i) := by
  unfold P
  rw [← μ.E_sum]
  apply μ.E_le
  intro x hx
  by_cases hp : p x
  · obtain ⟨i, hi, hq⟩ := h x hx hp
    exact (ind_mono (fun _ ↦ hq)).trans
      (single_le_sum (f := fun j ↦ ind (q j x)) (fun j _ ↦ ind_nonneg _) hi)
  · rw [ind_of_false hp]
    exact sum_nonneg fun _ _ ↦ ind_nonneg _

theorem markov {p : α → Prop} {t : ℝ} (h : ∀ x ∈ μ.supp, 0 ≤ f x)
    (hp : ∀ x ∈ μ.supp, p x → t ≤ f x) : t * μ.P p ≤ μ.E f := by
  unfold P
  rw [← μ.mul_E]
  apply μ.E_le
  intro x hx
  by_cases e : p x
  · simpa [e] using hp x hx e
  · simpa [e] using h x hx

theorem E_pos_iff (hf : ∀ x ∈ μ.supp, 0 ≤ f x) :
    0 < μ.E f ↔ ∃ x ∈ μ.supp, 0 < f x := by
  rw [μ.sum_E, sum_pos_iff_of_nonneg (fun x hx ↦ mul_nonneg (μ.mass_nonneg x) (hf x hx))]
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  exact mul_pos_iff_of_pos_left (μ.mem_supp.mp hx)

theorem P_pos_iff (p : α → Prop) : 0 < μ.P p ↔ ∃ x ∈ μ.supp, p x := by
  unfold P
  rw [μ.E_pos_iff (fun _ _ ↦ ind_nonneg _)]
  apply exists_congr
  intro x
  by_cases h : p x <;> simp [h]

theorem ext_mass {μ μ' : Law α} (h : ∀ a, μ.mass a = μ'.mass a) : μ = μ' := by
  have eq : μ.supp = μ'.supp := by ext; simp [mem_supp, h]
  ext f
  rw [μ.sum_E, μ'.sum_E, eq]
  simp only [h]

def point (a : α) : Law α where
  E f := f a
  norm := rfl
  finite := ⟨{a}, fun _ ↦ 1, by simp, by simp⟩

@[simp] theorem E_point (a : α) (f : α → ℝ) : (point a).E f = f a := rfl

@[simp] theorem mem_point {a b : α} : b ∈ (point a).supp ↔ b = a := by
  rw [mem_supp, mass, P, E_point]
  by_cases h : a = b
  · simp [h]
  · simp [h, Ne.symm h]

def bind (k : α → Law β) : Law β where
  E g := μ.E fun x ↦ (k x).E g
  norm := by simp
  finite := by
    let s := μ.supp.biUnion (fun x ↦ (k x).supp)
    refine ⟨s, fun y ↦ μ.E (fun x ↦ (k x).mass y), fun y _ ↦
      μ.E_nonneg (fun x ↦ (k x).mass_nonneg y), fun g ↦ ?_⟩
    simp only [← μ.E_mul, ← μ.E_sum]
    apply μ.E_congr
    intro x hx
    exact (k x).sum_E_of_subset (subset_biUnion_of_mem (fun x ↦ (k x).supp) hx) _

def map (k : α → β) := μ.bind (fun x ↦ point (k x))

def prod := μ.bind (fun x ↦ ν.map (fun y ↦ (x, y)))

@[simp] theorem E_bind (k : α → Law β) (g : β → ℝ) :
    (μ.bind k).E g = μ.E fun x ↦ (k x).E g := rfl

@[simp] theorem E_map (k : α → β) (g : β → ℝ) :
    (μ.map k).E g = μ.E fun x ↦ g (k x) := rfl

@[simp] theorem E_prod (f : α × β → ℝ) :
    (μ.prod ν).E f = μ.E fun x ↦ ν.E fun y ↦ f (x,y) := rfl

theorem mass_bind (k : α → Law β) (y : β) :
    (μ.bind k).mass y = μ.E fun x ↦ (k x).mass y := rfl

theorem mass_map (k : α → β) (y : β) :
    (μ.map k).mass y = μ.P fun x ↦ k x = y := rfl

@[simp] theorem mass_prod (a : α) (b : β) :
    (μ.prod ν).mass (a,b) = μ.mass a * ν.mass b := by
  simp only [mass, P, E_prod, Prod.mk.injEq, ind_and, ν.mul_E, μ.E_mul]

@[simp] theorem mem_bind {k : α → Law β} {y : β} :
    y ∈ (μ.bind k).supp ↔ ∃ x ∈ μ.supp, y ∈ (k x).supp := by
  rw [mem_supp, mass_bind, μ.E_pos_iff (fun x _ ↦ (k x).mass_nonneg y)]
  simp only [mem_supp]

@[simp] theorem mem_map {k : α → β} {y : β} :
    y ∈ (μ.map k).supp ↔ ∃ x ∈ μ.supp, k x = y := by
  rw [mem_supp, mass_map, P_pos_iff]

@[simp] theorem mem_prod {z : α × β} :
    z ∈ (μ.prod ν).supp ↔ z.1 ∈ μ.supp ∧ z.2 ∈ ν.supp := by
  rcases z with ⟨x,y⟩
  simp [prod]

@[simp] theorem map_id : μ.map id = μ := by ext; rfl
@[simp] theorem map_map (f : α → β) (g : β → γ) :
    (μ.map f).map g = μ.map (fun x ↦ g (f x)) := by ext; rfl

theorem map_congr {f g : α → β} (h : ∀ x ∈ μ.supp, f x = g x) :
    μ.map f = μ.map g := by
  ext F
  exact μ.E_congr fun x hx ↦ congrArg F (h x hx)

def uniform (s : Finset α) (hs : s.Nonempty) : Law α where
  E f := (s.card : ℝ)⁻¹ * ∑ x ∈ s, f x
  norm := by
    have h : (0 : ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr hs)
    simp [h.ne']
  finite := ⟨s, fun _ ↦ (s.card : ℝ)⁻¹, fun _ _ ↦ by positivity, fun f ↦ by rw [mul_sum]⟩

theorem E_uniform (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) :
    (uniform s hs).E f = (s.card : ℝ)⁻¹ * ∑ x ∈ s, f x := rfl

theorem mass_uniform (s : Finset α) (hs : s.Nonempty) (x : α) :
    (uniform s hs).mass x = if x ∈ s then (s.card : ℝ)⁻¹ else 0 := by
  simp [mass, P, E_uniform, ind, mul_ite]

@[simp] theorem mem_uniform {s : Finset α} {hs : s.Nonempty} {x : α} :
    x ∈ (uniform s hs).supp ↔ x ∈ s := by
  rw [mem_supp, mass_uniform]
  have h : (0 : ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  split <;> simp_all

theorem uniform_prod {s : Finset α} {hs : s.Nonempty} {t : Finset β} {ht : t.Nonempty} :
    (uniform s hs).prod (uniform t ht) = uniform (s ×ˢ t) (hs.product ht) := by
  apply ext_mass
  rintro ⟨x,y⟩
  simp only [mass_prod, mass_uniform, card_product, mem_product]
  split_ifs <;> simp_all [mul_comm]

theorem map_uniform_of_bij {s : Finset α} {hs : s.Nonempty} {t : Finset β} {ht : t.Nonempty}
    (f : α → β) (h : Set.BijOn f s t) : (uniform s hs).map f = uniform t ht := by
  ext g
  rw [E_map, E_uniform, E_uniform, card_nbij f h.1 h.2.1 h.2.2]
  congr 1
  exact sum_nbij f h.1 h.2.1 h.2.2 (by intros; rfl)

end Law
end Waterman
