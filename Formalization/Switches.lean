module

public import Formalization.Concentration
public import Formalization.Segments

/-!
# Switches adjacent to a cut

We work with physical coordinates on both axes of the alignment grid.
At an ordinary cut there are enough changes of bit in each sufficiently
long adjacent interval, in both directions.
-/

@[expose] public section
noncomputable section
open Real Filter List
namespace Waterman

def gapN (i j : ℕ) := i-j+(j-i)

theorem gapN_comm (i j : ℕ) : gapN i j = gapN j i := Nat.add_comm ..
theorem gapN_triangle (i j l : ℕ) : gapN i l ≤ gapN i j + gapN j l := by unfold gapN; omega

def flips : Word → ℕ
  | [] => 0
  | [_] => 0
  | a::b::x => (if a = b then 0 else 1) + flips (b::x)

variable {x y : Word} {a b : Bool} {s i j h k n : ℕ}

theorem flips_cons (a : Bool) (x : Word) : flips x ≤ flips (a::x) ∧ flips (a::x) ≤ flips x + 1 := by
  cases x with
  | nil => simp [flips]
  | cons b x => rw [flips]; split <;> omega

theorem flips_lip (u w : Word) (a b : Bool) :
    flips (u ++ [a] ++ w) ≤ flips (u ++ [b] ++ w) + 2 := by
  induction u with
  | nil =>
    simp only [nil_append,singleton_append]
    have := flips_cons a w
    have := flips_cons b w
    omega
  | cons c u ih =>
    cases u with
    | nil =>
      simp only [cons_append,nil_append,singleton_append]
      have := flips_cons a w
      have := flips_cons b w
      have := flips_cons c (a::w)
      have := flips_cons c (b::w)
      omega
    | cons d u =>
      simp only [cons_append] at ih ⊢
      rw [flips,flips]
      omega

theorem flips_subG (n : ℕ) : SubG (U n) (fun x ↦ (flips x:ℝ)) (n*2^2) :=
  BitLip.subG (d := 2) fun a b u v _ ↦ by exact_mod_cast flips_lip a b u v

theorem flips_mean (n : ℕ) :
    (U (n+1)).E (fun x ↦ (flips x:ℝ)) = n/2 := by
  induction n with
  | zero => simp [E_succ,flips]
  | succ n ih =>
    rw [E_succ,← Law.E_add]
    have he (x : Word) (hx : x ∈ (U (n+1)).supp) :
        (flips (false::x):ℝ) + flips (true::x) = 1 + 2*(flips x:ℝ) := by
      cases x with
      | nil => simp at hx
      | cons b x => cases b <;> rw [flips,flips] <;> norm_num <;> ring
    rw [Law.E_congr _ he,Law.E_add,Law.E_const,Law.mul_E,ih]
    push_cast
    ring

def Flat (h : ℕ) (x : Word) : Prop := 4 * flips x < h

theorem flat_tail (hh : 4 ≤ h) : (U h).P (Flat h) ≤ exp (-(1/128*h)) := by
  cases h with
  | zero => omega
  | succ n =>
    have hn : (4:ℝ) ≤ n+1 := by exact_mod_cast hh
    refine le_trans ((U (n+1)).P_le ?_)
      (((flips_subG _).lower (s := 1/8) (by norm_num) (↑(n+1:ℕ)/8)).trans ?_)
    · intro x _ hx
      have he : 4*(flips x:ℝ) < n+1 := by exact_mod_cast (show 4*flips x < n+1 from hx)
      rw [flips_mean]
      push_cast
      linarith
    · exact exp_le_exp.mpr (by linarith)

def BadAt (x : Word) (i h : ℕ) : Prop :=
  (i+h ≤ x.length ∧ Flat h (win x i h)) ∨
  (h ≤ i ∧ i ≤ x.length ∧ Flat h ((x.take i).reverse.take h))

def Ordinary (x : Word) (i s : ℕ) : Prop := ∀ h ≥ s, ¬BadAt x i h

theorem Ordinary.mono (ho : Ordinary x i s) (he : s ≤ k) : Ordinary x i k :=
  fun h hh ↦ ho h (he.trans hh)

theorem bad_length (hb : BadAt x i h) : h ≤ x.length := by
  rcases hb with ⟨h,_⟩|⟨h,h',_⟩ <;> omega

theorem Ordinary.right (ho : Ordinary x i s) (hh : s ≤ h) (he : i+h ≤ x.length) :
    h ≤ 4*flips (win x i h) := le_of_not_gt fun h' ↦ ho h hh (.inl ⟨he,h'⟩)

theorem Ordinary.left (ho : Ordinary x i s) (hh : s ≤ h) (he : h ≤ i) (hi : i ≤ x.length) :
    h ≤ 4*flips ((x.take i).reverse.take h) := le_of_not_gt fun h' ↦ ho h hh (.inr ⟨he,hi,h'⟩)

theorem U_reverse (n : ℕ) : (U n).map List.reverse = U n := by
  unfold U
  apply Law.map_uniform_of_bij
  refine ⟨fun x hx ↦ ?_,fun x _ y _ e ↦ by simpa using congrArg List.reverse e,?_⟩
  · simpa using hx
  · intro x hx
    exact ⟨x.reverse,by simpa using hx,reverse_reverse _⟩

theorem E_reverse_prefix (hi : i ≤ n) (hh : h ≤ i) (f : Word → ℝ) :
    (U n).E (fun x ↦ f ((x.take i).reverse.take h)) = (U h).E f := by
  have he : (U i).E (fun x ↦ f (x.take h)) = (U h).E f := by
    simpa [win] using E_window (show 0+h ≤ i by omega) f
  rw [← he,← U_reverse i,E_split hi,Law.E_map]
  apply Law.E_congr
  intro a ha
  simp only [take_left' (mem_U.mp ha),Law.E_const]

theorem bad_prob (n i : ℕ) (hh : 4 ≤ h) :
    (U n).P (fun x ↦ BadAt x i h) ≤ 2*exp (-(1/128*h)) := by
  let f := fun x : Word ↦ ind (Flat h x)
  have h₀ : (U h).E f ≤ exp (-(1/128*h)) := flat_tail hh
  let g := fun x : Word ↦ if i+h ≤ n then f (win x i h) else 0
  let l := fun x : Word ↦ if h ≤ i ∧ i ≤ n then f ((x.take i).reverse.take h) else 0
  have hg : (U n).E g ≤ exp (-(1/128*h)) := by
    by_cases he : i+h ≤ n
    · simpa only [g,ite_eq_left he,E_window he] using h₀
    · simp [g,he,(exp_pos _).le]
  have hl : (U n).E l ≤ exp (-(1/128*h)) := by
    by_cases he : h ≤ i ∧ i ≤ n
    · simpa only [l,ite_eq_left he,E_reverse_prefix he.2 he.1] using h₀
    · simp [l,he,(exp_pos _).le]
  rw [two_mul]
  refine le_trans ?_ (add_le_add hg hl)
  rw [← Law.E_add]
  apply Law.E_le
  intro x hx
  have h₁ : 0 ≤ g x := by unfold g f; split <;> [exact ind_nonneg _;exact le_rfl]
  have h₂ : 0 ≤ l x := by unfold l f; split <;> [exact ind_nonneg _;exact le_rfl]
  by_cases hb : BadAt x i h
  · rw [ind_of_true hb]
    rw [BadAt,mem_U.mp hx] at hb
    rcases hb with ⟨h₃,h₄⟩|⟨h₃,h₄,h₅⟩
    · exact le_add_of_le_of_nonneg (by simp [g,f,h₃,h₄]) h₂
    · exact le_add_of_nonneg_of_le h₁ (by simp [l,f,h₃,h₄,h₅])
  · rw [ind_of_false hb]
    exact add_nonneg h₁ h₂

end Waterman
