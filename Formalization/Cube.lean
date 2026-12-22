module

public import Formalization.Concentration

/-!
# Variance on a fair bit cube

Split a function in the first coordinate into its average and signed
half-difference. This is the one-coordinate Walsh transform. Its
parallelogram identity lets us prove the factor-two improvement for
complement-invariant functions by induction on the dimension.
-/

@[expose] public section
noncomputable section
open Real
namespace Waterman.Cube

abbrev Obs := Word → ℝ
def flip (x : Word) := x.map Bool.not
def side (f : Obs) (a : Bool) : Obs := fun x ↦ f (a :: x)
def avg (f g : Obs) : Obs := fun x ↦ (f x + g x) / 2
def diff (f g : Obs) : Obs := fun x ↦ (f x - g x) / 2
def low (f : Obs) := avg (side f false) (side f true)
def high (f : Obs) := diff (side f false) (side f true)
def normSq (n : ℕ) (f : Obs) := (U n).E fun x ↦ (f x)^2

/-- One quarter of the sum of the mean square one-bit changes. -/
def energy : ℕ → Obs → ℝ
  | 0, _ => 0
  | n+1, f => (energy n (side f false) + energy n (side f true))/2 + normSq n (high f)

variable {n : ℕ} {f : Obs}

theorem norm_split (n : ℕ) (f g : Obs) :
    normSq n (avg f g) + normSq n (diff f g) = (normSq n f + normSq n g)/2 := by
  unfold normSq
  rw [← Law.E_add,← Law.E_add,← Law.E_div]
  apply Law.E_congr
  intro x _
  unfold avg diff
  ring

theorem energy_split (n : ℕ) (f g : Obs) :
    energy n (avg f g) + energy n (diff f g) = (energy n f + energy n g)/2 := by
  induction n generalizing f g with
  | zero => simp [energy]
  | succ n ih =>
    have ha : high (avg f g) = avg (high f) (high g) := by
      funext x; simp only [high,avg,side,diff]; ring
    have hd : high (diff f g) = diff (high f) (high g) := by
      funext x; simp only [high,diff,side]; ring
    have h (a : Bool) : energy n (side (avg f g) a) + energy n (side (diff f g) a) =
        (energy n (side f a) + energy n (side g a))/2 := ih _ _
    simp only [energy,ha,hd]
    linarith only [h false,h true,norm_split n (high f) (high g)]

theorem energy_succ (n : ℕ) (f : Obs) :
    energy (n+1) f = energy n (low f) + energy n (high f) + normSq n (high f) := by
  rw [energy,low,high,energy_split]

theorem var_succ (n : ℕ) (f : Obs) :
    (U (n+1)).var f = (U n).var (low f) + normSq n (high f) := by
  have he : (U (n+1)).E f = (U n).E (low f) := by
    rw [E_succ]
    unfold low avg side; rw [Law.E_div,Law.E_add]
  rw [Law.var_eq,he,Law.var_eq,E_succ]
  have hn : normSq n (low f) + normSq n (high f) =
      (normSq n (side f false)+normSq n (side f true))/2 := norm_split .. 
  change (normSq n (side f false)+normSq n (side f true))/2 - _ = normSq n (low f) - _ + _
  linarith only [hn]

theorem energy_nonneg (n : ℕ) (f : Obs) : 0 ≤ energy n f := by
  induction n generalizing f with
  | zero => exact le_rfl
  | succ n ih =>
    rw [energy_succ]
    exact add_nonneg (add_nonneg (ih _) (ih _)) (Law.E_sq ..)

theorem var_le_energy (n : ℕ) (f : Obs) : (U n).var f ≤ energy n f := by
  induction n generalizing f with
  | zero => simp [Law.var_eq,energy]
  | succ n ih =>
    rw [var_succ,energy_succ]
    exact add_le_add_left (le_add_of_le_of_nonneg (ih _) (energy_nonneg ..)) _

theorem E_flip (n : ℕ) (f : Obs) : (U n).E (fun x ↦ f (flip x)) = (U n).E f := by
  induction n generalizing f with
  | zero => simp [flip]
  | succ n ih =>
    rw [E_succ,E_succ]
    change ((U n).E (fun x ↦ side f true (flip x)) + (U n).E (fun x ↦ side f false (flip x)))/2 = _
    rw [ih,ih,add_comm]
    rfl

theorem twice_var_le (n : ℕ) (f : Obs) (h : ∀ x, f (flip x) = f x) :
    2*(U n).var f ≤ energy n f := by
  induction n generalizing f with
  | zero => simp [Law.var_eq,energy]
  | succ n ih =>
    have ht (x : Word) : side f true (flip x) = side f false x := h (false::x)
    have hf (x : Word) : side f false (flip x) = side f true x := h (true::x)
    have hl (x : Word) : low f (flip x) = low f x := by
      simp only [low,avg,ht,hf,add_comm]
    have hh (x : Word) : high f (flip x) = -high f x := by
      simp only [high,diff,ht,hf]; ring
    have he := E_flip n (high f)
    simp only [hh,Law.E_neg] at he
    have h₀ : (U n).E (high f) = 0 := by linarith
    have hb := var_le_energy n (high f)
    rw [Law.var_eq,h₀,zero_pow (by decide),sub_zero] at hb
    change normSq n (high f) ≤ _ at hb
    rw [var_succ,energy_succ]
    linarith only [hb,ih _ hl]

theorem energy_bound (h : BitLip n f) : energy n f ≤ n/4 := by
  induction n generalizing f with
  | zero => simp [energy]
  | succ n ih =>
    have hn : normSq n (high f) ≤ 1/4 := by
      apply Law.E_le_const
      intro x hx
      have ht (v w : Bool) : side f v x ≤ side f w x + 1 :=
        h [] x v w (by simp [mem_U.mp hx,Nat.add_comm])
      unfold high diff
      nlinarith [ht true false,ht false true]
    rw [energy,Nat.cast_succ]
    have hb (a : Bool) : energy n (side f a) ≤ n/4 := ih (h.cons a)
    linarith only [hn,hb true,hb false]

end Waterman.Cube
