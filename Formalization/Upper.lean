module

public import Formalization.Cube

/-!
# The upper bound n/4

View the two words as a single uniform word cut in half. Complementing
both halves preserves the score, by mapping common subsequences, and
replacing a single letter changes the length by at most one.
-/

@[expose] public section
noncomputable section
open List
namespace Waterman
open Cube

@[simp] theorem flip_flip (x : Word) : flip (flip x) = x := by
  simp [Cube.flip,Function.comp_def]

theorem le_flip (x y : Word) : lcs x y ≤ lcs (flip x) (flip y) := by
  obtain ⟨z,hx,hy,hz⟩ := lcs_spec x y
  simpa only [length_map,hz,Cube.flip] using le_lcs (hx.map Bool.not) (hy.map Bool.not)

theorem L_flip (x y : Word) : L (flip x) (flip y) = L x y := by
  have h := le_flip (flip x) (flip y)
  rw [flip_flip,flip_flip] at h
  exact congrArg Nat.cast (le_antisymm h (le_flip x y))

def halves (n : ℕ) (x : Word) := L (x.take n) (x.drop n)

theorem halves_flip (n : ℕ) (x : Word) : halves n (flip x) = halves n x := by
  unfold halves Cube.flip
  rw [← map_take,← map_drop]
  exact L_flip ..

theorem halves_lip (n : ℕ) : BitLip (n+n) (halves n) := by
  intro a b v w _
  unfold halves
  by_cases h : a.length < n
  · have he (t : Bool) : (a ++ [t] ++ b).take n =
        a ++ [t] ++ b.take (n-(a.length+1)) := by
      rw [take_append,take_of_length_le (by simp; omega),length_append,length_singleton]
    have hd (t : Bool) : (a ++ [t] ++ b).drop n = b.drop (n-(a.length+1)) := by
      rw [drop_append,drop_eq_nil_of_le (by simp; omega),nil_append,length_append,length_singleton]
    rw [he,he,hd,hd]
    simpa using L_replace a [v] [w] (b.take (n-(a.length+1))) (b.drop (n-(a.length+1)))
  · have ht : n ≤ a.length := le_of_not_gt h
    rw [append_assoc,append_assoc,take_append_of_le_length ht,take_append_of_le_length ht,
      drop_append_of_le_length ht,drop_append_of_le_length ht,L_comm,L_comm (a.take n)]
    simpa using L_replace (a.drop n) [v] [w] b (a.take n)

theorem E_halves (n : ℕ) (F : ℝ → ℝ) :
    (U (n+n)).E (fun x ↦ F (halves n x)) = (pair n n).E (fun p ↦ F (L p.1 p.2)) := by
  rw [E_append,E_pair]
  apply Law.E_congr
  intro a ha
  apply Law.E_congr
  intro b _
  rw [halves,← mem_U.mp ha,take_left,drop_left]

theorem waterman_upper (n : ℕ) : variance n ≤ (n:ℝ)/4 := by
  have h := (twice_var_le _ _ (halves_flip n)).trans (energy_bound (halves_lip n))
  rw [Law.var_eq,E_halves n (fun x ↦ x^2),E_halves n (fun x ↦ x),Nat.cast_add] at h
  rw [variance,Law.var_eq]
  linarith

end Waterman
