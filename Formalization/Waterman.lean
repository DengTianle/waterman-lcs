module

public import Formalization.Lower
public import Formalization.Upper

/-!
# Waterman's conjecture for independent fair binary words

The lower estimate holds for all sufficiently large lengths. The upper
estimate holds at every length, including zero.
-/

public section
open Filter
namespace Waterman

/-- Linear variance of the LCS of two independent, uniformly random
length-n binary words, with the constant 1/4 in the upper bound. -/
theorem waterman :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      c * n ≤ variance n ∧ variance n ≤ (n : ℝ) / 4 := by
  obtain ⟨c, hc, h⟩ := waterman_lower
  obtain ⟨n₀, h₀⟩ := eventually_atTop.mp h
  exact ⟨c, hc, n₀, fun n hn ↦ ⟨h₀ n hn, waterman_upper n⟩⟩

end Waterman
