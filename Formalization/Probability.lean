module

public import Formalization.Waterman
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Waterman's theorem in Mathlib probability notation

The two finite expectation functionals agree with integration over
independent products of Bernoulli(1/2) bits. This gives a statement on
the canonical bit space and one for independent random words on any
probability space.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset
namespace Waterman

abbrev Bits (n : ℕ) := Fin n → Bool

/-- A fair coin, with true and false each of mass 1/2. -/
abbrev coinMeasure : Measure Bool := bernoulliMeasure true false ⟨1/2, by constructor <;> norm_num⟩

/-- The product of n independent fair coins. -/
abbrev fairWord (n : ℕ) : Measure (Bits n) := Measure.pi fun _ ↦ coinMeasure

theorem coinMeasure_mass (a : Bool) : coinMeasure.real {a} = 1/2 := by
  classical
  unfold coinMeasure
  rw [bernoulliMeasure_real_apply _ (measurableSet_singleton a)]
  cases a <;> norm_num

theorem fairWord_mass {n : ℕ} (x : Bits n) : (fairWord n).real {x} = (2:ℝ)⁻¹ ^ n := by
  rw [fairWord,measureReal_def,Measure.pi_singleton,ENNReal.toReal_prod]
  simp only [← measureReal_def,coinMeasure_mass,one_div,prod_const,card_univ,Fintype.card_fin]

theorem integral_word (n : ℕ) (f : Word → ℝ) :
    ∫ x, f (List.ofFn x) ∂fairWord n = (U n).E f := by
  have law : (Law.uniform (univ : Finset (Bits n)) univ_nonempty).map List.ofFn = U n := by
    apply Law.map_uniform_of_bij
    refine ⟨fun x _ ↦ mem_words.mpr (List.length_ofFn),List.ofFn_injective.injOn,?_⟩
    intro y hy
    have hl := mem_words.mp hy
    subst n
    exact ⟨y.get,mem_univ _,List.ofFn_get y⟩
  rw [← law,Law.E_map,Law.E_uniform,integral_fintype .of_finite]
  simp [fairWord_mass,inv_pow,mul_sum]

/-- The random score on two bit vectors, using the ordinary common-subsequence length. -/
def vectorScore {n : ℕ} (z : Bits n × Bits n) : ℝ :=
  lcs (List.ofFn z.1) (List.ofFn z.2)

theorem integral_score (n : ℕ) (f : ℝ → ℝ) :
    ∫ z, f (vectorScore z) ∂(fairWord n).prod (fairWord n) =
      (pair n n).E (fun p ↦ f (L p.1 p.2)) := by
  rw [integral_prod _ .of_finite,E_pair]
  refine Eq.trans ?_ (integral_word n (fun x ↦ (U n).E fun y ↦ f (L x y)))
  exact integral_congr_ae (Filter.Eventually.of_forall
    fun x ↦ integral_word n (fun y ↦ f (L (List.ofFn x) y)))

theorem variance_eq_mathlib (n : ℕ) :
    variance n = ProbabilityTheory.variance vectorScore ((fairWord n).prod (fairWord n)) := by
  rw [variance_eq_integral (measurable_of_finite _).aemeasurable]
  have he := integral_score n (fun t ↦ t)
  rw [he]
  exact (integral_score n (fun t ↦ (t - (pair n n).E (fun p ↦ L p.1 p.2))^2)).symm

/-- The canonical product-space version. -/
theorem waterman_mathlib :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      let V := ProbabilityTheory.variance vectorScore ((fairWord n).prod (fairWord n))
      c * n ≤ V ∧ V ≤ (n : ℝ) / 4 := by
  simpa only [variance_eq_mathlib] using waterman

/-- The bounds hold with the same constants on every probability space. -/
theorem waterman_independent :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X Y : Ω → Bits n}, HasLaw X (fairWord n) P → HasLaw Y (fairWord n) P →
        IndepFun X Y P →
        let V := ProbabilityTheory.variance
          (fun ω ↦ (lcs (List.ofFn (X ω)) (List.ofFn (Y ω)) : ℝ)) P
        c * n ≤ V ∧ V ≤ (n : ℝ) / 4 := by
  obtain ⟨c, hc, n₀, h⟩ := waterman_mathlib
  refine ⟨c, hc, n₀, ?_⟩
  intro n hn Ω _ P _ X Y hX hY hind
  have hp := hind.hasLaw_prod hX hY
  have hh := h n hn
  dsimp only at hh
  rw [← hp.map_eq, variance_map (measurable_of_finite _).aemeasurable hp.aemeasurable] at hh
  exact hh

end Waterman
