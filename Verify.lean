import Formalization

/-! Inspect the theorem statements and their transitive axiom dependencies. -/

#check Waterman.waterman_lower
#check Waterman.waterman
#check Waterman.waterman_independent

#print axioms Waterman.cut_estimate
#print axioms Waterman.waterman_lower
#print axioms Waterman.waterman_upper
#print axioms Waterman.waterman
#print axioms Waterman.waterman_mathlib
#print axioms Waterman.waterman_independent
