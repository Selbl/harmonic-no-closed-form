/-
  Run with `lake env lean proofs/Axioms.lean` (from the repository root) after `lake build`.
  Prints the axioms each main theorem depends on. Expected for every line:
    [propext, Classical.choice, Quot.sound]
  (Lean's three standard axioms; no `sorryAx`, no extra axioms.)
-/
import NoRational
import Theorem1
import TheoremA
import HarmonicArctan
import TheoremC

#print axioms harmonic_not_rational_function
#print axioms HarmonicLE.harmonic_no_LE_closed_form
#print axioms HarmonicLE.TheoremA.harmonic_not_LE_with_finite_parts
#print axioms HarmonicArctan.formula_eq_harmonic
#print axioms HarmonicArctan.formula_eq_sum
#print axioms TheoremC.theoremC
#print axioms TheoremC.no_sawtooth
#print axioms TheoremC.no_sawtooth_formula
