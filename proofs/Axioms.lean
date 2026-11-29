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
import TheoremD
import TheoremECore
import TheoremE1
import TheoremAPlus
import TheoremDLinear
import IntegerTerm
import RexpDA

#print axioms harmonic_not_rational_function
#print axioms HarmonicLE.harmonic_no_LE_closed_form
#print axioms HarmonicLE.TheoremA.harmonic_not_LE_with_finite_parts
#print axioms HarmonicArctan.formula_eq_harmonic
#print axioms HarmonicArctan.formula_eq_sum
#print axioms TheoremC.theoremC
#print axioms TheoremC.no_sawtooth
#print axioms TheoremC.no_sawtooth_formula
#print axioms HarmonicLE.TheoremD.theoremD
#print axioms HarmonicLE.TheoremD.theoremD_finite
#print axioms HarmonicLE.TheoremD.theoremD_dimH
#print axioms HarmonicLE.TheoremD.harmonic_not_sin_two_pow
#print axioms TheoremE.ShiftSystem.theoremE
#print axioms TheoremE.PathSystem.theoremE
#print axioms TheoremE1.theoremE1
#print axioms TheoremE1.no_sawtooth_E1
#print axioms HarmonicLE.TheoremAPlus.harmonic_not_LE_with_LE_parts
#print axioms HarmonicLE.TheoremAPlus.factorial_not_LE_with_LE_parts
#print axioms HarmonicLE.TheoremAPlus.factorial_not_LE_with_finite_parts
#print axioms HarmonicLE.TheoremD.harmonic_not_sin_linear
#print axioms HarmonicLE.TheoremD.harmonic_not_sin_nat
#print axioms IntegerTerm.F_eq_factorial
#print axioms IntegerTerm.harmonic_eq_term
#print axioms HarmonicLE.RexpDA.isDA_of_witness
#print axioms HarmonicLE.RexpDA.rexp_isDA
#print axioms HarmonicLE.RexpDA.strong_branch
