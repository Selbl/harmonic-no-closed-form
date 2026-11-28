/-
  Phase 6 of the Lean plan: assemble Theorem 1 with no hypotheses.

  Skeleton.lean proves `harmonic_no_LE_closed_form_of` from four named facts.
  Each fact is proved in its own file:
    F1  (Hardy)   `F1_holds`  — Hardy.lean
    F3  (DA)      `F3_holds`  — DA.lean          (imports Hardy)
    F4a (ψ ~ log) `F4a_holds` — DigammaLimit.lean
    F4b (Hölder)  `F4b_holds` — Holder.lean
  Plugging them in proves `Theorem1Statement` from LEFormula.lean, with no `sorry`.
-/
import DA
import DigammaLimit
import Holder

namespace HarmonicLE

open Formula

/-- **Theorem 1.** No exp-log-root formula that is defined on a half-line
    equals the harmonic number H_n at every large integer n.
    (Same statement as `Theorem1Statement` in LEFormula.lean, now proved.) -/
theorem harmonic_no_LE_closed_form' (e : Formula) (hdef : e.DefinedNearTop) :
    ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → e.eval (n : ℝ) = some (harmonic n : ℝ) :=
  harmonic_no_LE_closed_form_of F1_holds F3_holds F4a_holds F4b_holds e hdef

/-- Theorem 1 in the exact form stated in LEFormula.lean (`Theorem1Statement`). -/
theorem harmonic_no_LE_closed_form : Theorem1Statement :=
  fun e hdef => harmonic_no_LE_closed_form' e hdef

end HarmonicLE

#print axioms HarmonicLE.harmonic_no_LE_closed_form'
#print axioms HarmonicLE.harmonic_no_LE_closed_form
