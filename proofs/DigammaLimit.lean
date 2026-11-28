/-
  Phase 4a of the Lean plan: hypothesis F4a of `Skeleton.lean`,

      ψ(x+1) − log x → 0   as x → ∞,

  for ψ = `HarmonicLE.psi`, the real part of Mathlib's `Complex.digamma` on the reals.

  Proof (the same idea Mathlib uses for `Real.deriv_Gamma_nat`, but for real x):
    1. On (0, ∞), ψ is the derivative of L = log ∘ Γ.
    2. L is convex on (0, ∞) (Bohr–Mollerup) and L(x+1) = L(x) + log x.
    3. Convexity: slope on [x, x+1] ≤ L'(x+1) ≤ slope on [x+1, x+2], i.e.
           log x ≤ ψ(x+1) ≤ log(x+1)        for x > 0.
    4. So 0 ≤ ψ(x+1) − log x ≤ log((x+1)/x) ≤ 1/x → 0.
-/
import Skeleton
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Complex.RealDeriv

namespace HarmonicLE

open Filter Topology Set

lemma not_neg_nat_complex {y : ℝ} (hy : 0 < y) : ∀ m : ℕ, (y : ℂ) ≠ -(m : ℂ) := by
  intro m h
  have h' := congrArg Complex.re h
  simp at h'
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

lemma not_neg_nat_real {y : ℝ} (hy : 0 < y) : ∀ m : ℕ, y ≠ -(m : ℝ) := by
  intro m h
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

lemma differentiableAt_logGamma {y : ℝ} (hy : 0 < y) : DifferentiableAt ℝ (Real.log ∘ Real.Gamma) y :=
  (Real.differentiableAt_Gamma (not_neg_nat_real hy)).log (Real.Gamma_pos_of_pos hy).ne'

lemma logGamma_add_one {x : ℝ} (hx : 0 < x) : (Real.log ∘ Real.Gamma) (x + 1) = (Real.log ∘ Real.Gamma) x + Real.log x := by
  simp only [Function.comp_apply, Real.Gamma_add_one hx.ne',
    Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne', add_comm]

/-- Step 1: on (0, ∞), ψ is the derivative of log Γ. -/
lemma psi_eq_deriv_logGamma {y : ℝ} (hy : 0 < y) : psi y = deriv (Real.log ∘ Real.Gamma) y := by
  have hd : DifferentiableAt ℂ Complex.Gamma (y : ℂ) :=
    Complex.differentiableAt_Gamma _ (not_neg_nat_complex hy)
  -- Γ on the reals is the real part of the complex Γ, so its derivative is the real part too.
  have hR : HasDerivAt Real.Gamma (deriv Complex.Gamma (y : ℂ)).re y :=
    hd.hasDerivAt.real_of_complex
  have hpos : 0 < Real.Gamma y := Real.Gamma_pos_of_pos hy
  rw [Function.comp_def, deriv.log hR.differentiableAt hpos.ne', hR.deriv]
  unfold psi
  rw [Complex.digamma_def, logDeriv_apply, Complex.Gamma_ofReal, Complex.div_ofReal_re]

/-- Step 3, lower bound: log x ≤ ψ(x+1). -/
lemma log_le_psi_add_one {x : ℝ} (hx : 0 < x) : Real.log x ≤ psi (x + 1) := by
  rw [psi_eq_deriv_logGamma (by linarith)]
  refine (le_of_eq ?_).trans <| Real.convexOn_log_Gamma.slope_le_deriv (mem_Ioi.mpr hx)
    (mem_Ioi.mpr (by linarith : (0 : ℝ) < x + 1)) (by linarith)
    (differentiableAt_logGamma (by linarith))
  rw [slope_def_field, show x + 1 - x = (1 : ℝ) by ring, div_one, logGamma_add_one hx,
    add_sub_cancel_left]

/-- Step 3, upper bound: ψ(x+1) ≤ log(x+1). -/
lemma psi_add_one_le_log {x : ℝ} (hx : 0 < x) : psi (x + 1) ≤ Real.log (x + 1) := by
  rw [psi_eq_deriv_logGamma (by linarith)]
  refine (Real.convexOn_log_Gamma.deriv_le_slope (mem_Ioi.mpr (by linarith : (0 : ℝ) < x + 1))
    (mem_Ioi.mpr (by linarith : (0 : ℝ) < x + 1 + 1)) (by linarith)
    (differentiableAt_logGamma (by linarith))).trans (le_of_eq ?_)
  rw [slope_def_field, show x + 1 + 1 - (x + 1) = (1 : ℝ) by ring, div_one,
    logGamma_add_one (by linarith : (0 : ℝ) < x + 1), add_sub_cancel_left]

/-- **F4a holds**: ψ(x+1) − log x → 0 as x → ∞. -/
theorem F4a_holds : F4a := by
  unfold F4a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    linarith [log_le_psi_add_one hx]
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have h1 := psi_add_one_le_log hx
    have h2 : Real.log (x + 1) - Real.log x ≤ x⁻¹ := by
      rw [← Real.log_div (by linarith) hx.ne']
      have h3 := Real.log_le_sub_one_of_pos (by positivity : 0 < (x + 1) / x)
      have h4 : (x + 1) / x - 1 = x⁻¹ := by rw [add_div, div_self hx.ne']; ring
      linarith
    linarith

end HarmonicLE

#print axioms HarmonicLE.F4a_holds
