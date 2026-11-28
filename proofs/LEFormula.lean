/-
  Phase 1 of the Lean plan: the *statement* of Theorem 1.

  Theorem 1 (informal). No function built from x and real constants using
  +, ·, −, 1/·, exp, log and real m-th roots agrees with H_n at every large integer n.

  This file fixes
    * `Formula`        — the syntax of exp-log-root ("LE") formulas in one variable x,
    * `Formula.eval`   — their real values, as a *partial* function (`Option ℝ`):
                         log needs a positive argument, 1/u needs u ≠ 0, even roots need u ≥ 0,
    * `DefinedNearTop` — "defined at every real x ≥ a, for some a",
  and states Theorem 1 with `sorry`. Phases 2–6 replace the `sorry`.

  Design choices (for review):
    1. Any real number may appear as a constant (the widest choice; the proof doesn't care).
    2. Subtraction, division and powers are abbreviations, so the induction in Phase 5
       has only 9 cases.
    3. Real m-th roots are a primitive, including odd roots of negative numbers
       (root 3 (−8) = −2). `exp (log u / m)` would only cover u > 0. In Phase 5 a root
       reduces to ±exp(log|u|/m) once u has an eventual sign, so it costs one extra case.
    4. The hypothesis asks for f to be defined on a whole half-line [a, ∞), as in the note.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Harmonic.Defs

namespace HarmonicLE

/-- Exp-log-root formulas in one real variable `x`. -/
inductive Formula : Type
  | var : Formula                          -- x
  | const : ℝ → Formula                    -- any real constant c
  | add : Formula → Formula → Formula      -- u + v
  | mul : Formula → Formula → Formula      -- u · v
  | neg : Formula → Formula                -- −u
  | inv : Formula → Formula                -- 1/u        (needs u ≠ 0)
  | exp : Formula → Formula                -- exp u
  | log : Formula → Formula                -- log u      (needs u > 0)
  | root : ℕ → Formula → Formula           -- u^(1/m)    (m ≥ 1; needs u ≥ 0 if m is even)

namespace Formula

/-- u − v -/
def sub (a b : Formula) : Formula := add a (neg b)
/-- u / v -/
def div (a b : Formula) : Formula := mul a (inv b)
/-- u ^ n for a natural number n -/
def pow : Formula → ℕ → Formula
  | _, 0 => const 1
  | a, n + 1 => mul (pow a n) a

/-- The real m-th root of u, when it exists: u^(1/m) for u ≥ 0, −(−u)^(1/m) for u < 0 and m odd. -/
noncomputable def realRoot (m : ℕ) (u : ℝ) : Option ℝ :=
  if m = 0 then none
  else if 0 ≤ u then some (u ^ ((m : ℝ)⁻¹))
  else if m % 2 = 1 then some (-((-u) ^ ((m : ℝ)⁻¹)))
  else none

/-- The value of a formula at the real number x, or `none` where it is undefined. -/
noncomputable def eval : Formula → ℝ → Option ℝ
  | var, x => some x
  | const c, _ => some c
  | add a b, x => (eval a x).bind fun u => (eval b x).map fun v => u + v
  | mul a b, x => (eval a x).bind fun u => (eval b x).map fun v => u * v
  | neg a, x => (eval a x).map fun u => -u
  | inv a, x => (eval a x).bind fun u => if u = 0 then none else some u⁻¹
  | exp a, x => (eval a x).map Real.exp
  | log a, x => (eval a x).bind fun u => if 0 < u then some (Real.log u) else none
  | root m a, x => (eval a x).bind (realRoot m)

/-- The formula is defined at every point of `s`. -/
def DefinedOn (e : Formula) (s : Set ℝ) : Prop := ∀ x ∈ s, (e.eval x).isSome

/-- The formula is defined on a half-line [a, ∞). -/
def DefinedNearTop (e : Formula) : Prop := ∃ a : ℝ, e.DefinedOn (Set.Ici a)

/-! Sanity checks of the semantics. -/

example : (log var).eval 1 = some 0 := by simp [eval]
example : (log var).eval (-1) = none := by norm_num [eval]
example : (inv var).eval 0 = none := by simp [eval]
example : (root 2 (const (-1))).eval 0 = none := by norm_num [eval, realRoot]
example : (root 3 (const (-1))).eval 0 = some (-1) := by norm_num [eval, realRoot]
example : (sub (exp var) (const 1)).eval 0 = some 0 := by simp [sub, eval]
example : (log var).DefinedNearTop :=
  ⟨1, fun x hx => by
    have : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx
    simp [eval, this]⟩

end Formula

open Formula

/-- **Statement of Theorem 1.** No exp-log-root formula that is defined on a half-line
    equals the harmonic number H_n at every large integer n.
    (Only the statement lives here; it is proved as `harmonic_no_LE_closed_form` in Theorem1.lean.) -/
def Theorem1Statement : Prop :=
  ∀ (e : Formula), e.DefinedNearTop →
    ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → e.eval (n : ℝ) = some (harmonic n : ℝ)

end HarmonicLE
