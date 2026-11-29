# The harmonic numbers have no exp–log closed form

**Author:** Stefan Elbl Droguett

> **Status of the paper:** the PDF is AI generated and is waiting for human review. Some references and remarks are still marked for checking. The Lean proofs below are complete and can be checked by anyone.

Let H_n = 1 + 1/2 + ⋯ + 1/n. This repository contains

- the paper [`paper/harmonic_closed_form.pdf`](paper/harmonic_closed_form.pdf) (LaTeX source: [`paper/harmonic_closed_form.tex`](paper/harmonic_closed_form.tex)), and
- a Lean 4 + Mathlib formalization of its main results in [`proofs/`](proofs), with no `sorry` and only Lean's standard axioms.

## Layout

| Path | Contents |
|---|---|
| [`paper/`](paper) | The preprint: PDF and LaTeX source. |
| [`proofs/`](proofs) | All Lean proof files, plus `Axioms.lean`, which prints the axioms of the main theorems. Modules keep their short names (`proofs/Skeleton.lean` is `import Skeleton`). |
| `lakefile.lean`, `lake-manifest.json`, `lean-toolchain` | Lean build setup (pinned Lean and Mathlib versions). Lake needs these at the top level. |

## What is proved in Lean

Theorem numbers refer to the paper. The Lean file names follow an earlier numbering: `TheoremA`, `TheoremC`, `TheoremD` and `TheoremE*` are Theorems 4.1, 7.2, 6.1 and 7.5.

| Result | Lean name | File |
|---|---|---|
| **Theorem 1.1.** No function built from x and real constants with +, −, ×, ÷, real m-th roots, exp and log, and defined on a half-line, equals H_n at every large integer n. | `HarmonicLE.harmonic_no_LE_closed_form` (statement: `HarmonicLE.Theorem1Statement`) | `proofs/Theorem1.lean` |
| **Theorem 4.1.** The same holds even if the formula may use extra sub-formulas whose values along the integers are eventually finitely many (signs, binary digits, comparisons, digit-reading trig tricks). | `HarmonicLE.TheoremA.harmonic_not_LE_with_finite_parts` | `proofs/TheoremA.lean` |
| **Remark 4.3.** Theorem 4.1 still holds with LE functions of n (e.g. cos(πn)·eⁿ) in the holes, and it holds for n! in place of H_n. | `HarmonicLE.TheoremAPlus.harmonic_not_LE_with_LE_parts`, `factorial_not_LE_with_finite_parts`, `factorial_not_LE_with_LE_parts` | `proofs/TheoremAPlus.lean` |
| **Theorem 5.1 (sharpness).** Allowing arctan(tan x) at large arguments gives an explicit 205-symbol formula equal to H_n for every n ≥ 1. | `HarmonicArctan.formula_eq_harmonic`, `HarmonicArctan.formula_eq_sum` | `proofs/HarmonicArctan.lean` |
| **Theorem 7.2.** A real formula num/den in x and log g₁(x), …, log g_r(x), where num, den and the g_i are built from x and real constants with +, −, ×, exp, sin and cos (log applied only to log-free expressions), cannot equal the sawtooth x − round(x) on more than 2^s consecutive teeth. Here s is the number of distinct vectors of zero orders of the g_i at the jump points. So no such formula is a general sawtooth gadget. An abstract form allows any entire A/B in place of num/den. | `TheoremC.no_sawtooth_formula`, `TheoremC.no_sawtooth`, `TheoremC.theoremC` | `proofs/TheoremC.lean` |
| **Theorem 6.1 (spread angles).** Peel off the outermost sin/cos of a formula: f(n) = E(n, sin a_j(n), cos a_j(n)), with E exp–log–root. If the cluster set of the angle vector mod 2π is not contained in the formula's bad set (a definable set of lower dimension), f(n) ≠ H_n infinitely often. **Corollary 6.3:** for every real c, no exp–log–root formula in n, cos(2ⁿc), sin(2ⁿc) equals H_n for all large n. *Conditional:* the two o-minimality facts for ℝ_{𝒢,exp} (O1 `Tame1`, O2 bad-set bound) are explicit hypotheses. | `HarmonicLE.TheoremD.theoremD`, `theoremD_finite`, `theoremD_dimH`, `harmonic_not_sin_two_pow` | `proofs/TheoremD.lean` |
| **Corollary 6.2(i), one linear angle.** For every real β, γ (e.g. sin n), no exp–log–root formula in n, cos(nβ+γ), sin(nβ+γ) equals H_n for all large n. *Conditional* on the same O1, O2 as Corollary 6.3. | `HarmonicLE.TheoremD.harmonic_not_sin_linear`, `harmonic_not_sin_nat` | `proofs/TheoremDLinear.lean` |
| **Proposition 5.5.** The 159-symbol integer term: with u = 2^(n²)+n, G = (2^u+1)^u mod 2^(u(n+1)) and F = ⌊2^(n(n²+u))/G⌋+1, F = n! and H_n = (⌊FG/2^(un+n²)⌋ mod 2^(n²))/F for every n ≥ 1. | `IntegerTerm.F_eq_factorial`, `IntegerTerm.harmonic_eq_term` | `proofs/IntegerTerm.lean` |
| **Theorem 7.5 (any nesting depth).** A real formula with r logarithms follows at most 2^r different analytic pieces, so it is never a sawtooth. Core (Steps 1–4, the mirror-path 2-torsion count) on an abstract path system whose fields are the analytic inputs; the log-depth-one case with bound 2^r is unconditional. | `TheoremE.PathSystem.theoremE`, `TheoremE.ShiftSystem.theoremE`, `TheoremE1.theoremE1`, `TheoremE1.no_sawtooth_E1` | `proofs/TheoremECore.lean`, `proofs/TheoremE1.lean` |
| **Proposition C.1 and Lemma C.2 (strong branch lemma).** Every unary ℝ_exp-definable function is differentially algebraic near +∞, so it equals H_n for only finitely many n. Step 5 of the proof (a nonsingular witness curve gives an algebraic differential equation, via implicit differentiation and a transcendence degree bound) is proved outright. *Conditional:* Steps 1–4 (Wilkie's model completeness, definable choice, the witness-curve choice) are hypothesis (W) `RexpFacts`, and the lemma also uses the o-minimality of ℝ_{𝒢,exp} as hypothesis (T) `TameH`. | `HarmonicLE.RexpDA.isDA_of_witness`, `rexp_isDA`, `strong_branch` | `proofs/RexpDA.lean` |
| **Proposition 3.2.** No rational function P(n)/Q(n) equals H_n for all n ≥ 1. | `harmonic_not_rational_function` | `proofs/NoRational.lean` |
| H_n = A(n)/n! with A(n) = n·A(n−1) + (n−1)!, and A(n) is the Stirling number [n+1, 2]. | `Hfrac_eq`, `A_eq_stirling`, `Hfrac_stirling` | `proofs/Harmonic.lean` (plain Lean, no Mathlib) |

### How the proof of Theorem 1.1 is split up

| File | Contents |
|---|---|
| `proofs/LEFormula.lean` | Syntax of exp–log–root formulas (`Formula`), their partial evaluation (`Formula.eval : ℝ → Option ℝ`), "defined on a half-line" (`DefinedNearTop`), and the statement `Theorem1Statement`. |
| `proofs/Skeleton.lean` | Theorem 1.1 from four named facts F1, F3, F4a, F4b (shift argument, zeros at integers ⇒ identity on a half-line, periodic + limit ⇒ constant). ψ is the real part of Mathlib's `Complex.digamma`. |
| `proofs/Hardy.lean` | F1: exp–log–root functions lie in a Hardy field (eventual sign), proved by induction on formulas. |
| `proofs/DA.lean` | F3: every exp–log–root function is differentially algebraic (transcendence degree argument). |
| `proofs/DigammaLimit.lean` | F4a: ψ(x+1) − log x → 0. |
| `proofs/Holder.lean` | F4b: Hölder's theorem, ψ is not differentially algebraic. |
| `proofs/Theorem1.lean` | Plugs F1, F3, F4a, F4b into the skeleton. |

The statement to read and check is `Theorem1Statement` at the end of `proofs/LEFormula.lean`: it is short and uses only the definitions in that file and Mathlib's `harmonic`.

## Checking the proofs on your machine

You need [elan](https://github.com/leanprover/elan) (the Lean version manager) and git. The right Lean version (4.36.0, pinned in `lean-toolchain`) and Mathlib commit (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, pinned in `lakefile.lean` and `lake-manifest.json`) are installed automatically.

```bash
git clone https://github.com/Selbl/harmonic-no-closed-form
cd harmonic-no-closed-form

# 1. Download precompiled Mathlib (saves hours of compiling; a few GB)
lake exe cache get

# 2. Check every proof file
lake build

# 3. Print the axioms the main theorems use
lake env lean proofs/Axioms.lean
```

Step 2 should end with `Build completed successfully` and no errors. You will see some warnings (deprecated lemma names, unused section variables, and a suggestion to use Lean's new module system). They are style warnings and do not affect the proofs. Some files also print their own `#print axioms` output while building.

Step 3 should print, for each of the sixteen main theorems,

```
'…' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are Lean's three standard axioms. If any proof used `sorry`, `sorryAx` would appear in this list.

If `lake exe cache get` fails (for example behind a firewall), `lake build` still works but compiles the needed part of Mathlib from source, which takes a long time (roughly an hour or more on 4 cores).

## License

Apache 2.0, see [LICENSE](LICENSE).
