# The harmonic numbers have no exp–log closed form

**Author:** Stefan Elbl Droguett

> **Status of the paper:** the PDF is AI generated and is waiting for human review. Some references and remarks are still marked for checking. The Lean proofs below are complete and can be checked by anyone.

Let H_n = 1 + 1/2 + ⋯ + 1/n. This repository contains

- the paper [`harmonic_closed_form.pdf`](harmonic_closed_form.pdf) (LaTeX source: [`harmonic_closed_form.tex`](harmonic_closed_form.tex)), and
- a Lean 4 + Mathlib formalization of its main results, with no `sorry` and only Lean's standard axioms.

## What is proved in Lean

| Result | Lean name | File |
|---|---|---|
| **Theorem 1.** No function built from x and real constants with +, −, ×, ÷, real m-th roots, exp and log, and defined on a half-line, equals H_n at every large integer n. | `HarmonicLE.harmonic_no_LE_closed_form` (statement: `HarmonicLE.Theorem1Statement`) | `Theorem1.lean` |
| **Theorem A′.** The same holds even if the formula may use extra sub-formulas whose values along the integers are eventually finitely many (signs, binary digits, comparisons, digit-reading trig tricks). | `HarmonicLE.TheoremA.harmonic_not_LE_with_finite_parts` | `TheoremA.lean` |
| **Sharpness.** Allowing arctan(tan x) at large arguments gives an explicit 205-symbol formula equal to H_n for every n ≥ 1. | `HarmonicArctan.formula_eq_harmonic`, `HarmonicArctan.formula_eq_sum` | `HarmonicArctan.lean` |
| **Theorem C.** A real formula num/den in x and log g₁(x), …, log g_r(x), where num, den and the g_i are built from x and real constants with +, −, ×, exp, sin and cos (log applied only to log-free expressions), cannot equal the sawtooth x − round(x) on more than 2^s consecutive teeth. Here s is the number of distinct vectors of zero orders of the g_i at the jump points. So no such formula is a general sawtooth gadget. An abstract form allows any entire A/B in place of num/den. | `TheoremC.no_sawtooth_formula`, `TheoremC.no_sawtooth`, `TheoremC.theoremC` | `TheoremC.lean` |
| No rational function P(n)/Q(n) equals H_n for all n ≥ 1. | `harmonic_not_rational_function` | `NoRational.lean` |
| H_n = A(n)/n! with A(n) = n·A(n−1) + (n−1)!, and A(n) is the Stirling number [n+1, 2]. | `Hfrac_eq`, `A_eq_stirling`, `Hfrac_stirling` | `Harmonic.lean` (plain Lean, no Mathlib) |

### How the proof of Theorem 1 is split up

| File | Contents |
|---|---|
| `LEFormula.lean` | Syntax of exp–log–root formulas (`Formula`), their partial evaluation (`Formula.eval : ℝ → Option ℝ`), "defined on a half-line" (`DefinedNearTop`), and the statement `Theorem1Statement`. |
| `Skeleton.lean` | Theorem 1 from four named facts F1, F3, F4a, F4b (shift argument, zeros at integers ⇒ identity on a half-line, periodic + limit ⇒ constant). ψ is the real part of Mathlib's `Complex.digamma`. |
| `Hardy.lean` | F1: exp–log–root functions lie in a Hardy field (eventual sign), proved by induction on formulas. |
| `DA.lean` | F3: every exp–log–root function is differentially algebraic (transcendence degree argument). |
| `DigammaLimit.lean` | F4a: ψ(x+1) − log x → 0. |
| `Holder.lean` | F4b: Hölder's theorem, ψ is not differentially algebraic. |
| `Theorem1.lean` | Plugs F1, F3, F4a, F4b into the skeleton. |

The statement to read and check is `Theorem1Statement` at the end of `LEFormula.lean`: it is short and uses only the definitions in that file and Mathlib's `harmonic`.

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
lake env lean Axioms.lean
```

Step 2 should end with `Build completed successfully` and no errors. You will see some warnings (deprecated lemma names, unused section variables, and a suggestion to use Lean's new module system). They are style warnings and do not affect the proofs. Some files also print their own `#print axioms` output while building.

Step 3 should print, for each of the eight main theorems,

```
'…' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are Lean's three standard axioms. If any proof used `sorry`, `sorryAx` would appear in this list.

If `lake exe cache get` fails (for example behind a firewall), `lake build` still works but compiles the needed part of Mathlib from source, which takes a long time (roughly an hour or more on 4 cores).

## License

Apache 2.0, see [LICENSE](LICENSE).
