import Lake
open Lake DSL

package «harmonic-no-closed-form»

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

/-- All proof files. They live in `proofs/` and import each other by bare name
    (e.g. `import Skeleton`), so each one is listed as a root. -/
@[default_target]
lean_lib HarmonicNoClosedForm where
  srcDir := "proofs"
  roots := #[`Harmonic, `NoRational, `LEFormula, `Skeleton, `DigammaLimit, `Hardy, `DA,
    `Holder, `Theorem1, `TheoremA, `HarmonicArctan, `TheoremC, `TheoremD,
    `TheoremECore, `TheoremE1, `TheoremAPlus, `TheoremDLinear, `IntegerTerm, `RexpDA]
