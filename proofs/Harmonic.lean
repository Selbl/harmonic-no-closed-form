/-
  Lord Stoat's recurrence for harmonic numbers, formalized in plain Lean 4 (no Mathlib).

  Idea: write H(n) = A(n) / n!. Since H(n) = H(n-1) + 1/n,
      A(n) / n! = A(n-1) / (n-1)! + 1/n   ⟹   A(n) = n * A(n-1) + (n-1)!
  We prove:
    1. Adding the fractions 1/1 + 1/2 + ... + 1/n with plain (unreduced) fraction
       addition gives exactly the fraction A(n) / n!.
    2. A(n) is the unsigned Stirling number of the first kind [n+1, 2],
       i.e. H(n) = [n+1, 2] / n!.
-/

/-- Factorial (core Lean has no `Nat.factorial`; that lives in Mathlib). -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- The numerator sequence: A(n) = n * A(n-1) + (n-1)!, with A(0) = 0. -/
def A : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) * A n + fact n

/-- H(n) as an unreduced fraction (numerator, denominator), built by literally
    adding 1/(n+1) each step:  a/b + 1/(n+1) = (a*(n+1) + b) / (b*(n+1)). -/
def Hfrac : Nat → Nat × Nat
  | 0 => (0, 1)
  | n + 1 =>
    let (a, b) := Hfrac n
    (a * (n + 1) + b, b * (n + 1))

/-- **Theorem 1.** The harmonic sum, as a fraction, is exactly A(n) / n!. -/
theorem Hfrac_eq (n : Nat) : Hfrac n = (A n, fact n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Hfrac, ih, A, fact, Prod.mk.injEq]
    constructor <;> simp only [Nat.mul_comm]

/-- Unsigned Stirling numbers of the first kind:
    c(n, k) = number of permutations of n elements with exactly k cycles.
    c(n+1, k+1) = n * c(n, k+1) + c(n, k). -/
def stirling1 : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => n * stirling1 n (k + 1) + stirling1 n k

/-- Permutations of n+1 elements forming a single cycle: there are n! of them. -/
theorem stirling1_one (n : Nat) : stirling1 (n + 1) 1 = fact n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (n + 1) * stirling1 (n + 1) 1 + stirling1 (n + 1) 0 = fact (n + 1)
    have h0 : stirling1 (n + 1) 0 = 0 := rfl
    rw [ih, h0, Nat.add_zero]
    rfl

/-- **Theorem 2.** A(n) = [n+1, 2], so H(n) = [n+1, 2] / n!. -/
theorem A_eq_stirling (n : Nat) : A n = stirling1 (n + 1) 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (n + 1) * A n + fact n = (n + 1) * stirling1 (n + 1) 2 + stirling1 (n + 1) 1
    rw [ih, stirling1_one]

/-- **Corollary.** H(n) = [n+1, 2] / n! as fractions. -/
theorem Hfrac_stirling (n : Nat) : Hfrac n = (stirling1 (n + 1) 2, fact n) := by
  rw [Hfrac_eq, A_eq_stirling]

-- Sanity checks, verified by computation: H(4) = 50/24 = 25/12, H(10) = 10628640/3628800.
example : Hfrac 4 = (50, 24) := by decide
example : A 10 = 10628640 := by native_decide
example : (List.range 8).map (fun n => A (n + 1)) = [1, 3, 11, 50, 274, 1764, 13068, 109584] := by
  native_decide
