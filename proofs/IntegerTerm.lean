/-
  The exact integer term for H_n (Proposition "integer term" of the preprint).

  With u = 2^(n²) + n, G = (2^u + 1)^u mod 2^(u(n+1)) and F = ⌊2^(n(n²+u)) / G⌋ + 1:
      F = n!   and   H_n = (⌊F·G / 2^(un+n²)⌋ mod 2^(n²)) / F      (n ≥ 1).
  All operations are natural-number operations (`/` is floor division, `%` is remainder).

  Main theorems: `IntegerTerm.F_eq_factorial` and `IntegerTerm.harmonic_eq_term`.

  Proof. Write X = 2^u, m = 2^(n²) (so u = m + n), C = C(u, n) and d = (m+1)(m+2)⋯(m+n) = n!·C.
  Every binomial coefficient C(u, k) is < X, so G = Σ_{k≤n} C(u,k) X^k = C·X^n + (low part < X^n).
  Then n!·G > d·X^n > m^n·X^n = 2^(n(n²+u)), and (n!−1)·G < (n!−1)(C+1)·X^n ≤ m^n·X^n, which
  gives F = n!. Next F·G = d·X^n + n!·low with n!·low < n!·X^n, and d = n! + A(n)·m + m²·Q
  (`HarmonicArctan.descFact_digit`), so ⌊F·G/(X^n·m)⌋ = A(n) + m·Q, whose residue mod m is
  A(n) = n!·H_n.
-/
import HarmonicArctan

open Finset

namespace IntegerTerm

/-- u = 2^(n²) + n -/
def u (n : ℕ) : ℕ := 2 ^ (n ^ 2) + n

/-- G = (2^u + 1)^u mod 2^(u(n+1)) -/
def G (n : ℕ) : ℕ := (2 ^ u n + 1) ^ u n % 2 ^ (u n * (n + 1))

/-- F = ⌊2^(n(n²+u)) / G⌋ + 1 -/
def F (n : ℕ) : ℕ := 2 ^ (n * (n ^ 2 + u n)) / G n + 1

/-- The numerator ⌊F·G / 2^(un+n²)⌋ mod 2^(n²). -/
def num (n : ℕ) : ℕ := F n * G n / 2 ^ (u n * n + n ^ 2) % 2 ^ (n ^ 2)

/-! ### Base-X digits -/

/-- A base-X number with digits < X and j digits is < X^j. -/
lemma digits_lt (c : ℕ → ℕ) (X : ℕ) (hc : ∀ k, c k < X) (j : ℕ) :
    ∑ k ∈ range j, c k * X ^ k < X ^ j ∨ j = 0 := by
  induction j with
  | zero => right; rfl
  | succ j ih =>
    left
    rw [sum_range_succ, pow_succ]
    rcases ih with h | h
    · have := hc j
      nlinarith [Nat.mul_le_mul_right (X ^ j) (Nat.succ_le_of_lt this)]
    · subst h
      simpa using hc 0

lemma digits_le (c : ℕ → ℕ) (X : ℕ) (hc : ∀ k, c k < X) (j : ℕ) :
    ∑ k ∈ range j, c k * X ^ k < X ^ j := by
  rcases digits_lt c X hc j with h | h
  · exact h
  · subst h; simp

lemma choose_lt_two_pow (u k : ℕ) (hu : 1 ≤ u) : u.choose k < 2 ^ u := by
  rcases lt_or_ge u k with h | h
  · rw [Nat.choose_eq_zero_of_lt h]; positivity
  rw [← Nat.sum_range_choose u]
  have hk : k ∈ range (u + 1) := mem_range.2 (by omega)
  by_cases hk0 : k = 0
  · subst hk0
    have hj : u ∈ range (u + 1) := mem_range.2 (by omega)
    exact Finset.single_lt_sum (by omega) hk hj (by simp) (fun _ _ _ => Nat.zero_le _)
  · have hj : 0 ∈ range (u + 1) := mem_range.2 (by omega)
    exact Finset.single_lt_sum (Ne.symm hk0) hk hj (by simp) (fun _ _ _ => Nat.zero_le _)

/-! ### Size estimates -/

lemma sq_le_two_pow (n : ℕ) (hn : 7 ≤ n) : (n + 1) ^ 2 ≤ 2 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ 2 (n - 1)]
    nlinarith

/-- n!·(n+1)^n + n!² ≤ 2^(n²) for n ≥ 3. -/
lemma key_ineq (n : ℕ) (hn : 3 ≤ n) :
    n.factorial * (n + 1) ^ n + n.factorial ^ 2 ≤ 2 ^ (n ^ 2) := by
  rcases (show n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ 7 ≤ n by omega) with h | h | h | h | h
  · subst h; decide
  · subst h; decide
  · subst h; norm_num [Nat.factorial]
  · subst h; norm_num [Nat.factorial]
  · have hf : n.factorial ≤ (n + 1) ^ n :=
      (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (by omega) n)
    have h2 := sq_le_two_pow n h
    have h3 : (n + 1) ^ n * (n + 1) ^ n ≤ 2 ^ ((n - 1) * n) := by
      calc (n + 1) ^ n * (n + 1) ^ n = ((n + 1) ^ 2) ^ n := by rw [sq, mul_pow]
        _ ≤ (2 ^ (n - 1)) ^ n := Nat.pow_le_pow_left h2 n
        _ = 2 ^ ((n - 1) * n) := by rw [pow_mul]
    have h4 : 2 * 2 ^ ((n - 1) * n) ≤ 2 ^ (n ^ 2) := by
      rw [← pow_succ']
      apply Nat.pow_le_pow_right (by norm_num)
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      nlinarith
    calc n.factorial * (n + 1) ^ n + n.factorial ^ 2
        ≤ (n + 1) ^ n * (n + 1) ^ n + (n + 1) ^ n * (n + 1) ^ n := by
          rw [sq]
          exact Nat.add_le_add (Nat.mul_le_mul_right _ hf) (Nat.mul_le_mul hf hf)
      _ = 2 * ((n + 1) ^ n * (n + 1) ^ n) := by ring
      _ ≤ 2 * 2 ^ ((n - 1) * n) := Nat.mul_le_mul_left 2 h3
      _ ≤ 2 ^ (n ^ 2) := h4

/-- (m+n)^n ≤ m^n + (n+1)^n·m^(n−1) for m ≥ 1, n ≥ 1. -/
lemma add_pow_le (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (m + n) ^ n ≤ m ^ n + (n + 1) ^ n * m ^ (n - 1) := by
  rw [add_pow, sum_range_succ]
  simp only [Nat.choose_self, Nat.sub_self, pow_zero, mul_one]
  have h1 : (n + 1) ^ n = ∑ k ∈ range (n + 1), 1 ^ k * n ^ (n - k) * n.choose k := by
    conv_lhs => rw [add_comm n 1]
    rw [add_pow]; simp only [Nat.cast_id]
  have hle : ∑ k ∈ range n, m ^ k * n ^ (n - k) * n.choose k
      ≤ ∑ k ∈ range (n + 1), m ^ (n - 1) * (1 ^ k * n ^ (n - k) * n.choose k) := by
    calc ∑ k ∈ range n, m ^ k * n ^ (n - k) * n.choose k
        ≤ ∑ k ∈ range n, m ^ (n - 1) * (1 ^ k * n ^ (n - k) * n.choose k) := by
          apply sum_le_sum
          intro k hk
          rw [mem_range] at hk
          rw [one_pow, one_mul, ← mul_assoc]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hm (by omega)))
      _ ≤ ∑ k ∈ range (n + 1), m ^ (n - 1) * (1 ^ k * n ^ (n - k) * n.choose k) :=
          sum_le_sum_of_subset (fun x hx => by simp only [mem_range] at hx ⊢; omega)
  rw [← mul_sum, ← h1] at hle
  linarith [mul_comm ((n + 1) ^ n) (m ^ (n - 1))]

/-! ### The digits of G -/

section

variable (n : ℕ) (hn : 1 ≤ n)

/-- G = Σ_{k ≤ n} C(u,k)·X^k with X = 2^u. -/
lemma G_eq : G n = HarmonicArctan.low (u n) (2 ^ u n) (n + 1) := by
  have hu : 1 ≤ u n := by have := Nat.one_le_two_pow (n := n ^ 2); unfold u; omega
  obtain ⟨R, hR⟩ := HarmonicArctan.binom_split (u n) (2 ^ u n) (n + 1)
  have hlt : HarmonicArctan.low (u n) (2 ^ u n) (n + 1) < (2 ^ u n) ^ (n + 1) :=
    digits_le (fun k => (u n).choose k) _ (fun k => choose_lt_two_pow _ k hu) _
  unfold G
  rw [hR, ← pow_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  rw [pow_mul] at *; assumption

end

theorem F_eq_factorial (n : ℕ) (hn : 1 ≤ n) : F n = n.factorial := by
  set m := 2 ^ (n ^ 2) with hm
  set X := 2 ^ u n with hX
  have hum : u n = m + n := rfl
  have hu : 1 ≤ u n := by have : 1 ≤ m := Nat.one_le_two_pow; rw [hum]; omega
  have hm1 : 1 ≤ m := Nat.one_le_two_pow
  set C := (u n).choose n with hC
  set lo := HarmonicArctan.low (u n) X n with hlo
  have hG : G n = C * X ^ n + lo := by
    rw [G_eq, HarmonicArctan.low, sum_range_succ, ← HarmonicArctan.low]; ring
  have hlo_lt : lo < X ^ n :=
    digits_le (fun k => (u n).choose k) _ (fun k => choose_lt_two_pow _ k hu) _
  set d := (m + n).descFactorial n with hd
  have hdC : d = n.factorial * C := by rw [hd, ← hum, hC]; exact Nat.descFactorial_eq_factorial_mul_choose _ _
  have hP : 2 ^ (n * (n ^ 2 + u n)) = m ^ n * X ^ n := by
    rw [hm, hX, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  -- m^n < d
  have hmd : m ^ n < d := by
    have h1 : (m + 1) ^ n ≤ d := by
      have := Nat.pow_sub_le_descFactorial (m + n) n
      rwa [show m + n + 1 - n = m + 1 by omega] at this
    exact lt_of_lt_of_le (Nat.pow_lt_pow_left (by omega) (by omega)) h1
  -- (n! − 1)(C + 1) ≤ m^n
  have hlow : (n.factorial - 1) * (C + 1) ≤ m ^ n := by
    rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with h | h | h
    · subst h; simp
    · subst h
      simp only [hC, hm, u]
      decide
    · have hf := Nat.factorial_pos n
      have hK := key_ineq n h
      have hd_le : d ≤ (m + n) ^ n := Nat.descFactorial_le_pow _ _
      have hpow := add_pow_le m n hm1 hn
      have hmn1 : 1 ≤ m ^ (n - 1) := Nat.one_le_pow _ _ hm1
      have hmm : m ^ n = m * m ^ (n - 1) := by
        rw [← pow_succ']; congr 1; omega
      -- n!·(d − m^n) + n!² ≤ m^n
      have h1 : n.factorial * d + n.factorial ^ 2 ≤ n.factorial * m ^ n + m ^ n := by
        have : n.factorial * (n + 1) ^ n * m ^ (n - 1) + n.factorial ^ 2 * m ^ (n - 1)
            ≤ m * m ^ (n - 1) := by
          rw [← add_mul]; exact Nat.mul_le_mul_right _ hK
        nlinarith [Nat.mul_le_mul_left n.factorial (hd_le.trans hpow)]
      -- multiply the target by n!
      have h2 : n.factorial * ((n.factorial - 1) * (C + 1)) ≤ n.factorial * m ^ n := by
        have e1 : n.factorial * ((n.factorial - 1) * (C + 1))
            = (n.factorial - 1) * d + (n.factorial - 1) * n.factorial := by
          rw [hdC]; ring
        rw [e1]
        obtain ⟨k, hk⟩ : ∃ k, n.factorial = k + 1 := ⟨n.factorial - 1, by omega⟩
        rw [hk] at h1
        rw [hk, Nat.add_sub_cancel]
        nlinarith
      exact Nat.le_of_mul_le_mul_left h2 (Nat.factorial_pos n)
  -- F − 1 = n! − 1
  have hdiv : 2 ^ (n * (n ^ 2 + u n)) / G n = n.factorial - 1 := by
    rw [hP]
    apply Nat.div_eq_of_lt_le
    · rw [hG]
      calc (n.factorial - 1) * (C * X ^ n + lo) ≤ (n.factorial - 1) * ((C + 1) * X ^ n) :=
            Nat.mul_le_mul_left _ (by nlinarith)
        _ = (n.factorial - 1) * (C + 1) * X ^ n := by ring
        _ ≤ m ^ n * X ^ n := Nat.mul_le_mul_right _ hlow
    · rw [Nat.sub_add_cancel (Nat.factorial_pos n), hG]
      have hX0 : 0 < X ^ n := by positivity
      calc m ^ n * X ^ n < d * X ^ n := Nat.mul_lt_mul_of_pos_right hmd hX0
        _ = n.factorial * (C * X ^ n) := by rw [hdC]; ring
        _ ≤ n.factorial * (C * X ^ n + lo) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  unfold F
  rw [hdiv, Nat.sub_add_cancel (Nat.factorial_pos n)]

theorem num_eq_A (n : ℕ) (hn : 1 ≤ n) : num n = A n := by
  set m := 2 ^ (n ^ 2) with hm
  set X := 2 ^ u n with hX
  have hum : u n = m + n := rfl
  have hu : 1 ≤ u n := by have : 1 ≤ m := Nat.one_le_two_pow; rw [hum]; omega
  set C := (u n).choose n with hC
  set lo := HarmonicArctan.low (u n) X n with hlo
  have hG : G n = C * X ^ n + lo := by
    rw [G_eq, HarmonicArctan.low, sum_range_succ, ← HarmonicArctan.low]; ring
  have hlo_lt : lo < X ^ n :=
    digits_le (fun k => (u n).choose k) _ (fun k => choose_lt_two_pow _ k hu) _
  set d := (m + n).descFactorial n with hd
  have hdC : d = n.factorial * C := by rw [hd, ← hum, hC]; exact Nat.descFactorial_eq_factorial_mul_choose _ _
  obtain ⟨Q, hQ⟩ := HarmonicArctan.descFact_digit m n
  rw [← hd] at hQ
  -- sizes: 2·n! ≤ m and A(n) < m
  have hfm : 2 * n.factorial ≤ m := by
    have h1 : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    have h2 : 2 * n ^ n ≤ 2 ^ (n ^ 2) := by
      have h3 : n < 2 ^ n := Nat.lt_two_pow_self
      have h4 : 2 * n ^ n ≤ 2 * (2 ^ n) ^ n - 0 := by
        rw [Nat.sub_zero]
        exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h3.le n)
      rcases (show n = 1 ∨ 2 ≤ n by omega) with h | h
      · subst h; norm_num
      · have h5 : 2 * n ^ n ≤ (2 ^ n) ^ n := by
          have h6 : 2 * n ≤ 2 ^ n := by
            have := Nat.lt_two_pow_self (n := n - 1)
            have h7 : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
            omega
          calc 2 * n ^ n ≤ (2 * n) ^ n := by
                rw [mul_pow]; exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 2)
            _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left h6 n
        rw [← pow_mul, ← sq] at h5; exact h5
    rw [hm]; linarith
  have hAm : A n < m := by
    have h1 := HarmonicArctan.A_le n
    have h2 : n * n.factorial < m := by
      have : n * n.factorial ≤ n.factorial * n.factorial := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.self_le_factorial n)
      have h3 : 2 * n.factorial ≤ m := hfm
      rcases (show n = 1 ∨ 2 ≤ n by omega) with h | h
      · subst h; rw [hm]; norm_num
      · -- n·n! ≤ n!·n! < 2^(n²) via key-type estimate n!² ≤ 2^(n²)/2
        have hfl : n.factorial ^ 2 * 2 ≤ m := by
          rcases (show n = 2 ∨ 3 ≤ n by omega) with h' | h'
          · subst h'; rw [hm]; norm_num [Nat.factorial]
          · have hK := key_ineq n h'
            have hp : n.factorial ≤ n.factorial * (n + 1) ^ n :=
              Nat.le_mul_of_pos_right _ (by positivity)
            have hf1 : n.factorial ≤ n.factorial ^ 2 := by
              rw [sq]; exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos n)
            have hq : n.factorial ^ 2 ≤ n.factorial * (n + 1) ^ n := by
              rw [sq]; exact Nat.mul_le_mul_left _
                ((Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (by omega) n))
            rw [hm]; linarith
        have hf0 := Nat.factorial_pos n
        rw [sq] at hfl
        nlinarith
    omega
  -- F·G / (X^n·m) = A + m·Q
  have hF := F_eq_factorial n hn
  have hFG : F n * G n = (A n + m * Q) * (X ^ n * m) + (n.factorial * X ^ n + n.factorial * lo) := by
    rw [hF, hG]
    have : n.factorial * (C * X ^ n) = d * X ^ n := by rw [hdC]; ring
    calc n.factorial * (C * X ^ n + lo) = d * X ^ n + n.factorial * lo := by rw [mul_add, this]
      _ = _ := by rw [hQ]; ring
  have hrem : n.factorial * X ^ n + n.factorial * lo < X ^ n * m := by
    have h1 : n.factorial * lo < n.factorial * X ^ n :=
      Nat.mul_lt_mul_of_pos_left hlo_lt (Nat.factorial_pos n)
    have h2 : 2 * n.factorial * X ^ n ≤ m * X ^ n := Nat.mul_le_mul_right _ hfm
    nlinarith
  have hpow : 2 ^ (u n * n + n ^ 2) = X ^ n * m := by
    rw [hX, hm, ← pow_mul, ← pow_add]
  unfold num
  rw [hpow, hFG, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hrem,
    Nat.zero_add, ← hm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hAm]

/-- **The integer term for H_n.** -/
theorem harmonic_eq_term (n : ℕ) (hn : 1 ≤ n) :
    (harmonic n : ℝ) = (num n : ℝ) / (F n : ℝ) := by
  rw [num_eq_A n hn, F_eq_factorial n hn]
  exact HarmonicArctan.harmonic_eq_A n

end IntegerTerm
