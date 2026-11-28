/-
  Phase 7: the explicit arctan formula for H_n (version v5, 205 symbols), proved in Lean.

  With ⟨x⟩ = x − round x = arctan(tan(πx))/π, T = 16^(n³), M = 16^(n²)/4, T₂ = 64^(n³), B = 16^(n²):
    G  = 1/⟨(T+1)^M / T^(n+1)⟩          (close to 4ⁿ·n!)
    F' = πG − arctan(tan(πG))            (= π·4ⁿ·n!)
    Y  = A − ⟨A⟩,  A = (T₂+1)^(B+n) / T₂ⁿ  (= C(B+n, n) + multiple of T₂)
    H_n = (B/F')·arctan(tan(F'(Y−1)/B²)).
  `formula n` below is the written-out expression, symbol for symbol (H_n_linear_v5.txt).
  Main theorem: `HarmonicArctan.formula_eq_harmonic : 1 ≤ n → formula n = harmonic n`.

  Ingredients: the Stirling-type digit n!·C(B+n, n) ≡ n! + A(n)·B (mod B²), with A from Harmonic.lean
  (A(n) = n·A(n−1) + (n−1)!, H_n = A(n)/n!); base-T digit reads from the binomial theorem;
  integer inequalities; and arctan(tan(π(k + r))) = πr for k ∈ ℤ, |r| < 1/2.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.Harmonic.Defs
import Harmonic

open Real Finset

namespace HarmonicArctan

/-- The explicit formula v5, written out literally (H_n_linear_v5.txt). All exponents are natural
numbers; `16 ^ (n ^ 2) / 4` is an exact natural-number division for n ≥ 1. -/
noncomputable def formula (n : ℕ) : ℝ :=
  16 ^ (n ^ 2) /
    (π ^ 2 / arctan (tan (π * ((16:ℝ) ^ (n ^ 3) + 1) ^ (16 ^ (n ^ 2) / 4 : ℕ) / 16 ^ (n ^ 3 * (n + 1))))
      - arctan (tan (π ^ 2 /
          arctan (tan (π * ((16:ℝ) ^ (n ^ 3) + 1) ^ (16 ^ (n ^ 2) / 4 : ℕ) / 16 ^ (n ^ 3 * (n + 1)))))))
  * arctan (tan ((π ^ 2 /
          arctan (tan (π * ((16:ℝ) ^ (n ^ 3) + 1) ^ (16 ^ (n ^ 2) / 4 : ℕ) / 16 ^ (n ^ 3 * (n + 1))))
      - arctan (tan (π ^ 2 /
          arctan (tan (π * ((16:ℝ) ^ (n ^ 3) + 1) ^ (16 ^ (n ^ 2) / 4 : ℕ) / 16 ^ (n ^ 3 * (n + 1)))))))
    * (((64:ℝ) ^ (n ^ 3) + 1) ^ (16 ^ (n ^ 2) + n) / 64 ^ (n ^ 4)
        - arctan (tan (π * ((64:ℝ) ^ (n ^ 3) + 1) ^ (16 ^ (n ^ 2) + n) / 64 ^ (n ^ 4))) / π - 1)
    / 256 ^ (n ^ 2)))

/-! ### The sawtooth -/

/-- arctan(tan(π(k + r))) = πr for an integer k and |r| < 1/2. -/
lemma arctan_tan_pi_mul (k : ℤ) (r : ℝ) (hr : |r| < 1 / 2) :
    arctan (tan (π * (k + r))) = π * r := by
  have h1 : π * (k + r) = π * r + k * π := by ring
  rw [h1, (tan_periodic.int_mul k) (π * r)]
  obtain ⟨h2, h3⟩ := abs_lt.mp hr
  apply arctan_tan <;> nlinarith [pi_pos]

/-- A digit read: if U/V = q + r/D with q, r, D natural and 2r < D, then
arctan(tan(πU/V)) = π·r/D. -/
lemma read (U V : ℝ) (q r D : ℕ) (hD : 0 < D) (hUV : U / V = q + r / D) (hr : 2 * r < D) :
    arctan (tan (π * U / V)) = π * (r / D) := by
  rw [mul_div_assoc, hUV]
  have := arctan_tan_pi_mul q (r / D) ?_
  · simpa using this
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  have hr' : (2:ℝ) * r < D := by exact_mod_cast hr
  rw [abs_lt]
  constructor
  · have : (0:ℝ) ≤ r / D := by positivity
    linarith
  · rw [div_lt_iff₀ hD']; linarith

/-! ### Base-X digits of (X+1)^m -/

/-- The low digits: Σ_{k<j} C(m,k)·X^k. -/
def low (m X j : ℕ) : ℕ := ∑ k ∈ range j, m.choose k * X ^ k

lemma binom_split (m X j : ℕ) :
    ∃ R : ℕ, (X + 1) ^ m = low m X j + X ^ j * (m.choose j + X * R) := by
  have hpow : (X + 1) ^ m = ∑ k ∈ range (j + (m + 2)), m.choose k * X ^ k := by
    rw [add_pow]
    have : j + (m + 2) = (m + 1) + (j + 1) := by ring
    rw [this]
    conv_rhs => rw [sum_range_add]
    have hz : ∑ k ∈ range (j + 1), m.choose (m + 1 + k) * X ^ (m + 1 + k) = 0 := by
      apply sum_eq_zero
      intro k _
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
    rw [hz, add_zero]
    apply sum_congr rfl
    intro k _
    rw [one_pow, mul_one, Nat.cast_id, mul_comm]
  refine ⟨∑ k ∈ range (m + 1), m.choose (j + 1 + k) * X ^ k, ?_⟩
  rw [hpow, sum_range_add, sum_range_succ', low]
  have h : ∀ k, m.choose (j + (k + 1)) * X ^ (j + (k + 1))
      = X ^ j * (X * (m.choose (j + 1 + k) * X ^ k)) := by
    intro k
    rw [show j + (k + 1) = j + 1 + k by ring]
    ring
  simp only [h, add_zero, ← mul_sum]
  ring

lemma choose_le_pow' (m k : ℕ) : m.choose k ≤ m ^ k :=
  calc m.choose k ≤ k.factorial * m.choose k := Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
    _ = m.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose m k).symm
    _ ≤ m ^ k := Nat.descFactorial_le_pow m k

lemma low_le (m X n : ℕ) (hmX : 1 ≤ m * X) : low m X n ≤ n * (m * X) ^ (n - 1) := by
  unfold low
  calc ∑ k ∈ range n, m.choose k * X ^ k ≤ ∑ _k ∈ range n, (m * X) ^ (n - 1) := by
        apply sum_le_sum
        intro k hk
        rw [mem_range] at hk
        calc m.choose k * X ^ k ≤ m ^ k * X ^ k :=
              Nat.mul_le_mul_right _ (choose_le_pow' m k)
          _ = (m * X) ^ k := (mul_pow m X k).symm
          _ ≤ (m * X) ^ (n - 1) := Nat.pow_le_pow_right hmX (by omega)
    _ = n * (m * X) ^ (n - 1) := by simp

lemma low_pos (m X n : ℕ) (hn : 1 ≤ n) : 1 ≤ low m X n := by
  unfold low
  have h0 : (0 : ℕ) ∈ range n := mem_range.mpr hn
  calc 1 = m.choose 0 * X ^ 0 := by simp
    _ ≤ ∑ k ∈ range n, m.choose k * X ^ k :=
        single_le_sum (f := fun k => m.choose k * X ^ k) (fun _ _ => Nat.zero_le _) h0

/-! ### The product (B+1)(B+2)…(B+n) modulo B² -/

lemma fact_eq (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fact, ih, Nat.factorial_succ]

/-- (B+n)(B+n−1)…(B+1) = n! + A(n)·B + B²·Q. -/
lemma descFact_digit (B n : ℕ) :
    ∃ Q : ℕ, (B + n).descFactorial n = n.factorial + A n * B + B ^ 2 * Q := by
  induction n with
  | zero => exact ⟨0, by simp [A]⟩
  | succ n ih =>
    obtain ⟨Q, hQ⟩ := ih
    refine ⟨A n + (B + n + 1) * Q, ?_⟩
    rw [show B + (n + 1) = (B + n) + 1 by ring, Nat.succ_descFactorial_succ, hQ, A, fact_eq,
      Nat.factorial_succ]
    ring

/-- H_n = A(n)/n! (from Harmonic.lean's recurrence). -/
lemma harmonic_eq_A (n : ℕ) : (harmonic n : ℝ) = (A n : ℝ) / n.factorial := by
  induction n with
  | zero => simp [A]
  | succ n ih =>
    rw [harmonic_succ]
    push_cast
    rw [ih, A, Nat.factorial_succ, ← fact_eq]
    push_cast
    rw [fact_eq]
    have h1 : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    have h2 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp

lemma A_le (n : ℕ) : A n ≤ n * n.factorial := by
  induction n with
  | zero => simp [A]
  | succ n ih =>
    rw [A, fact_eq, Nat.factorial_succ]
    nlinarith [Nat.factorial_pos n]

lemma A_pos (n : ℕ) (hn : 1 ≤ n) : 0 < A n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [A, fact_eq]
  have := Nat.factorial_pos m
  omega

/-- Weierstrass product inequality, integer form: M^n ≤ M(M−1)…(M−n+1) + (0+1+…+(n−1))·M^(n−1). -/
lemma weier (M n : ℕ) (hn : n ≤ M) :
    (M : ℤ) * M ^ n ≤ M * (M.descFactorial n : ℕ) + ((∑ i ∈ range n, i : ℕ) : ℤ) * M ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih := ih (by omega)
    rw [Nat.descFactorial_succ, sum_range_succ]
    generalize (∑ i ∈ range n, i) = d at ih ⊢
    push_cast [Nat.cast_sub (by omega : n ≤ M)]
    have hMn : (0:ℤ) ≤ (M:ℤ) - n := by omega
    have hd : (0:ℤ) ≤ (d : ℤ) := by positivity
    have hp : (0:ℤ) ≤ (M:ℤ) ^ n := by positivity
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left ih hMn, mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hd) hp]

/-! ### Size estimates (powers of two) -/

lemma pow16 (k : ℕ) : (16:ℕ) ^ k = 2 ^ (4 * k) := by rw [pow_mul]; norm_num
lemma pow4 (k : ℕ) : (4:ℕ) ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
lemma pow64 (k : ℕ) : (64:ℕ) ^ k = 2 ^ (6 * k) := by rw [pow_mul]; norm_num
lemma pow256 (k : ℕ) : (256:ℕ) ^ k = 2 ^ (8 * k) := by rw [pow_mul]; norm_num

lemma self_le (m : ℕ) : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self

lemma fact_le (m : ℕ) : (m + 1).factorial ≤ 2 ^ (m * (m + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ]
    calc (m + 1 + 1) * (m + 1).factorial ≤ 2 ^ (m + 1) * 2 ^ (m * (m + 1)) :=
          Nat.mul_le_mul (self_le (m + 1)) ih
      _ = 2 ^ ((m + 1) + m * (m + 1)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ ((m + 1) * (m + 1 + 1)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

lemma M_mul_four (n : ℕ) (hn : 1 ≤ n) : 16 ^ (n ^ 2) / 4 * 4 = 16 ^ (n ^ 2) := by
  apply Nat.div_mul_cancel
  have : (4:ℕ) ∣ 16 := by norm_num
  exact this.trans (dvd_pow_self 16 (by positivity))

lemma T_eq (n : ℕ) (hn : 1 ≤ n) : 16 ^ (n ^ 3) = 4 ^ n * (16 ^ (n ^ 2) / 4) ^ n := by
  rw [← mul_pow, mul_comm, M_mul_four n hn, ← pow_mul]
  congr 1

/-- 8·n·n! ≤ 16^(n²) -/
lemma ineq_a (n : ℕ) (hn : 1 ≤ n) : 8 * n * n.factorial ≤ 16 ^ (n ^ 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow16]
  calc 8 * (m + 1) * (m + 1).factorial ≤ 8 * 2 ^ m * 2 ^ (m * (m + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 8 (self_le m)) (fact_le m)
    _ = 2 ^ (m * (m + 1) + m + 3) := by ring
    _ ≤ 2 ^ (4 * (m + 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-- 4·d·(1 + 2N) < 16^(n²), with d = 0 + 1 + … + (n−1) and N = 4ⁿ·n!. -/
lemma ineq_b (n : ℕ) (hn : 1 ≤ n) :
    4 * (∑ i ∈ range n, i) * (1 + 2 * (4 ^ n * n.factorial)) < 16 ^ (n ^ 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; norm_num
  have hd : (∑ i ∈ range (m + 1), i) ≤ (m + 1) * m := by
    have := sum_range_id_mul_two (m + 1)
    simp only [Nat.add_sub_cancel] at this
    omega
  have hN : 1 ≤ 4 ^ (m + 1) * (m + 1).factorial :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hm : m ≤ 2 ^ m := (Nat.lt_two_pow_self).le
  rw [pow16]
  calc 4 * (∑ i ∈ range (m + 1), i) * (1 + 2 * (4 ^ (m + 1) * (m + 1).factorial))
      ≤ 4 * ((m + 1) * m) * (3 * (4 ^ (m + 1) * (m + 1).factorial)) := by gcongr; omega
    _ ≤ 4 * (2 ^ m * 2 ^ m) * (3 * (4 ^ (m + 1) * 2 ^ (m * (m + 1)))) := by
        gcongr
        · exact self_le m
        · exact fact_le m
    _ = 3 * 2 ^ (m * (m + 1) + 4 * m + 4) := by rw [pow4]; ring
    _ < 4 * 2 ^ (m * (m + 1) + 4 * m + 4) := by
        apply Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ = 2 ^ (m * (m + 1) + 4 * m + 6) := by ring
    _ ≤ 2 ^ (4 * (m + 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-- 2·n·(B + n)^(n−1) < T₂ -/
lemma ineq_c (n : ℕ) (hn : 1 ≤ n) :
    2 * n * (16 ^ (n ^ 2) + n) ^ (n - 1) < 64 ^ (n ^ 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [pow16, pow64]
  have h1 : m + 1 ≤ 2 ^ (4 * (m + 1) ^ 2) :=
    (self_le m).trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  calc 2 * (m + 1) * (2 ^ (4 * (m + 1) ^ 2) + (m + 1)) ^ m
      ≤ 2 * 2 ^ m * (2 ^ (4 * (m + 1) ^ 2) + 2 ^ (4 * (m + 1) ^ 2)) ^ m := by
        gcongr
        exact self_le m
    _ = 2 ^ (m + 1) * (2 ^ (4 * (m + 1) ^ 2 + 1)) ^ m := by ring
    _ = 2 ^ (1 + m + (4 * (m + 1) ^ 2 + 1) * m) := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
    _ < 2 ^ (6 * (m + 1) ^ 3) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)

/-- 2·4ⁿ·A(n) < B -/
lemma ineq_d (n : ℕ) (hn : 1 ≤ n) : 2 * (4 ^ n * A n) < 16 ^ (n ^ 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow16]
  calc 2 * (4 ^ (m + 1) * A (m + 1)) ≤ 2 * (4 ^ (m + 1) * ((m + 1) * (m + 1).factorial)) := by
        gcongr; exact A_le _
    _ ≤ 2 * (4 ^ (m + 1) * (2 ^ m * 2 ^ (m * (m + 1)))) := by
        gcongr
        · exact self_le m
        · exact fact_le m
    _ = 2 ^ (m * (m + 1) + 3 * m + 3) := by rw [pow4]; ring
    _ < 2 ^ (4 * (m + 1) ^ 2) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)

/-- 4n < 16^(n²), so n < M. -/
lemma ineq_e (n : ℕ) (hn : 1 ≤ n) : 4 * n < 16 ^ (n ^ 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow16]
  calc 4 * (m + 1) ≤ 4 * 2 ^ m := by gcongr; exact self_le m
    _ = 2 ^ (m + 2) := by ring
    _ < 2 ^ (4 * (m + 1) ^ 2) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)

/-- B² divides 4ⁿ·T₂. -/
lemma dvd_g (n : ℕ) (hn : 1 ≤ n) : ∃ E : ℕ, 4 ^ n * 64 ^ (n ^ 3) = (16 ^ (n ^ 2)) ^ 2 * E := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow4, pow64, pow16, ← pow_mul, ← pow_add]
  apply Nat.pow_dvd_pow 2
  exact Nat.le.intro (k := 6 * m ^ 3 + 10 * m ^ 2 + 4 * m) (by ring)

/-! ### The main theorem -/

set_option maxHeartbeats 2000000 in
theorem formula_eq_harmonic (n : ℕ) (hn : 1 ≤ n) : formula n = harmonic n := by
  -- the natural numbers involved
  set T : ℕ := 16 ^ (n ^ 3) with hT
  set M : ℕ := 16 ^ (n ^ 2) / 4 with hM
  set T2 : ℕ := 64 ^ (n ^ 3) with hT2
  set B : ℕ := 16 ^ (n ^ 2) with hB
  set N : ℕ := 4 ^ n * n.factorial with hN
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hM4 : M * 4 = B := M_mul_four n hn
  have hTM : T = 4 ^ n * M ^ n := T_eq n hn
  have hTpos : 0 < T := by positivity
  have hBpos : 0 < B := by positivity
  have hnM : n < M := by have := ineq_e n hn; omega
  have hMpos : 0 < M := by omega
  have hfac : 0 < n.factorial := Nat.factorial_pos n
  have hNpos : 0 < N := by positivity
  ------------------------------------------------------------------
  -- first read: (T+1)^M = L + T^(n+1)·q₁
  obtain ⟨R1, hR1⟩ := binom_split M T (n + 1)
  set δ := low M T n with hδ
  set C := M.choose n with hC
  set L := low M T (n + 1) with hL
  have hLδ : L = δ + C * T ^ n := by rw [hL, hδ, low, low, sum_range_succ]
  have hδpos : 1 ≤ δ := low_pos M T n hn
  have hδle : δ ≤ n * (M * T) ^ m := by
    have := low_le M T n (by nlinarith)
    rwa [show n - 1 = m by omega] at this
  have hCle : C ≤ M ^ n := choose_le_pow' M n
  have hCpos : 1 ≤ C := Nat.choose_pos hnM.le
  have hP : M.descFactorial n = n.factorial * C := Nat.descFactorial_eq_factorial_mul_choose M n
  have hPle : M.descFactorial n ≤ M ^ n := Nat.descFactorial_le_pow M n
  have h4n : 4 ≤ 4 ^ n := by
    calc 4 = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  -- 2L < T^(n+1)
  have hLlt : 2 * L < T ^ (n + 1) := by
    have hMT : n * (M * T) ^ m < (M * T) ^ n := by
      rw [hm, pow_succ]
      have : n < M * T := by nlinarith
      have : 0 < (M * T) ^ m := by positivity
      rw [hm] at *; nlinarith
    have h2 : (M * T) ^ n = M ^ n * T ^ n := mul_pow M T n
    have h3 : T ^ (n + 1) = 4 ^ n * M ^ n * T ^ n := by rw [pow_succ, hTM]; ring
    rw [hLδ, h3]
    have : C * T ^ n ≤ M ^ n * T ^ n := Nat.mul_le_mul_right _ hCle
    have : 4 * (M ^ n * T ^ n) ≤ 4 ^ n * M ^ n * T ^ n := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4n)
    omega
  -- |T^(n+1)/L − N| < 1/2, as two integer inequalities
  have hG1 : 2 * N * L < 2 * T ^ (n + 1) + L := by
    -- N·C·T^n ≤ T^(n+1)
    have hNC : N * C * T ^ n ≤ T ^ (n + 1) := by
      calc N * C * T ^ n = (4 ^ n * M.descFactorial n) * T ^ n := by rw [hN, hP]; ring
        _ ≤ (4 ^ n * M ^ n) * T ^ n := by gcongr
        _ = T ^ (n + 1) := by rw [← hTM, pow_succ]; ring
    -- 2N·δ ≤ C·T^n
    have hNδ : 2 * N * δ ≤ C * T ^ n := by
      have ha := ineq_a n hn
      have h2nM : 2 * n * n.factorial ≤ M := by
        have : 8 * n * n.factorial = 4 * (2 * n * n.factorial) := by ring
        omega
      have hTn : T ^ n = 4 ^ n * M ^ m * M * T ^ m := by
        rw [hm, pow_succ, hTM, hm, pow_succ]; ring
      calc 2 * N * δ ≤ 2 * N * (n * (M * T) ^ m) := by gcongr
        _ = 4 ^ n * M ^ m * T ^ m * (2 * n * n.factorial) := by rw [hN, mul_pow]; ring
        _ ≤ 4 ^ n * M ^ m * T ^ m * M := by gcongr
        _ = T ^ n := by rw [hTn]; ring
        _ ≤ C * T ^ n := Nat.le_mul_of_pos_left _ hCpos
    rw [hLδ]
    have e : 2 * N * (δ + C * T ^ n) = 2 * N * δ + 2 * (N * C * T ^ n) := by ring
    rw [e]
    omega
  have hG2 : 2 * T ^ (n + 1) < (2 * N + 1) * L := by
    have hw := weier M n hnM.le
    have hb := ineq_b n hn
    set d := ∑ i ∈ range n, i with hd
    have hdM : (d : ℤ) * (1 + 2 * N) < M := by
      have : d * (1 + 2 * N) < M := by
        have : 4 * d * (1 + 2 * N) < M * 4 := by rw [hM4]; exact hb
        nlinarith
      exact_mod_cast this
    -- (2N+1)·P > 2N·M^n
    have hkey : 2 * N * M ^ n < (2 * N + 1) * M.descFactorial n := by
      have hMn : (0:ℤ) < (M:ℤ) ^ n := by positivity
      have hM' : (0:ℤ) < M := by exact_mod_cast hMpos
      have : (M:ℤ) * (2 * N * M ^ n) < M * ((2 * N + 1) * (M.descFactorial n : ℕ)) := by
        nlinarith [mul_le_mul_of_nonneg_left hw (by positivity : (0:ℤ) ≤ 2 * N + 1),
          mul_lt_mul_of_pos_left hdM hMn]
      have := lt_of_mul_lt_mul_left this hM'.le
      exact_mod_cast this
    -- hence (2N+1)·C > 2T, and (2N+1)·L ≥ (2N+1)·C·T^n > 2T^(n+1)
    have hCT : 2 * T < (2 * N + 1) * C := by
      have : n.factorial * (2 * T) < n.factorial * ((2 * N + 1) * C) := by
        calc n.factorial * (2 * T) = 2 * N * M ^ n := by rw [hTM, hN]; ring
          _ < (2 * N + 1) * M.descFactorial n := hkey
          _ = n.factorial * ((2 * N + 1) * C) := by rw [hP]; ring
      exact lt_of_mul_lt_mul_left this (Nat.zero_le _)
    have hTn : 0 < T ^ n := by positivity
    calc 2 * T ^ (n + 1) = 2 * T * T ^ n := by ring
      _ < (2 * N + 1) * C * T ^ n := Nat.mul_lt_mul_of_pos_right hCT hTn
      _ ≤ (2 * N + 1) * L := by rw [hLδ]; nlinarith
  ------------------------------------------------------------------
  -- second read: (T₂+1)^(B+n) = L₂ + T₂ⁿ·Y, Y = C(B+n, n) + T₂·R₂
  obtain ⟨R2, hR2⟩ := binom_split (B + n) T2 n
  set L2 := low (B + n) T2 n with hL2
  set C2 := (B + n).choose n with hC2
  set Y := C2 + T2 * R2 with hY
  have hT2pos : 0 < T2 := by positivity
  have hL2pos : 1 ≤ L2 := low_pos _ _ n hn
  have hL2lt : 2 * L2 < T2 ^ n := by
    have h1 := low_le (B + n) T2 n (by nlinarith)
    have hc := ineq_c n hn
    rw [show n - 1 = m by omega] at h1 hc
    have : T2 ^ n = T2 ^ m * T2 := by rw [hm, pow_succ]
    rw [this]
    calc 2 * L2 ≤ 2 * (n * ((B + n) * T2) ^ m) := by gcongr
      _ = (2 * n * (B + n) ^ m) * T2 ^ m := by rw [mul_pow]; ring
      _ < T2 * T2 ^ m := Nat.mul_lt_mul_of_pos_right hc (by positivity)
      _ = T2 ^ m * T2 := by ring
  have hY1 : 1 ≤ Y := by
    have : 1 ≤ C2 := Nat.choose_pos (by omega)
    omega
  ------------------------------------------------------------------
  -- the Stirling digit
  obtain ⟨Q, hQ⟩ := descFact_digit B n
  have hQ' : n.factorial * C2 = n.factorial + A n * B + B ^ 2 * Q := by
    rw [← hQ, hC2, Nat.descFactorial_eq_factorial_mul_choose]
  obtain ⟨E, hE⟩ := dvd_g n hn
  have hA0 : 0 < A n := A_pos n hn
  have hAd := ineq_d n hn
  set K := 4 ^ n * Q + n.factorial * R2 * E with hK
  have hYid : (N : ℝ) * ((Y : ℝ) - 1) = B * ((4 ^ n * A n : ℕ) : ℝ) + (B : ℝ) ^ 2 * K := by
    have h1 : ((n.factorial : ℕ) : ℝ) * C2 = n.factorial + A n * B + (B : ℝ) ^ 2 * Q := by
      exact_mod_cast hQ'
    have h2 : ((4 : ℝ) ^ n) * T2 = (B : ℝ) ^ 2 * E := by exact_mod_cast hE
    rw [hY, hK, hN]
    push_cast
    linear_combination (4 : ℝ) ^ n * h1 + ((n.factorial : ℝ) * R2) * h2
  ------------------------------------------------------------------
  -- now the real-number computation
  have hTr : (T : ℝ) = (16:ℝ) ^ (n ^ 3) := by rw [hT]; push_cast; ring
  have hT2r : (T2 : ℝ) = (64:ℝ) ^ (n ^ 3) := by rw [hT2]; push_cast; ring
  have hBr : (B : ℝ) = (16:ℝ) ^ (n ^ 2) := by rw [hB]; push_cast; ring
  have hLr : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hDr : (0:ℝ) < (T : ℝ) ^ (n + 1) := by positivity
  have hNr : (0:ℝ) < N := by exact_mod_cast hNpos
  have hBr0 : (0:ℝ) < B := by exact_mod_cast hBpos
  -- e1: the n! read
  have e1 : arctan (tan (π * ((16:ℝ) ^ (n ^ 3) + 1) ^ (16 ^ (n ^ 2) / 4 : ℕ)
      / 16 ^ (n ^ 3 * (n + 1)))) = π * ((L : ℝ) / ((T ^ (n + 1) : ℕ) : ℝ)) := by
    apply read _ _ (M.choose (n + 1) + T * R1) L (T ^ (n + 1)) (by positivity) _ hLlt
    have hc : ((16:ℝ) ^ (n ^ 3) + 1) ^ (16 ^ (n ^ 2) / 4 : ℕ) = (((T + 1) ^ M : ℕ) : ℝ) := by
      rw [← hM, ← hTr]; push_cast; ring
    have hv : (16:ℝ) ^ (n ^ 3 * (n + 1)) = ((T ^ (n + 1) : ℕ) : ℝ) := by
      rw [pow_mul, ← hTr]; push_cast; ring
    rw [hc, hv, hR1]
    push_cast
    field_simp
    ring
  rw [show ((T ^ (n + 1) : ℕ) : ℝ) = (T : ℝ) ^ (n + 1) by push_cast; ring] at e1
  -- e2: rounding gives N
  have e2 : arctan (tan (π ^ 2 / (π * ((L : ℝ) / (T : ℝ) ^ (n + 1)))))
      = π * ((T : ℝ) ^ (n + 1) / L - N) := by
    have : π ^ 2 / (π * ((L : ℝ) / (T : ℝ) ^ (n + 1)))
        = π * (((N : ℤ) : ℝ) + ((T : ℝ) ^ (n + 1) / L - N)) := by
      have := pi_pos.ne'
      push_cast
      field_simp
      ring
    rw [this, arctan_tan_pi_mul]
    have g1 : (2 * N * L : ℝ) < 2 * (T : ℝ) ^ (n + 1) + L := by exact_mod_cast hG1
    have g2 : (2 * (T : ℝ) ^ (n + 1)) < (2 * N + 1) * L := by exact_mod_cast hG2
    rw [abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hLr]; nlinarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hLr]; nlinarith
  -- e3: the binomial read
  have e3 : arctan (tan (π * ((64:ℝ) ^ (n ^ 3) + 1) ^ (16 ^ (n ^ 2) + n) / 64 ^ (n ^ 4)))
      = π * ((L2 : ℝ) / ((T2 ^ n : ℕ) : ℝ)) := by
    apply read _ _ Y L2 (T2 ^ n) (by positivity) _ hL2lt
    have hc : ((64:ℝ) ^ (n ^ 3) + 1) ^ (16 ^ (n ^ 2) + n) = (((T2 + 1) ^ (B + n) : ℕ) : ℝ) := by
      rw [← hB, ← hT2r]; push_cast; ring
    have hv : (64:ℝ) ^ (n ^ 4) = ((T2 ^ n : ℕ) : ℝ) := by
      rw [show n ^ 4 = n ^ 3 * n by ring, pow_mul, ← hT2r]; push_cast; ring
    rw [hc, hv, hR2]
    push_cast
    field_simp
    ring
  have hY' : ((64:ℝ) ^ (n ^ 3) + 1) ^ (16 ^ (n ^ 2) + n) / 64 ^ (n ^ 4)
      = (Y : ℝ) + (L2 : ℝ) / ((T2 ^ n : ℕ) : ℝ) := by
    have hc : ((64:ℝ) ^ (n ^ 3) + 1) ^ (16 ^ (n ^ 2) + n) = (((T2 + 1) ^ (B + n) : ℕ) : ℝ) := by
      rw [← hB, ← hT2r]; push_cast; ring
    have hv : (64:ℝ) ^ (n ^ 4) = ((T2 ^ n : ℕ) : ℝ) := by
      rw [show n ^ 4 = n ^ 3 * n by ring, pow_mul, ← hT2r]; push_cast; ring
    rw [hc, hv, hR2]
    have : (0:ℝ) < ((T2 ^ n : ℕ) : ℝ) := by positivity
    push_cast
    field_simp
    ring
  -- assemble
  unfold formula
  rw [e1, e2, e3, hY']
  have e5 : π ^ 2 / (π * ((L : ℝ) / (T : ℝ) ^ (n + 1))) - π * ((T : ℝ) ^ (n + 1) / L - N)
      = π * N := by
    have := pi_pos.ne'
    field_simp
    ring
  rw [e5]
  have e6 : (Y : ℝ) + (L2 : ℝ) / ((T2 ^ n : ℕ) : ℝ) - π * ((L2 : ℝ) / ((T2 ^ n : ℕ) : ℝ)) / π - 1
      = (Y : ℝ) - 1 := by
    have := pi_pos.ne'
    field_simp
    ring
  rw [e6]
  have e7 : π * N * ((Y : ℝ) - 1) / 256 ^ (n ^ 2)
      = π * (((K : ℤ) : ℝ) + ((4 ^ n * A n : ℕ) : ℝ) / B) := by
    have h256 : (256:ℝ) ^ (n ^ 2) = (B : ℝ) ^ 2 := by
      rw [hBr, ← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h256, mul_assoc, hYid]
    push_cast
    field_simp
    ring
  rw [e7, arctan_tan_pi_mul, ← hBr, harmonic_eq_A]
  · have := pi_pos.ne'
    have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast hfac.ne'
    rw [hN]
    push_cast
    field_simp
  · rw [abs_lt]
    have h1 : (0:ℝ) ≤ ((4 ^ n * A n : ℕ) : ℝ) / B := by positivity
    have h2 : (2:ℝ) * ((4 ^ n * A n : ℕ) : ℝ) < B := by exact_mod_cast hAd
    constructor
    · linarith
    · rw [div_lt_iff₀ hBr0]; linarith

/-- The natural-number exponent `16 ^ (n ^ 2) / 4` in `formula` is the exact real value 16^(n²)/4. -/
lemma exponent_exact (n : ℕ) (hn : 1 ≤ n) :
    ((16 ^ (n ^ 2) / 4 : ℕ) : ℝ) = (16:ℝ) ^ (n ^ 2) / 4 := by
  have h := M_mul_four n hn
  have h' : ((16 ^ (n ^ 2) / 4 : ℕ) : ℝ) * 4 = (16:ℝ) ^ (n ^ 2) := by exact_mod_cast h
  linarith

/-- Same statement, with H_n written as the sum 1 + 1/2 + … + 1/n. -/
theorem formula_eq_sum (n : ℕ) (hn : 1 ≤ n) :
    formula n = ∑ i ∈ range n, (1 : ℝ) / (i + 1) := by
  rw [formula_eq_harmonic n hn, harmonic]
  push_cast
  simp

end HarmonicArctan

#print axioms HarmonicArctan.formula_eq_harmonic
#print axioms HarmonicArctan.formula_eq_sum
