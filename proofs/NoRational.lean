import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Polynomial Filter Topology

/-- H_n → ∞. -/
lemma harmonic_tendsto_atTop :
    Tendsto (fun n : ℕ => (harmonic n : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono log_add_one_le_harmonic ?_
  exact Real.tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))

/-- H_n / n → 0. -/
lemma harmonic_div_tendsto_zero :
    Tendsto (fun n : ℕ => (harmonic n : ℝ) / n) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hinv : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero
  have hsum : Tendsto (fun n : ℕ => 1 / (n : ℝ) + Real.log n / n) atTop (𝓝 0) := by
    have := (hinv.add hlog).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    rw [add_zero] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · filter_upwards with n
    have h0 : (0 : ℝ) ≤ harmonic n :=
      (Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 n)).trans (log_add_one_le_harmonic n)
    exact div_nonneg h0 (Nat.cast_nonneg n)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← add_div]
    exact div_le_div_of_nonneg_right (harmonic_le_one_add_log n) hn'.le

/-- **Theorem.** No rational function P(n)/Q(n) equals H_n for every n ≥ 1. -/
theorem harmonic_not_rational_function (P Q : ℝ[X])
    (h : ∀ n : ℕ, 1 ≤ n → (harmonic n : ℝ) = P.eval (n : ℝ) / Q.eval (n : ℝ)) : False := by
  set f : ℝ → ℝ := fun x => P.eval x / Q.eval x with hf
  have hQ : Q ≠ 0 := by
    rintro rfl
    have := h 1 le_rfl
    simp [harmonic] at this
  -- along the naturals, f agrees with H eventually
  have hev : (fun n : ℕ => (harmonic n : ℝ)) =ᶠ[atTop] (fun n : ℕ => f n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn using h n hn
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  rcases le_or_gt P.degree Q.degree with hle | hlt
  · -- deg P ≤ deg Q: f tends to a finite limit, but H_n → ∞
    obtain ⟨c, hc⟩ : ∃ c, Tendsto f atTop (𝓝 c) := by
      rcases hle.lt_or_eq with hlt' | heq
      · exact ⟨0, div_tendsto_atTop_zero_of_degree_lt hlt'⟩
      · exact ⟨_, div_tendsto_atTop_leadingCoeff_div_of_degree_eq heq⟩
    have h1 : Tendsto (fun n : ℕ => f n) atTop (𝓝 c) := hc.comp hN
    have h2 : Tendsto (fun n : ℕ => f n) atTop atTop :=
      harmonic_tendsto_atTop.congr' hev
    exact not_tendsto_nhds_of_tendsto_atTop h2 c h1
  · -- deg P > deg Q: compare P with Q·X, i.e. look at H_n / n → 0
    have hQX : Q * X ≠ 0 := mul_ne_zero hQ X_ne_zero
    have hdegQX : (Q * X).degree = Q.degree + 1 := by
      rw [degree_mul, degree_X]
    have hP : P ≠ 0 := ne_zero_of_degree_gt hlt
    have hge : (Q * X).degree ≤ P.degree := by
      have hnd : Q.natDegree < P.natDegree := by
        rwa [degree_eq_natDegree hQ, degree_eq_natDegree hP, Nat.cast_lt] at hlt
      rw [hdegQX, degree_eq_natDegree hQ, degree_eq_natDegree hP]
      exact_mod_cast Nat.succ_le_of_lt hnd
    set g : ℝ → ℝ := fun x => P.eval x / (Q * X).eval x with hg
    have hev2 : (fun n : ℕ => (harmonic n : ℝ) / n) =ᶠ[atTop] (fun n : ℕ => g n) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp only [hg, eval_mul, eval_X, h n hn, div_div]
    have hg0 : Tendsto (fun n : ℕ => g n) atTop (𝓝 0) :=
      harmonic_div_tendsto_zero.congr' hev2
    rcases hge.lt_or_eq with hgt | heq
    · have := (abs_div_tendsto_atTop_atTop_of_degree_gt hgt hQX).comp hN
      exact not_tendsto_nhds_of_tendsto_atTop this 0 (hg0.abs.congr (fun n => by simp [hg]))
    · have hc := (div_tendsto_atTop_leadingCoeff_div_of_degree_eq heq.symm).comp hN
      have hne : P.leadingCoeff / (Q * X).leadingCoeff ≠ 0 :=
        div_ne_zero (leadingCoeff_ne_zero.mpr hP) (leadingCoeff_ne_zero.mpr hQX)
      exact hne (tendsto_nhds_unique hc hg0)
