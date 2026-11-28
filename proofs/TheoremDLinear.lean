/-
  Corollary D(i) for one linear angle: sin(nβ + γ) and cos(nβ + γ), for EVERY real β and γ
  (for example sin n, or sin(n√2 + 3)), in the same conditional form as `harmonic_not_sin_two_pow`
  in `TheoremD.lean`: (O1) for the formula and (O2) on the unit circle are hypotheses.

  Proof. z_n = e^{i(nβ+γ)} satisfies z_{n+1} = w·z_n with w = e^{iβ}, so its cluster set Ω is
  invariant under multiplication by w. If Ω is infinite, Theorem D (d = 1 form) applies. If Ω is
  finite, it is nonempty (the circle is compact), so some v ∈ Ω has w^i v = w^j v with i < j, hence
  w^k = 1 for k = j − i ≥ 1. Then z_n = w^(n mod k)·z_0 takes at most k values and Theorem A applies.
  No irrationality of β/π is needed.
-/
import TheoremD

namespace HarmonicLE

namespace TheoremD

open Filter Topology Set TheoremA

section Rotation

variable (z : ℕ → ℂ) (w : ℂ)

lemma mul_mem_cluster (hz : ∀ n, z (n + 1) = w * z n) {v : ℂ} (hv : v ∈ clusterSet z) :
    w * v ∈ clusterSet z := by
  show MapClusterPt _ _ _
  rw [mapClusterPt_iff_frequently]
  intro U hU
  have hpre : (fun x : ℂ => w * x) ⁻¹' U ∈ 𝓝 v :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds hU
  have hfr := mapClusterPt_iff_frequently.1 hv _ hpre
  rw [frequently_atTop] at hfr ⊢
  intro a
  obtain ⟨b, hb, hbU⟩ := hfr a
  exact ⟨b + 1, by omega, by rw [hz]; exact hbU⟩

lemma pow_mul_mem_cluster (hz : ∀ n, z (n + 1) = w * z n) {v : ℂ} (hv : v ∈ clusterSet z)
    (j : ℕ) : w ^ j * v ∈ clusterSet z := by
  induction j with
  | zero => simpa using hv
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    exact mul_mem_cluster z w hz ih

lemma cluster_nonempty (hn1 : ∀ n, ‖z n‖ = 1) : (clusterSet z).Nonempty := by
  obtain ⟨v, -, hv⟩ := (isCompact_sphere (0 : ℂ) 1).exists_mapClusterPt (f := atTop) (u := z)
    (tendsto_principal.2 (Eventually.of_forall fun n => by simp [hn1 n]))
  exact ⟨v, hv⟩

/-- A rotation orbit with finitely many cluster points comes from a root of unity. -/
lemma exists_pow_eq_one (hn1 : ∀ n, ‖z n‖ = 1) (hw : ‖w‖ = 1) (hz : ∀ n, z (n + 1) = w * z n)
    (hfin : (clusterSet z).Finite) : ∃ k : ℕ, 1 ≤ k ∧ w ^ k = 1 := by
  obtain ⟨v, hv⟩ := cluster_nonempty z hn1
  have hv1 : ‖v‖ = 1 := by
    have hcl : v ∈ closure (Metric.sphere (0 : ℂ) 1) :=
      mem_closure_of_cluster hv (Eventually.of_forall fun n => by simp [hn1 n])
    rw [Metric.isClosed_sphere.closure_eq] at hcl
    simpa using hcl
  have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv1; norm_num at hv1
  have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; norm_num at hw
  have : Finite (clusterSet z) := hfin.to_subtype
  obtain ⟨i, j, hij, hEq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun j : ℕ => (⟨w ^ j * v, pow_mul_mem_cluster z w hz hv j⟩ : clusterSet z))
  have hEq' : w ^ i * v = w ^ j * v := congrArg Subtype.val hEq
  have hEq'' : w ^ i = w ^ j := mul_right_cancel₀ hv0 hEq'
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · refine ⟨j - i, by omega, ?_⟩
    have : w ^ i * w ^ (j - i) = w ^ i * 1 := by
      rw [← pow_add, show i + (j - i) = j by omega, mul_one, hEq'']
    exact mul_left_cancel₀ (pow_ne_zero _ hw0) this
  · refine ⟨i - j, by omega, ?_⟩
    have : w ^ j * w ^ (i - j) = w ^ j * 1 := by
      rw [← pow_add, show j + (i - j) = i by omega, mul_one, hEq'']
    exact mul_left_cancel₀ (pow_ne_zero _ hw0) this

end Rotation

/-- **Corollary D(i), one linear angle.** For all real β, γ: an LE formula with its two holes filled
    by cos(nβ + γ) and sin(nβ + γ) is not H_n for all large n. Hypotheses, as for
    `harmonic_not_sin_two_pow`: (O1) for the formula, and (O2) on the unit circle. -/
theorem harmonic_not_sin_linear (e : HFormula 2) (β γ : ℝ) (hT : Tame1 e)
    (hO2 : (badSet (fun w => Zset e (cs w)) (Metric.sphere (0 : ℂ) 1)).Finite) :
    ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      e.eval ![Real.cos (n * β + γ), Real.sin (n * β + γ)] n = some (harmonic n : ℝ) := by
  let z : ℕ → ℂ := fun n => Complex.exp (((n * β + γ : ℝ) : ℂ) * Complex.I)
  let w : ℂ := Complex.exp ((β : ℂ) * Complex.I)
  have hcs : ∀ n, cs (z n) = ![Real.cos (n * β + γ), Real.sin (n * β + γ)] := by
    intro n
    simp only [cs, z, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hn1 : ∀ n, ‖z n‖ = 1 := fun n => Complex.norm_exp_ofReal_mul_I _
  have hw : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hz : ∀ n, z (n + 1) = w * z n := by
    intro n
    simp only [z, w]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [← hcs]
  by_cases hfin : (clusterSet z).Finite
  · -- finitely many cluster points: w is a root of unity, the holes take finitely many values
    obtain ⟨k, hk, hwk⟩ := exists_pow_eq_one z w hn1 hw hz hfin
    have hzn : ∀ n, z n = w ^ (n % k) * z 0 := by
      intro n
      have h1 : ∀ n, z n = w ^ n * z 0 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [hz, ih, pow_succ']; ring
      rw [h1 n]
      congr 1
      conv_lhs => rw [← Nat.div_add_mod n k, pow_add, pow_mul, hwk, one_pow, one_mul]
    exact harmonic_not_LE_with_finite_parts e (fun i n => cs (z n) i) fun i =>
      ⟨(Finset.range k).image (fun j => cs (w ^ j * z 0) i),
        Eventually.of_forall fun n => Finset.mem_image.2
          ⟨n % k, Finset.mem_range.2 (Nat.mod_lt _ (by omega)), by rw [hzn n]⟩⟩
  · exact theoremD_finite e cs hT _ z (Eventually.of_forall fun n => by simp [hn1 n]) hO2 hfin

/-- The headline case: sin n and cos n. -/
theorem harmonic_not_sin_nat (e : HFormula 2) (hT : Tame1 e)
    (hO2 : (badSet (fun w => Zset e (cs w)) (Metric.sphere (0 : ℂ) 1)).Finite) :
    ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      e.eval ![Real.cos n, Real.sin n] n = some (harmonic n : ℝ) := by
  have := harmonic_not_sin_linear e 1 0 hT hO2
  simpa using this

end TheoremD

end HarmonicLE
