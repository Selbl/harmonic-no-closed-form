/-
  Theorem D (spread outer angles): the combinatorial core, and the sin(2ⁿc) corollary for every c.

  Informal statement (integer-only/theorem_D.md, as fixed in integer-only/theorem_D_review.md).
  Let E(x, y) be an exp-log-root formula in x with parameter slots y, and let y_n be any sequence of
  parameter values that eventually lies in a set S. Let Ω be the set of cluster points of (y_n).
  If Ω is not contained in the "bad set" of E on S, then E(n, y_n) ≠ H_n for infinitely many n.

  The deep facts are named hypotheses, as Gabrielov was in TheoremC.lean. Mathlib has no o-minimality.
    (O1) `Tame1 e`: for each fixed parameter v, the set Z_v = {x > 0 : E(x, v) = ψ(x+1) − ψ(1)} is
         bounded above or contains a ray. This is o-minimality of ℝ_{𝒢,exp} (van den Dries–Speissegger
         2000) applied to Z_v, which is definable because ψ is definable there.
    (O2) a bound on the bad set: the points of S where the deadline X(v) = sup (Z_v ∪ {0}) is not
         continuous on S, together with the frontier of S. For S of dimension d this set is definable of
         dimension < d (van den Dries, Tame topology, Ch. 4). We use two forms:
         `(badSet …).Finite` (d = 1) and `dimH (badSet …) ≤ D` (any d, with D = d − 1).
  Everything else is proved here, from Theorem 1 (`Theorem1.lean`) and Theorem A′ (`TheoremA.lean`).

  Main results (namespace `HarmonicLE.TheoremD`):
    `core`            the abstract step 3–4 argument (pure topology, no formulas).
    `theoremD`        formula version: Ω ⊄ bad set ⇒ fails infinitely often (uses O1 + Theorem 1).
    `theoremD_finite` d = 1 form: bad set finite, Ω infinite.
    `theoremD_dimH`   Hausdorff form: dimH bad ≤ D < dimH Ω.
    `eventually_mem_cluster_of_finite`  z ↦ z² on the unit circle with finitely many cluster points
                      is eventually inside its cluster set (the error-doubling lemma of corollary iii).
    `harmonic_not_sin_two_pow`  corollary (iii): for EVERY real β, an LE formula with holes filled by
                      cos(2ⁿβ), sin(2ⁿβ) is not H_n for all large n (given O1, O2 for that formula).
-/
import TheoremA
import Mathlib.Topology.MetricSpace.HausdorffDimension

namespace HarmonicLE

namespace TheoremD

open Filter Topology Set TheoremA

/-! ### 0. H_n as a real function -/

/-- ψ(x+1) − ψ(1) (= ψ(x+1) + γ), the real interpolation of H_n. -/
noncomputable def Hreal (x : ℝ) : ℝ := psi (x + 1) - psi 1

lemma Hreal_nat (n : ℕ) : Hreal n = (harmonic n : ℝ) := by
  induction n with
  | zero => simp [Hreal]
  | succ n ih =>
    have h := psi_add_one (x := (n : ℝ) + 1) (by positivity)
    simp only [Hreal] at ih ⊢
    rw [harmonic_succ]
    push_cast
    rw [h]
    linarith

/-! ### 1. The abstract core -/

section Core

variable {Y : Type*} [TopologicalSpace Y]

/-- The deadline X(v) = sup (Z v ∪ {0}). -/
noncomputable def deadline (Z : Y → Set ℝ) (v : Y) : ℝ := sSup (insert 0 (Z v))

/-- Ω: the cluster points of the sequence (limits of subsequences). -/
def clusterSet (y : ℕ → Y) : Set Y := {v | MapClusterPt v atTop y}

/-- The bad set: points of S where the deadline is not continuous on S, plus the frontier of S. -/
def badSet (Z : Y → Set ℝ) (S : Set Y) : Set Y :=
  {v | v ∈ S ∧ ¬ ContinuousWithinAt (deadline Z) S v} ∪ (closure S \ S)

lemma mem_closure_of_cluster {y : ℕ → Y} {S : Set Y} {v : Y} (hv : v ∈ clusterSet y)
    (hS : ∀ᶠ n in atTop, y n ∈ S) : v ∈ closure S := by
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨n, hn1, hn2⟩ := ((mapClusterPt_iff_frequently.1 hv U hU).and_eventually hS).exists
  exact ⟨y n, hn1, hn2⟩

/-- **Core of Theorem D** (steps 3–4). If every fiber Z v is bounded above, the sequence is eventually
    in S, and some cluster point lies outside the bad set, then n ∉ Z (y n) for infinitely many n. -/
theorem core (Z : Y → Set ℝ) (hbdd : ∀ v, BddAbove (Z v)) (S : Set Y) (y : ℕ → Y)
    (hS : ∀ᶠ n in atTop, y n ∈ S) (hΩ : ¬ clusterSet y ⊆ badSet Z S) :
    ∃ᶠ n : ℕ in atTop, (n : ℝ) ∉ Z (y n) := by
  obtain ⟨v, hv, hvB⟩ := not_subset.1 hΩ
  have hvcl : v ∈ closure S := mem_closure_of_cluster hv hS
  have hvS : v ∈ S := by
    by_contra h
    exact hvB (Or.inr ⟨hvcl, h⟩)
  have hcont : ContinuousWithinAt (deadline Z) S v := by
    by_contra h
    exact hvB (Or.inl ⟨hvS, h⟩)
  have hev : ∀ᶠ w in 𝓝[S] v, deadline Z w < deadline Z v + 1 :=
    hcont.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨U, hU, hUS⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hev
  have hfr : ∃ᶠ n in atTop, y n ∈ U := mapClusterPt_iff_frequently.1 hv U hU
  refine (hfr.and_eventually (hS.and (eventually_gt_atTop ⌈deadline Z v + 1⌉₊))).mono ?_
  rintro n ⟨hnU, hnS, hnM⟩ hnZ
  have h1 : deadline Z (y n) < deadline Z v + 1 := hUS ⟨hnU, hnS⟩
  have h2 : (n : ℝ) ≤ deadline Z (y n) :=
    le_csSup ((hbdd (y n)).insert 0) (mem_insert_of_mem _ hnZ)
  have h3 : deadline Z v + 1 < n := by
    have := Nat.le_ceil (deadline Z v + 1)
    have : (⌈deadline Z v + 1⌉₊ : ℝ) < n := by exact_mod_cast hnM
    linarith
  linarith

end Core

/-! ### 2. Formula version -/

section Formulas

variable {r : ℕ}

/-- Z_v: the positive reals where E(·, v) is defined and equals ψ(x+1) − ψ(1). -/
def Zset (e : HFormula r) (v : Fin r → ℝ) : Set ℝ := {x | 0 < x ∧ e.eval v x = some (Hreal x)}

/-- **(O1), named hypothesis.** Each Z_v is bounded above or contains a ray. This is what
    o-minimality of ℝ_{𝒢,exp}, where ψ is definable (van den Dries–Speissegger 2000), gives
    for the one-variable definable set Z_v. -/
def Tame1 (e : HFormula r) : Prop := ∀ v, BddAbove (Zset e v) ∨ ∃ a, Ioi a ⊆ Zset e v

/-- Step 1 of the proof: with (O1), Theorem 1 rules out the ray, so every fiber is bounded. -/
lemma bdd_of_tame {e : HFormula r} (h : Tame1 e) (v : Fin r → ℝ) : BddAbove (Zset e v) := by
  rcases h v with h | ⟨a, ha⟩
  · exact h
  · exfalso
    apply harmonic_no_LE_closed_form' (e.subst v)
    · refine ⟨a + 1, fun x hx => ?_⟩
      have hx' : x ∈ Ioi a := mem_Ioi.2 (by have := mem_Ici.1 hx; linarith)
      simp [HFormula.eval_subst, (ha hx').2]
    · refine ⟨⌈a⌉₊ + 1, fun n hn => ?_⟩
      have hn' : a < (n : ℝ) := by
        have h1 := Nat.le_ceil a
        have h2 : ((⌈a⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
        push_cast at h2
        linarith
      rw [HFormula.eval_subst, (ha (mem_Ioi.2 hn')).2, Hreal_nat]

variable {Y : Type*}

/-- **Theorem D** (formula version). `φ` turns a point of Y into parameter values for the holes. -/
theorem theoremD [TopologicalSpace Y] (e : HFormula r) (φ : Y → Fin r → ℝ) (hT : Tame1 e)
    (S : Set Y) (y : ℕ → Y) (hS : ∀ᶠ n in atTop, y n ∈ S)
    (hΩ : ¬ clusterSet y ⊆ badSet (fun w => Zset e (φ w)) S) :
    ∃ᶠ n : ℕ in atTop, e.eval (φ (y n)) n ≠ some (harmonic n : ℝ) := by
  refine ((core _ (fun w => bdd_of_tame hT _) S y hS hΩ).and_eventually
    (eventually_ge_atTop 1)).mono fun n ⟨hn, h1⟩ heq => hn ⟨?_, ?_⟩
  · exact_mod_cast h1
  · rw [heq, Hreal_nat]

/-- From "fails infinitely often" to the usual "is not H_n for all large n". -/
lemma not_eventually_of_frequently {P : ℕ → Prop} (h : ∃ᶠ n in atTop, ¬ P n) :
    ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → P n := by
  rintro ⟨N, hN⟩
  obtain ⟨n, hn1, hn2⟩ := (h.and_eventually (eventually_ge_atTop N)).exists
  exact hn1 (hN n hn2)

/-- **Theorem D, d = 1 form.** (O2) for a one-dimensional S: the bad set is finite.
    Then an infinite cluster set suffices. (A countable Ω has Hausdorff dimension 0, so this
    case is NOT an instance of the Hausdorff form below.) -/
theorem theoremD_finite [TopologicalSpace Y] (e : HFormula r) (φ : Y → Fin r → ℝ) (hT : Tame1 e)
    (S : Set Y) (y : ℕ → Y) (hS : ∀ᶠ n in atTop, y n ∈ S)
    (hO2 : (badSet (fun w => Zset e (φ w)) S).Finite) (hΩ : (clusterSet y).Infinite) :
    ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → e.eval (φ (y n)) n = some (harmonic n : ℝ) :=
  not_eventually_of_frequently
    (theoremD e φ hT S y hS fun h => hΩ (hO2.subset h))

/-- **Theorem D, Hausdorff form.** (O2) as dimH (bad set) ≤ D (D = d − 1 for S of dimension d). -/
theorem theoremD_dimH [EMetricSpace Y] (e : HFormula r) (φ : Y → Fin r → ℝ) (hT : Tame1 e)
    (S : Set Y) (y : ℕ → Y) (hS : ∀ᶠ n in atTop, y n ∈ S) (D : ENNReal)
    (hO2 : dimH (badSet (fun w => Zset e (φ w)) S) ≤ D) (hΩ : D < dimH (clusterSet y)) :
    ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → e.eval (φ (y n)) n = some (harmonic n : ℝ) :=
  not_eventually_of_frequently
    (theoremD e φ hT S y hS fun h => absurd ((dimH_mono h).trans hO2) (not_le.2 hΩ))

end Formulas

/-! ### 3. Squaring on the unit circle: finitely many cluster points ⇒ eventually inside them -/

section Doubling

lemma sq_sub_sq_bounds {a b : ℂ} (hb : ‖b‖ = 1) (hab : ‖a - b‖ ≤ 1 / 2) :
    3 / 2 * ‖a - b‖ ≤ ‖a ^ 2 - b ^ 2‖ ∧ ‖a ^ 2 - b ^ 2‖ ≤ 5 / 2 * ‖a - b‖ := by
  have hf : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
  have h2b : ‖(2 : ℂ) * b‖ = 2 := by rw [norm_mul, hb]; norm_num
  have hup : ‖a + b‖ ≤ ‖a - b‖ + 2 := by
    calc ‖a + b‖ = ‖(a - b) + 2 * b‖ := by ring_nf
      _ ≤ ‖a - b‖ + ‖(2 : ℂ) * b‖ := norm_add_le _ _
      _ = ‖a - b‖ + 2 := by rw [h2b]
  have hlo : 2 - ‖a - b‖ ≤ ‖a + b‖ := by
    have : ‖(2 : ℂ) * b‖ ≤ ‖a + b‖ + ‖a - b‖ := by
      calc ‖(2 : ℂ) * b‖ = ‖(a + b) - (a - b)‖ := by ring_nf
        _ ≤ ‖a + b‖ + ‖a - b‖ := norm_sub_le _ _
    linarith
  rw [hf, norm_mul]
  have h0 := norm_nonneg (a - b)
  constructor <;> nlinarith

variable (z : ℕ → ℂ)

lemma sq_mem_cluster (hz : ∀ n, z (n + 1) = z n ^ 2) {v : ℂ} (hv : v ∈ clusterSet z) :
    v ^ 2 ∈ clusterSet z := by
  show MapClusterPt _ _ _
  rw [mapClusterPt_iff_frequently]
  intro U hU
  have hpre : (fun w : ℂ => w ^ 2) ⁻¹' U ∈ 𝓝 v :=
    (continuous_pow 2).continuousAt.preimage_mem_nhds hU
  have hfr := mapClusterPt_iff_frequently.1 hv _ hpre
  rw [frequently_atTop] at hfr ⊢
  intro a
  obtain ⟨b, hb, hbU⟩ := hfr a
  exact ⟨b + 1, by omega, by rw [hz]; exact hbU⟩

/-- **Error-doubling lemma** (corollary iii, finite case). A sequence on the unit circle with
    z (n+1) = z n ^ 2 and finitely many cluster points is eventually inside its cluster set. -/
theorem eventually_mem_cluster_of_finite (hn1 : ∀ n, ‖z n‖ = 1) (hz : ∀ n, z (n + 1) = z n ^ 2)
    (hfin : (clusterSet z).Finite) : ∀ᶠ n in atTop, z n ∈ clusterSet z := by
  set Ω := clusterSet z with hΩdef
  have hS : ∀ᶠ n in atTop, z n ∈ Metric.sphere (0 : ℂ) 1 :=
    Eventually.of_forall fun n => by simp [hn1 n]
  have hΩnorm : ∀ p ∈ Ω, ‖p‖ = 1 := by
    intro p hp
    have := mem_closure_of_cluster hp hS
    rw [Metric.isClosed_sphere.closure_eq] at this
    simpa using this
  -- δ: a lower bound for the distances between distinct points of Ω
  have hδev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ pq ∈ Ω ×ˢ Ω, pq.1 ≠ pq.2 → δ ≤ ‖pq.1 - pq.2‖ := by
    refine (hfin.prod hfin).eventually_all.2 fun pq _ => ?_
    by_cases h : pq.1 = pq.2
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · have hpos : 0 < ‖pq.1 - pq.2‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
      exact ((eventually_le_nhds hpos).filter_mono nhdsWithin_le_nhds).mono fun _ hd _ => hd
  obtain ⟨δ, hδ, hδpos⟩ := (hδev.and self_mem_nhdsWithin).exists
  have hδpos : (0 : ℝ) < δ := hδpos
  set ε := min (δ / 4) (1 / 2) with hεdef
  have hεpos : 0 < ε := lt_min (by linarith) (by norm_num)
  have hεδ : ε ≤ δ / 4 := min_le_left _ _
  have hε2 : ε ≤ 1 / 2 := min_le_right _ _
  -- Step C: eventually z n is ε-close to Ω
  have hclose : ∀ᶠ n in atTop, ∃ p ∈ Ω, ‖z n - p‖ < ε := by
    by_contra hcon
    rw [not_eventually] at hcon
    have hfr : ∃ᶠ n in atTop, z n ∈ Metric.sphere (0 : ℂ) 1 ∧ ∀ p ∈ Ω, ε ≤ ‖z n - p‖ :=
      (hcon.and_eventually hS).mono fun n ⟨h1, h2⟩ => ⟨h2, by push Not at h1; exact h1⟩
    let F := atTop ⊓ 𝓟 {n | ∀ p ∈ Ω, ε ≤ ‖z n - p‖}
    have hF : ∃ᶠ n in F, z n ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [frequently_inf_principal]
      exact hfr.mono fun n ⟨h1, h2⟩ => ⟨h2, h1⟩
    obtain ⟨w, -, hw⟩ := (isCompact_sphere (0 : ℂ) 1).exists_mapClusterPt_of_frequently hF
    have hwΩ : w ∈ Ω := hw.mono inf_le_left
    have hfr2 := mapClusterPt_iff_frequently.1 hw (Metric.ball w ε) (Metric.ball_mem_nhds w hεpos)
    have hev2 : ∀ᶠ n in F, ∀ p ∈ Ω, ε ≤ ‖z n - p‖ := mem_inf_of_right (mem_principal_self _)
    obtain ⟨n, hn1, hn2⟩ := (hfr2.and_eventually hev2).exists
    have := hn2 w hwΩ
    rw [Metric.mem_ball, dist_eq_norm] at hn1
    linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hclose
  choose! p hpΩ hpε using hN₀
  -- Step D: the chosen points follow squaring, and the error grows by 3/2 each step
  have hstep : ∀ n, N₀ ≤ n → p (n + 1) = p n ^ 2 ∧
      3 / 2 * ‖z n - p n‖ ≤ ‖z (n + 1) - p (n + 1)‖ := by
    intro n hn
    have hpn := hpΩ n hn
    have hb := sq_sub_sq_bounds (hΩnorm _ hpn) (le_trans (hpε n hn).le hε2)
    rw [← hz] at hb
    have hsq : p n ^ 2 ∈ Ω := sq_mem_cluster z hz hpn
    have heq : p (n + 1) = p n ^ 2 := by
      by_contra hne
      have hd := hδ (p (n + 1), p n ^ 2) ⟨hpΩ _ (by omega), hsq⟩ hne
      have h1 := hpε (n + 1) (by omega)
      have h2 : ‖p (n + 1) - p n ^ 2‖ ≤ ‖z (n + 1) - p (n + 1)‖ + ‖z (n + 1) - p n ^ 2‖ := by
        calc ‖p (n + 1) - p n ^ 2‖ = ‖(z (n + 1) - p n ^ 2) - (z (n + 1) - p (n + 1))‖ := by
              ring_nf
          _ ≤ ‖z (n + 1) - p n ^ 2‖ + ‖z (n + 1) - p (n + 1)‖ := norm_sub_le _ _
          _ = _ := add_comm _ _
      have h3 := hpε n hn
      simp only at hd
      nlinarith [hb.2]
    exact ⟨heq, by rw [heq]; exact hb.1⟩
  have hgrow : ∀ n, N₀ ≤ n → ∀ j : ℕ, (3 / 2 : ℝ) ^ j * ‖z n - p n‖ ≤ ‖z (n + j) - p (n + j)‖ := by
    intro n hn j
    induction j with
    | zero => simp
    | succ j ih =>
      have := (hstep (n + j) (by omega)).2
      rw [pow_succ, show n + (j + 1) = n + j + 1 by omega]
      nlinarith [norm_nonneg (z n - p n)]
  refine eventually_atTop.2 ⟨N₀, fun n hn => ?_⟩
  have hzero : ‖z n - p n‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖z n - p n‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    obtain ⟨j, hj⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3 / 2)).eventually
      (eventually_gt_atTop (ε / ‖z n - p n‖))).exists
    have h1 := hgrow n hn j
    have h2 := hpε (n + j) (by omega)
    rw [div_lt_iff₀ hpos] at hj
    linarith
  rw [norm_eq_zero, sub_eq_zero] at hzero
  rw [hzero]
  exact hpΩ n hn

end Doubling

/-! ### 4. Corollary (iii): sin(2ⁿβ) and cos(2ⁿβ), for every β -/

/-- The point (cos t, sin t) as hole values. -/
noncomputable def cs (w : ℂ) : Fin 2 → ℝ := ![w.re, w.im]

/-- **Corollary (iii).** For every real β: an LE formula with its two holes filled by cos(2ⁿβ) and
    sin(2ⁿβ) is not H_n for all large n. Hypotheses: (O1) for the formula, and (O2) for the circle
    (the bad set of its deadline on the unit circle is finite, as o-minimality gives for d = 1).
    Proof: if the orbit has infinitely many cluster points, Theorem D (d = 1 form); otherwise the
    error-doubling lemma puts the orbit in a finite set, and Theorem A′ applies. -/
theorem harmonic_not_sin_two_pow (e : HFormula 2) (β : ℝ) (hT : Tame1 e)
    (hO2 : (badSet (fun w => Zset e (cs w)) (Metric.sphere (0 : ℂ) 1)).Finite) :
    ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      e.eval ![Real.cos (2 ^ n * β), Real.sin (2 ^ n * β)] n = some (harmonic n : ℝ) := by
  let z : ℕ → ℂ := fun n => Complex.exp (((2 ^ n * β : ℝ) : ℂ) * Complex.I)
  have hcs : ∀ n, cs (z n) = ![Real.cos (2 ^ n * β), Real.sin (2 ^ n * β)] := by
    intro n
    simp only [cs, z, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hn1 : ∀ n, ‖z n‖ = 1 := fun n => Complex.norm_exp_ofReal_mul_I _
  have hz : ∀ n, z (n + 1) = z n ^ 2 := by
    intro n
    simp only [z]
    rw [sq, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [← hcs]
  by_cases hfin : (clusterSet z).Finite
  · -- finitely many cluster points: the holes take finitely many values, Theorem A′
    have hev := eventually_mem_cluster_of_finite z hn1 hz hfin
    have := harmonic_not_LE_with_finite_parts e (fun i n => cs (z n) i) fun i =>
      ⟨(hfin.image fun w => cs w i).toFinset,
        hev.mono fun n hn => by simpa using ⟨z n, hn, rfl⟩⟩
    exact this
  · exact theoremD_finite e cs hT _ z (Eventually.of_forall fun n => by simp [hn1 n]) hO2 hfin

end TheoremD

end HarmonicLE

#print axioms HarmonicLE.TheoremD.theoremD_finite
#print axioms HarmonicLE.TheoremD.theoremD_dimH
#print axioms HarmonicLE.TheoremD.harmonic_not_sin_two_pow
