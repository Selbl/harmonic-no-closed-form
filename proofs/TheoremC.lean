import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Analytic.Order

/-!
# Theorem C: no sawtooth at log depth 1 (abstract form)

Setting. `T(x) = A(x, log g₁(x), …, log g_r(x)) / B(x, log g₁(x), …, log g_r(x))` with `A`, `B`
entire on `ℂ × ℂʳ`, and on a real window each `g_i` factors as
`∏ₖ (x - q k)^(2·o k i) · h_i(x)` with `h_i` the restriction of an entire function, positive on the window.
The points `q 1 < … < q m` cut the window into pieces `C j = (q j, q (j+1))`, `j = 0, …, m`.

Main results.
* `TheoremC.cross`: crossing one zero above (`ε = 1`) or below (`ε = -1`) shifts the branch of each
  `log g_i` by `-2πi·o_i·ε`; along the way the function stays analytic (identity theorem on three boxes).
* `TheoremC.theoremC`: if `T` equals an entire `E j` on each piece and `2 ^ s ≤ m`, where `s` bounds the
  number of distinct order vectors ("types"), then two different pieces `a < b` have `E a = E b` on `C b`.
* `TheoremC.no_sawtooth`: such a `T` cannot equal `x - round x` on `m + 1` consecutive teeth when
  `2 ^ s ≤ m`; equivalently it follows the sawtooth through at most `2 ^ s` teeth.
-/

open Complex Set Filter Topology
open scoped Real

namespace TheoremC

/-! ## 1. Explicit log branches -/

/-- Branch of `log w` used to pass above `0` (`ε = 1`, cut along the negative imaginary axis) or
below `0` (`ε = -1`, cut along the positive imaginary axis). -/
noncomputable def logS (ε : ℤ) (w : ℂ) : ℂ := Complex.log (-(ε : ℂ) * I * w) + ε * I * π / 2

lemma eps_ne_zero {ε : ℤ} (hε : ε = 1 ∨ ε = -1) : (ε : ℂ) * I ≠ 0 := by
  rcases hε with rfl | rfl <;> simp

lemma logS_analyticAt {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {w : ℂ}
    (hw : w.re ≠ 0 ∨ 0 < (ε : ℝ) * w.im) : AnalyticAt ℂ (logS ε) w := by
  have h1 : (-(ε : ℂ) * I * w).re = (ε : ℝ) * w.im := by simp [Complex.mul_re, Complex.mul_im]
  have h2 : (-(ε : ℂ) * I * w).im = -((ε : ℝ) * w.re) := by simp [Complex.mul_re, Complex.mul_im]
  have hmem : -(ε : ℂ) * I * w ∈ slitPlane := by
    rw [mem_slitPlane_iff, h1, h2]
    rcases hw with h | h
    · right
      have : (ε : ℝ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
      exact neg_ne_zero.mpr (mul_ne_zero this h)
    · left; exact h
  have hlin : AnalyticAt ℂ (fun w : ℂ => -(ε : ℂ) * I * w) w := by fun_prop
  have := (analyticAt_clog hmem).comp hlin
  exact this.add analyticAt_const

lemma logS_pos {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {t : ℝ} (ht : 0 < t) :
    logS ε (t : ℂ) = (Real.log t : ℂ) := by
  unfold logS
  have hne : -(ε : ℂ) * I ≠ 0 := by
    have := eps_ne_zero hε; intro h; apply this; linear_combination -h
  rw [log_mul_ofReal t ht _ hne]
  rcases hε with rfl | rfl
  · simp [log_neg_I]; ring
  · simp [log_I]; ring

lemma logS_neg {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {t : ℝ} (ht : t < 0) :
    logS ε (t : ℂ) = (Real.log t : ℂ) + ε * π * I := by
  unfold logS
  have e : -(ε : ℂ) * I * (t : ℂ) = ((ε : ℂ) * I) * ((-t : ℝ) : ℂ) := by push_cast; ring
  rw [e, log_mul_ofReal (-t) (by linarith) _ (eps_ne_zero hε), Real.log_neg_eq_log]
  rcases hε with rfl | rfl
  · simp [log_I]; ring
  · simp [log_neg_I]; ring

/-! ## 2. Real points accumulate, boxes, thin neighbourhoods -/

lemma freq_of_real {P : ℂ → Prop} {x0 : ℝ} (h : ∀ᶠ t : ℝ in 𝓝 x0, P (t : ℂ)) :
    ∃ᶠ z in 𝓝[≠] (x0 : ℂ), P z := by
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] x0) (𝓝[≠] (x0 : ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (Complex.continuous_ofReal.tendsto x0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  have : NeBot (𝓝[≠] x0) := NormedField.nhdsNE_neBot x0
  have h2 : ∃ᶠ t : ℝ in 𝓝[≠] x0, P (t : ℂ) := (h.filter_mono nhdsWithin_le_nhds).frequently
  exact ht.frequently h2

/-- An open box `{a < re z < b, c < k·im z < d}`. -/
def boxk (k a b c d : ℝ) : Set ℂ := {z | z.re ∈ Ioo a b ∧ k * z.im ∈ Ioo c d}

lemma boxk_isOpen (k a b c d : ℝ) : IsOpen (boxk k a b c d) :=
  (isOpen_Ioo.preimage continuous_re).inter
    (isOpen_Ioo.preimage (continuous_const.mul continuous_im))

lemma boxk_preconnected (k a b c d : ℝ) : IsPreconnected (boxk k a b c d) := by
  have e : boxk k a b c d = (Complex.reLm ⁻¹' Ioo a b) ∩ ((k • Complex.imLm) ⁻¹' Ioo c d) := by
    ext z; simp [boxk, smul_eq_mul]
  rw [e]
  exact (((convex_Ioo a b).linear_preimage Complex.reLm).inter
    ((convex_Ioo c d).linear_preimage (k • Complex.imLm))).isPreconnected

lemma dist_re (z : ℂ) : dist z (z.re : ℂ) = |z.im| := by
  have e : z - (z.re : ℂ) = (z.im : ℂ) * I := by apply Complex.ext <;> simp
  rw [Complex.dist_eq, e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

lemma thin_box {r : ℕ} (K : Fin r → ℂ → ℂ) (hK : ∀ i, AnalyticOnNhd ℂ (K i) univ) {a b : ℝ}
    (hpos : ∀ i, ∀ x ∈ Icc a b, 0 < (K i x).re) :
    ∃ δ > 0, ∀ z : ℂ, z.re ∈ Icc a b → |z.im| < δ → ∀ i, 0 < (K i z).re := by
  have hcont : ∀ i, Continuous (K i) := fun i =>
    continuous_iff_continuousAt.2 fun z => (hK i z trivial).continuousAt
  have hs : IsCompact ((fun x : ℝ => (x : ℂ)) '' Icc a b) :=
    isCompact_Icc.image Complex.continuous_ofReal
  have ht : IsOpen (⋂ i, {z : ℂ | 0 < (K i z).re}) :=
    isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (Complex.continuous_re.comp (hcont i))
  have hst : (fun x : ℝ => (x : ℂ)) '' Icc a b ⊆ ⋂ i, {z : ℂ | 0 < (K i z).re} := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_iInter.2 fun i => hpos i x hx
  obtain ⟨δ, hδ, hsub⟩ := hs.exists_thickening_subset_open ht hst
  refine ⟨δ, hδ, fun z hre him i => ?_⟩
  have hz : z ∈ Metric.thickening δ ((fun x : ℝ => (x : ℂ)) '' Icc a b) := by
    rw [Metric.mem_thickening_iff]
    exact ⟨z.re, ⟨z.re, hre, rfl⟩, by rw [dist_re]; exact him⟩
  exact mem_iInter.1 (hsub hz) i

/-! ## 3. Crossing one zero -/

/-- Crossing the point `p` above (`ε = 1`) or below (`ε = -1`): a relation that holds left of `p`
with the real logs shifted by `iπσ` holds right of `p` with the shift `iπ(σ - o·ε)`, where `o i` is
the order of `g i` at `p` (`log` is `Real.log`, i.e. `log |·|`, so `o i` may be odd). -/
lemma cross {r : ℕ} (Ψ : ℂ × (Fin r → ℂ) → ℂ) (hΨ : AnalyticOnNhd ℂ Ψ univ)
    (g k : Fin r → ℝ → ℝ) (K : Fin r → ℂ → ℂ) (hK : ∀ i, AnalyticOnNhd ℂ (K i) univ)
    {l p u : ℝ} (hlp : l < p) (hpu : p < u)
    (hKk : ∀ i, ∀ x ∈ Ioo l u, K i x = k i x) (hkpos : ∀ i, ∀ x ∈ Ioo l u, 0 < k i x)
    (o : Fin r → ℕ)
    (hlogg : ∀ i, ∀ x ∈ Ioo l u, x ≠ p →
      Real.log (g i x) = (o i : ℝ) * Real.log (x - p) + Real.log (k i x))
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (σ : Fin r → ℤ)
    (hleft : ∀ x ∈ Ioo l p, Ψ ((x : ℂ), fun i => (Real.log (g i x) : ℂ) + I * π * (σ i : ℂ)) = 0) :
    ∀ x ∈ Ioo p u, Ψ ((x : ℂ), fun i => (Real.log (g i x) : ℂ) +
      I * π * ((σ i - o i * ε : ℤ) : ℂ)) = 0 := by
  intro x hx
  set l' := (l + p) / 2 with hl'
  set u' := (x + u) / 2 with hu'
  have hl'1 : l < l' := by rw [hl']; linarith
  have hl'2 : l' < p := by rw [hl']; linarith
  have hu'1 : x < u' := by rw [hu']; linarith [hx.2]
  have hu'2 : u' < u := by rw [hu']; linarith [hx.2]
  have hxp : p < x := hx.1
  -- positivity of the factor on the compact window
  have hKpos : ∀ i, ∀ y ∈ Icc l' u', 0 < (K i y).re := by
    intro i y hy
    have hy' : y ∈ Ioo l u := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [hKk i y hy', Complex.ofReal_re]; exact hkpos i y hy'
  obtain ⟨δ, hδ, hbox⟩ := thin_box K hK hKpos
  -- the continued function
  let c : Fin r → ℂ := fun i => I * π * ((σ i - o i * ε : ℤ) : ℂ)
  let Λ : Fin r → ℂ → ℂ := fun i z =>
    (o i : ℂ) * logS ε (z - p) + Complex.log (K i z) + c i
  let G : ℂ → ℂ := fun z => Ψ (z, fun i => Λ i z)
  have hGan : ∀ z : ℂ, z.re ∈ Ioo l' u' → |z.im| < δ → (z.re ≠ p ∨ 0 < (ε : ℝ) * z.im) →
      AnalyticAt ℂ G z := by
    intro z hre him hcut
    have hΛ : ∀ i, AnalyticAt ℂ (Λ i) z := by
      intro i
      have hc' : (z - p).re ≠ 0 ∨ 0 < (ε : ℝ) * (z - p).im := by
        simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
        rcases hcut with h | h
        · left; exact sub_ne_zero.mpr h
        · right; exact h
      have h1 : AnalyticAt ℂ (fun z : ℂ => logS ε (z - p)) z :=
        AnalyticAt.comp (f := fun z : ℂ => z - (p : ℂ)) (x := z) (logS_analyticAt hε hc')
          (by fun_prop)
      have h2 : AnalyticAt ℂ (fun z => Complex.log (K i z)) z :=
        (analyticAt_clog (mem_slitPlane_iff.2 (Or.inl
          (hbox z ⟨hre.1.le, hre.2.le⟩ him i)))).comp (hK i z trivial)
      exact ((analyticAt_const.mul h1).add h2).add analyticAt_const
    exact (hΨ _ trivial).comp (analyticAt_id.prod (AnalyticAt.pi hΛ))
  -- real values
  have hlogK : ∀ i, ∀ y ∈ Ioo l u, Complex.log (K i y) = (Real.log (k i y) : ℂ) := by
    intro i y hy
    rw [hKk i y hy, ← Complex.ofReal_log (hkpos i y hy).le]
  have hGleft : ∀ y ∈ Ioo l p, G y = 0 := by
    intro y hy
    have hy' : y ∈ Ioo l u := ⟨hy.1, hy.2.trans hpu⟩
    have hyp : y ≠ p := hy.2.ne
    have e : ∀ i, Λ i y = (Real.log (g i y) : ℂ) + I * π * (σ i : ℂ) := by
      intro i
      simp only [Λ, c]
      rw [show (y : ℂ) - p = ((y - p : ℝ) : ℂ) by push_cast; ring,
        logS_neg hε (by linarith [hy.2]), hlogK i y hy', hlogg i y hy' hyp]
      push_cast; ring
    have := hleft y hy
    simp only [G]
    rw [show (fun i => Λ i y) = fun i => (Real.log (g i y) : ℂ) + I * π * (σ i : ℂ) from
      funext e]
    exact this
  have hGright : ∀ y ∈ Ioo p u, G y = Ψ ((y : ℂ), fun i => (Real.log (g i y) : ℂ) +
      I * π * ((σ i - o i * ε : ℤ) : ℂ)) := by
    intro y hy
    have hy' : y ∈ Ioo l u := ⟨hlp.trans hy.1, hy.2⟩
    have hyp : y ≠ p := hy.1.ne'
    have e : ∀ i, Λ i y = (Real.log (g i y) : ℂ) + I * π * ((σ i - o i * ε : ℤ) : ℂ) := by
      intro i
      simp only [Λ, c]
      rw [show (y : ℂ) - p = ((y - p : ℝ) : ℂ) by push_cast; ring,
        logS_pos hε (by linarith [hy.1]), hlogK i y hy', hlogg i y hy' hyp]
      push_cast; ring
    simp only [G]
    rw [show (fun i => Λ i y) = _ from funext e]
  -- the chain of three boxes
  have hεsq : (ε : ℝ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have habs : ∀ z : ℂ, (ε : ℝ) * z.im ∈ Ioo 0 δ → |z.im| < δ := by
    intro z hz
    rcases hε with rfl | rfl
    · simp at hz; rw [abs_lt]; constructor <;> linarith [hz.1, hz.2]
    · simp at hz; rw [abs_lt]; constructor <;> linarith [hz.1, hz.2]
  let V1 := boxk 1 l' p (-δ) δ
  let V2 := boxk (ε : ℝ) l' u' 0 δ
  let V3 := boxk 1 p u' (-δ) δ
  have hV1 : AnalyticOnNhd ℂ G V1 := by
    intro z hz
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    refine hGan z ⟨h1, by linarith⟩ ?_ (Or.inl h2.ne)
    rw [abs_lt]; constructor <;> linarith
  have hV2 : AnalyticOnNhd ℂ G V2 := by
    intro z hz
    obtain ⟨⟨h1, h2⟩, h3⟩ := hz
    exact hGan z ⟨h1, h2⟩ (habs z h3) (Or.inr h3.1)
  have hV3 : AnalyticOnNhd ℂ G V3 := by
    intro z hz
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    refine hGan z ⟨by linarith, h2⟩ ?_ (Or.inl h1.ne')
    rw [abs_lt]; constructor <;> linarith
  -- step 1: G = 0 on V1
  set x0 := (l' + p) / 2 with hx0
  have hx0V1 : (x0 : ℂ) ∈ V1 := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith
  have hG1 : EqOn G 0 V1 := by
    apply hV1.eqOn_zero_of_preconnected_of_frequently_eq_zero (boxk_preconnected _ _ _ _ _) hx0V1
    apply freq_of_real (P := fun z => G z = 0)
    have : Ioo l' p ∈ 𝓝 x0 := isOpen_Ioo.mem_nhds ⟨by rw [hx0]; linarith, by rw [hx0]; linarith⟩
    filter_upwards [this] with t ht
    exact hGleft t ⟨hl'1.trans ht.1, ht.2⟩
  -- step 2: G = 0 on V2
  let z1 : ℂ := ⟨x0, (ε : ℝ) * (δ / 2)⟩
  have hz1V1 : z1 ∈ V1 := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [z1] <;>
      first
      | (rw [hx0]; linarith)
      | (rcases hε with rfl | rfl <;> norm_num <;> linarith)
  have hz1V2 : z1 ∈ V2 := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [z1]
    · rw [hx0]; linarith
    · rw [hx0]; linarith
    · rw [← mul_assoc, hεsq]; linarith
    · rw [← mul_assoc, hεsq]; linarith
  have hG2 : EqOn G 0 V2 :=
    hV2.eqOn_zero_of_preconnected_of_eventuallyEq_zero (boxk_preconnected _ _ _ _ _) hz1V2
      (Filter.eventuallyEq_of_mem ((boxk_isOpen _ _ _ _ _).mem_nhds hz1V1) hG1)
  -- step 3: G = 0 on V3
  set x1 := (p + u') / 2 with hx1
  let z2 : ℂ := ⟨x1, (ε : ℝ) * (δ / 2)⟩
  have hz2V2 : z2 ∈ V2 := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [z2]
    · rw [hx1]; linarith
    · rw [hx1]; linarith
    · rw [← mul_assoc, hεsq]; linarith
    · rw [← mul_assoc, hεsq]; linarith
  have hz2V3 : z2 ∈ V3 := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [z2] <;>
      first
      | (rw [hx1]; linarith)
      | (rcases hε with rfl | rfl <;> norm_num <;> linarith)
  have hG3 : EqOn G 0 V3 :=
    hV3.eqOn_zero_of_preconnected_of_eventuallyEq_zero (boxk_preconnected _ _ _ _ _) hz2V3
      (Filter.eventuallyEq_of_mem ((boxk_isOpen _ _ _ _ _).mem_nhds hz2V2) hG2)
  have hxV3 : (x : ℂ) ∈ V3 := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith
  rw [← hGright x hx]
  exact hG3 hxV3

/-! ## 4. Parity states and the sign choice -/

section States
variable {r : ℕ} (o : ℕ → Fin r → ℕ)

/-- `st n` = the set of types that occurred an odd number of times among the points `1, …, n`. -/
def st : ℕ → Finset (Fin r → ℕ)
  | 0 => ∅
  | n + 1 => if o (n + 1) ∈ st n then (st n).erase (o (n + 1)) else insert (o (n + 1)) (st n)

/-- Sign used at the point `n + 1`: pass below if its type is currently "open", else above. -/
def sgn (n : ℕ) : ℤ := if o (n + 1) ∈ st o n then -1 else 1

lemma sgn_pm (n : ℕ) : sgn o n = 1 ∨ sgn o n = -1 := by
  unfold sgn; split_ifs <;> simp

/-- Weight of a set of types: the vector sum of its elements. -/
def W (s : Finset (Fin r → ℕ)) (i : Fin r) : ℤ := ∑ t ∈ s, (t i : ℤ)

lemma W_step (n : ℕ) (i : Fin r) :
    W (st o (n + 1)) i = W (st o n) i + sgn o n * o (n + 1) i := by
  simp only [W, st, sgn]
  split_ifs with h
  · rw [Finset.sum_erase_eq_sub h]; ring
  · rw [Finset.sum_insert h]; ring

lemma telescope (a : ℕ) (i : Fin r) : ∀ b, a ≤ b →
    ∑ n ∈ Finset.Ico a b, sgn o n * (o (n + 1) i : ℤ) = W (st o b) i - W (st o a) i := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih, W_step]; ring

lemma st_subset (m : ℕ) (S : Finset (Fin r → ℕ)) (hS : ∀ k ∈ Finset.Icc 1 m, o k ∈ S) :
    ∀ n ≤ m, st o n ⊆ S := by
  intro n
  induction n with
  | zero => intro _; simp [st]
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 : o (n + 1) ∈ S := hS _ (Finset.mem_Icc.2 ⟨by omega, hn⟩)
    simp only [st]
    split_ifs
    · exact (Finset.erase_subset _ _).trans h1
    · exact Finset.insert_subset h2 h1

lemma pigeon (m : ℕ) (S : Finset (Fin r → ℕ)) (hS : ∀ k ∈ Finset.Icc 1 m, o k ∈ S)
    (hm : 2 ^ S.card ≤ m) : ∃ a b, a < b ∧ b ≤ m ∧ st o a = st o b := by
  have hc : (S.powerset).card < (Finset.range (m + 1)).card := by
    rw [Finset.card_powerset, Finset.card_range]; omega
  obtain ⟨x, hx, y, hy, hxy, hst⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := st o) (fun n hn => Finset.mem_powerset.2
      (st_subset o m S hS n (by simpa [Nat.lt_succ_iff] using hn)))
  rw [Finset.mem_range] at hx hy
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨x, y, h, by omega, hst⟩
  · exact ⟨y, x, h, by omega, hst.symm⟩

end States

/-! ## 5. Walking across many zeros -/

section Walk
variable {r : ℕ}

/-- The relation `Ψ(x, log g(x) + iπσ) = 0` on a set of real points. -/
def Good (Ψ : ℂ × (Fin r → ℂ) → ℂ) (g : Fin r → ℝ → ℝ) (I' : Set ℝ) (σ : Fin r → ℤ) : Prop :=
  ∀ x ∈ I', Ψ ((x : ℂ), fun i => (Real.log (g i x) : ℂ) + I * π * (σ i : ℂ)) = 0

lemma ne_of_piece {q : ℕ → ℝ} (hq : StrictMono q) {j : ℕ} {x : ℝ} (hx : x ∈ Ioo (q j) (q (j + 1)))
    (k : ℕ) : x ≠ q k := by
  rcases le_or_gt k j with h | h
  · exact (lt_of_le_of_lt (hq.monotone h) hx.1).ne'
  · exact (lt_of_lt_of_le hx.2 (hq.monotone (by omega))).ne

lemma walk (Ψ : ℂ × (Fin r → ℂ) → ℂ) (hΨ : AnalyticOnNhd ℂ Ψ univ)
    (q : ℕ → ℝ) (hq : StrictMono q) (m : ℕ) (o : ℕ → Fin r → ℕ)
    (H : Fin r → ℂ → ℂ) (hH : ∀ i, AnalyticOnNhd ℂ (H i) univ) (h : Fin r → ℝ → ℝ)
    (hHh : ∀ i, ∀ x ∈ Ioo (q 0) (q (m + 1)), H i x = h i x)
    (hpos : ∀ i, ∀ x ∈ Ioo (q 0) (q (m + 1)), 0 < h i x)
    (g : Fin r → ℝ → ℝ)
    (hg : ∀ i, ∀ x ∈ Ioo (q 0) (q (m + 1)), (∀ k ∈ Finset.Icc 1 m, x ≠ q k) →
      g i x = (∏ k ∈ Finset.Icc 1 m, (x - q k) ^ o k i) * h i x)
    (ε : ℕ → ℤ) (hε : ∀ n, ε n = 1 ∨ ε n = -1) (a : ℕ) (σ : Fin r → ℤ)
    (hstart : Good Ψ g (Ioo (q a) (q (a + 1))) σ) :
    ∀ b, a ≤ b → b ≤ m → Good Ψ g (Ioo (q b) (q (b + 1)))
      (fun i => σ i - ∑ n ∈ Finset.Ico a b, (o (n + 1) i : ℤ) * ε n) := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => intro _; simpa using hstart
  | succ b hab ih =>
    intro hbm
    have ih' := ih (by omega)
    -- local factor at the point q (b+1)
    let s := (Finset.Icc 1 m).erase (b + 1)
    let ζ : ℕ → ℝ := fun j => if j ≤ b then 1 else -1
    let K : Fin r → ℂ → ℂ := fun i z => (∏ j ∈ s, ((ζ j : ℂ) * (z - q j)) ^ o j i) * H i z
    let kk : Fin r → ℝ → ℝ := fun i x => (∏ j ∈ s, (ζ j * (x - q j)) ^ o j i) * h i x
    have hmem : b + 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.2 ⟨by omega, hbm⟩
    have hwin : ∀ x ∈ Ioo (q b) (q (b + 2)), x ∈ Ioo (q 0) (q (m + 1)) := by
      intro x hx
      exact ⟨lt_of_le_of_lt (hq.monotone (Nat.zero_le _)) hx.1,
        lt_of_lt_of_le hx.2 (hq.monotone (by omega))⟩
    have hζpos : ∀ x ∈ Ioo (q b) (q (b + 2)), ∀ j ∈ s, 0 < ζ j * (x - q j) := by
      intro x hx j hj
      have hj' : j ≠ b + 1 := Finset.ne_of_mem_erase hj
      simp only [ζ]
      split_ifs with h1
      · have := lt_of_le_of_lt (hq.monotone h1) hx.1; linarith
      · have := lt_of_lt_of_le hx.2 (hq.monotone (show b + 2 ≤ j by omega)); linarith
    have hK : ∀ i, AnalyticOnNhd ℂ (K i) univ := by
      intro i z _
      exact (Finset.analyticAt_fun_prod _ fun j _ => by fun_prop).mul (hH i z trivial)
    have hKk : ∀ i, ∀ x ∈ Ioo (q b) (q (b + 2)), K i x = kk i x := by
      intro i x hx
      simp only [K, kk]
      push_cast
      rw [hHh i x (hwin x hx)]
    have hkpos : ∀ i, ∀ x ∈ Ioo (q b) (q (b + 2)), 0 < kk i x :=
      fun i x hx => mul_pos (Finset.prod_pos fun j hj => pow_pos (hζpos x hx j hj) _)
        (hpos i x (hwin x hx))
    have hlogζ : ∀ j, ∀ y : ℝ, Real.log (ζ j * y) = Real.log y := by
      intro j y; simp only [ζ]; split_ifs
      · simp
      · rw [neg_one_mul, Real.log_neg_eq_log]
    have hlog' : ∀ i, ∀ x ∈ Ioo (q b) (q (b + 2)), x ≠ q (b + 1) →
        Real.log (g i x) = (o (b + 1) i : ℝ) * Real.log (x - q (b + 1)) + Real.log (kk i x) := by
      intro i x hx hxp
      have hall : ∀ j ∈ Finset.Icc 1 m, x - q j ≠ 0 := by
        intro j hj
        by_cases hjb : j = b + 1
        · rw [hjb]; exact sub_ne_zero.mpr hxp
        · intro h0
          have := hζpos x hx j (Finset.mem_erase.2 ⟨hjb, hj⟩)
          rw [h0, mul_zero] at this
          exact lt_irrefl _ this
      have hall' : ∀ j ∈ Finset.Icc 1 m, x ≠ q j := fun j hj => sub_ne_zero.mp (hall j hj)
      have hh0 : h i x ≠ 0 := (hpos i x (hwin x hx)).ne'
      rw [hg i x (hwin x hx) hall',
        Real.log_mul (Finset.prod_ne_zero_iff.2 fun j hj => pow_ne_zero _ (hall j hj)) hh0,
        Real.log_prod (fun j hj => pow_ne_zero _ (hall j hj)),
        ← Finset.add_sum_erase _ _ hmem]
      simp only [kk]
      rw [Real.log_mul (Finset.prod_ne_zero_iff.2 fun j hj => (pow_pos (hζpos x hx j hj) _).ne')
          hh0,
        Real.log_prod (fun j hj => (pow_pos (hζpos x hx j hj) _).ne')]
      simp only [Real.log_pow, hlogζ]
      ring
    have hc := cross Ψ hΨ g kk K hK (hq (Nat.lt_succ_self b)) (hq (Nat.lt_succ_self (b + 1)))
      hKk hkpos (o (b + 1)) hlog' (ε b) (hε b)
      (fun i => σ i - ∑ n ∈ Finset.Ico a b, (o (n + 1) i : ℤ) * ε n) ih'
    intro x hx
    have e : ∀ i, σ i - ∑ n ∈ Finset.Ico a (b + 1), (o (n + 1) i : ℤ) * ε n =
        (σ i - ∑ n ∈ Finset.Ico a b, (o (n + 1) i : ℤ) * ε n) - (o (b + 1) i : ℤ) * ε b := by
      intro i; rw [Finset.sum_Ico_succ_top hab]; ring
    simp only [e]
    exact hc x hx

end Walk

/-! ## 6. Theorem C and the sawtooth corollary -/

/-- **Theorem C (abstract form).** If `T = A/B` (with the real logs of the `g_i` plugged in) agrees
with an entire `E j` on each of the `m + 1` pieces, and the order vectors of the `m` cut points take at
most `s` values with `2 ^ s ≤ m`, then two different pieces `a < b` carry the same function. -/
theorem theoremC {r : ℕ} (A B : ℂ × (Fin r → ℂ) → ℂ)
    (hA : AnalyticOnNhd ℂ A univ) (hB : AnalyticOnNhd ℂ B univ)
    (E : ℕ → ℂ → ℂ) (hE : ∀ j, AnalyticOnNhd ℂ (E j) univ)
    (q : ℕ → ℝ) (hq : StrictMono q) (m : ℕ) (o : ℕ → Fin r → ℕ)
    (H : Fin r → ℂ → ℂ) (hH : ∀ i, AnalyticOnNhd ℂ (H i) univ) (h : Fin r → ℝ → ℝ)
    (hHh : ∀ i, ∀ x ∈ Ioo (q 0) (q (m + 1)), H i x = h i x)
    (hpos : ∀ i, ∀ x ∈ Ioo (q 0) (q (m + 1)), 0 < h i x)
    (g : Fin r → ℝ → ℝ)
    (hg : ∀ i, ∀ x ∈ Ioo (q 0) (q (m + 1)), (∀ k ∈ Finset.Icc 1 m, x ≠ q k) →
      g i x = (∏ k ∈ Finset.Icc 1 m, (x - q k) ^ o k i) * h i x)
    (hpiece : ∀ j ≤ m, ∀ x ∈ Ioo (q j) (q (j + 1)),
      B ((x : ℂ), fun i => (Real.log (g i x) : ℂ)) ≠ 0 ∧
      A ((x : ℂ), fun i => (Real.log (g i x) : ℂ)) =
        E j x * B ((x : ℂ), fun i => (Real.log (g i x) : ℂ)))
    (S : Finset (Fin r → ℕ)) (hS : ∀ k ∈ Finset.Icc 1 m, o k ∈ S) (hm : 2 ^ S.card ≤ m) :
    ∃ a b, a < b ∧ b ≤ m ∧ ∀ x ∈ Ioo (q b) (q (b + 1)), E a x = E b x := by
  obtain ⟨a, b, hab, hbm, hst⟩ := pigeon o m S hS hm
  let Ψ : ℂ × (Fin r → ℂ) → ℂ := fun w => A w - E a w.1 * B w
  have hΨ : AnalyticOnNhd ℂ Ψ univ := by
    intro w _
    exact (hA w trivial).sub
      (((hE a w.1 trivial).comp analyticAt_fst).mul (hB w trivial))
  have hstart : Good Ψ g (Ioo (q a) (q (a + 1))) (fun _ => 0) := by
    intro x hx
    simp only [Ψ, Int.cast_zero, mul_zero, add_zero]
    rw [(hpiece a (by omega) x hx).2]; ring
  have hw := walk Ψ hΨ q hq m o H hH h hHh hpos g hg (sgn o) (sgn_pm o) a (fun _ => 0) hstart
    b hab.le hbm
  have hzero : ∀ i, (0 : ℤ) - ∑ n ∈ Finset.Ico a b, (o (n + 1) i : ℤ) * sgn o n = 0 := by
    intro i
    have := telescope o a i b hab.le
    rw [hst] at this
    have e : ∑ n ∈ Finset.Ico a b, (o (n + 1) i : ℤ) * sgn o n =
        ∑ n ∈ Finset.Ico a b, sgn o n * (o (n + 1) i : ℤ) :=
      Finset.sum_congr rfl fun n _ => mul_comm _ _
    rw [e, this]; ring
  refine ⟨a, b, hab, hbm, fun x hx => ?_⟩
  have h1 := hw x hx
  simp only [hzero, Int.cast_zero, mul_zero, add_zero, Ψ] at h1
  obtain ⟨hB0, hAE⟩ := hpiece b hbm x hx
  rw [hAE] at h1
  have : (E b x - E a x) * B ((x : ℂ), fun i => (Real.log (g i x) : ℂ)) = 0 := by
    rw [← h1]; ring
  rcases mul_eq_zero.1 this with h2 | h2
  · exact (sub_eq_zero.1 h2).symm
  · exact absurd h2 hB0

/-- **Corollary (no long sawtooth).** Let `T = A/B` with the real logs of `g_1, …, g_r` plugged in,
where each `g_i` vanishes only at the half-integers `N - 1/2 + k` (`k = 1, …, m`) of the window, to even
orders `2·o k i`. If `T(x) = x - round x` on the `m + 1` teeth of the window, then
`m < 2 ^ s`, where `s` is the number of distinct order vectors. -/
theorem no_sawtooth {r : ℕ} (A B : ℂ × (Fin r → ℂ) → ℂ)
    (hA : AnalyticOnNhd ℂ A univ) (hB : AnalyticOnNhd ℂ B univ)
    (N : ℤ) (m : ℕ) (o : ℕ → Fin r → ℕ)
    (H : Fin r → ℂ → ℂ) (hH : ∀ i, AnalyticOnNhd ℂ (H i) univ) (h : Fin r → ℝ → ℝ)
    (hHh : ∀ i, ∀ x ∈ Ioo ((N : ℝ) - 1 / 2) (N + m + 1 / 2), H i x = h i x)
    (hpos : ∀ i, ∀ x ∈ Ioo ((N : ℝ) - 1 / 2) (N + m + 1 / 2), 0 < h i x)
    (g : Fin r → ℝ → ℝ)
    (hg : ∀ i, ∀ x ∈ Ioo ((N : ℝ) - 1 / 2) (N + m + 1 / 2),
      (∀ k ∈ Finset.Icc 1 m, x ≠ (N : ℝ) - 1 / 2 + k) →
      g i x = (∏ k ∈ Finset.Icc 1 m, (x - ((N : ℝ) - 1 / 2 + k)) ^ o k i) * h i x)
    (hT : ∀ x ∈ Ioo ((N : ℝ) - 1 / 2) (N + m + 1 / 2),
      (∀ k ∈ Finset.Icc 1 m, x ≠ (N : ℝ) - 1 / 2 + k) →
      B ((x : ℂ), fun i => (Real.log (g i x) : ℂ)) ≠ 0 ∧
      A ((x : ℂ), fun i => (Real.log (g i x) : ℂ)) =
        ((x - round x : ℝ) : ℂ) * B ((x : ℂ), fun i => (Real.log (g i x) : ℂ))) :
    m < 2 ^ ((Finset.Icc 1 m).image o).card := by
  by_contra hcon
  push Not at hcon
  let q : ℕ → ℝ := fun k => (N : ℝ) - 1 / 2 + k
  have hq : StrictMono q := by
    intro a b hab
    have : (a : ℝ) < b := Nat.cast_lt.2 hab
    simp only [q]; linarith
  have hq0 : q 0 = (N : ℝ) - 1 / 2 := by simp [q]
  have hqm : q (m + 1) = N + m + 1 / 2 := by simp only [q]; push_cast; ring
  let E : ℕ → ℂ → ℂ := fun j z => z - ((N + j : ℤ) : ℂ)
  have hE : ∀ j, AnalyticOnNhd ℂ (E j) univ := fun j z _ => by fun_prop
  have hpiece : ∀ j ≤ m, ∀ x ∈ Ioo (q j) (q (j + 1)),
      B ((x : ℂ), fun i => (Real.log (g i x) : ℂ)) ≠ 0 ∧
      A ((x : ℂ), fun i => (Real.log (g i x) : ℂ)) =
        E j x * B ((x : ℂ), fun i => (Real.log (g i x) : ℂ)) := by
    intro j hj x hx
    have hwin : x ∈ Ioo ((N : ℝ) - 1 / 2) (N + m + 1 / 2) := by
      rw [← hq0, ← hqm]
      exact ⟨lt_of_le_of_lt (hq.monotone (Nat.zero_le _)) hx.1,
        lt_of_lt_of_le hx.2 (hq.monotone (by omega))⟩
    have hnot : ∀ k ∈ Finset.Icc 1 m, x ≠ (N : ℝ) - 1 / 2 + k := fun k _ => ne_of_piece hq hx k
    obtain ⟨h1, h2⟩ := hT x hwin hnot
    refine ⟨h1, ?_⟩
    rw [h2]
    have hround : round x = N + j := by
      rw [round_eq, Int.floor_eq_iff]
      have hx1 := hx.1; have hx2 := hx.2
      simp only [q] at hx1 hx2
      push_cast at hx1 hx2 ⊢
      constructor <;> linarith
    simp only [E, hround]
    push_cast; ring
  obtain ⟨a, b, hab, hbm, hEq⟩ := theoremC A B hA hB E hE q hq m o H hH h
    (by rw [hq0, hqm]; exact hHh) (by rw [hq0, hqm]; exact hpos) g
    (by rw [hq0, hqm]; exact hg) hpiece ((Finset.Icc 1 m).image o)
    (fun k hk => Finset.mem_image_of_mem o hk) hcon
  have hmid : q b + 1 / 2 ∈ Ioo (q b) (q (b + 1)) := by
    simp only [q]; push_cast; constructor <;> linarith
  have := hEq _ hmid
  simp only [E] at this
  have : ((N + a : ℤ) : ℂ) = ((N + b : ℤ) : ℂ) := by linear_combination -this
  have : (N + a : ℤ) = N + b := by exact_mod_cast this
  omega

/-! ## 7. Formula bridge

Depth-1 formulas: `T = num(x, log g₁(x), …, log g_r(x)) / den(x, log g₁(x), …, log g_r(x))`, where the
`g_i` are log-free, division-free formulas in `x` (`LF`) and `num`, `den` are log-free, division-free
formulas in `x, y₁, …, y_r` (`OF r`). Constants are arbitrary reals. `T x` is defined iff every
`g_i x > 0` and `den ≠ 0` there. The orders in the final bound are Mathlib's `analyticOrderNatAt` of the
complex extension of each `g_i` at the half-integers. -/

/-- Log-free, division-free formulas in one variable `x`. -/
inductive LF
  | var
  | const (c : ℝ)
  | add (a b : LF)
  | mul (a b : LF)
  | neg (a : LF)
  | exp (a : LF)
  | sin (a : LF)
  | cos (a : LF)

namespace LF

noncomputable def evalR : LF → ℝ → ℝ
  | var, x => x
  | const c, _ => c
  | add a b, x => a.evalR x + b.evalR x
  | mul a b, x => a.evalR x * b.evalR x
  | neg a, x => -a.evalR x
  | exp a, x => Real.exp (a.evalR x)
  | sin a, x => Real.sin (a.evalR x)
  | cos a, x => Real.cos (a.evalR x)

noncomputable def evalC : LF → ℂ → ℂ
  | var, z => z
  | const c, _ => c
  | add a b, z => a.evalC z + b.evalC z
  | mul a b, z => a.evalC z * b.evalC z
  | neg a, z => -a.evalC z
  | exp a, z => Complex.exp (a.evalC z)
  | sin a, z => Complex.sin (a.evalC z)
  | cos a, z => Complex.cos (a.evalC z)

lemma evalC_ofReal (f : LF) (x : ℝ) : f.evalC x = (f.evalR x : ℂ) := by
  induction f with
  | var => rfl
  | const c => rfl
  | add a b iha ihb => simp [evalC, evalR, iha, ihb]
  | mul a b iha ihb => simp [evalC, evalR, iha, ihb]
  | neg a iha => simp [evalC, evalR, iha]
  | exp a iha => simp [evalC, evalR, iha, Complex.ofReal_exp]
  | sin a iha => simp [evalC, evalR, iha, Complex.ofReal_sin]
  | cos a iha => simp [evalC, evalR, iha, Complex.ofReal_cos]

lemma analytic (f : LF) : AnalyticOnNhd ℂ f.evalC univ := by
  intro z _
  induction f with
  | var => exact analyticAt_id
  | const c => exact analyticAt_const
  | add a b iha ihb => exact iha.add ihb
  | mul a b iha ihb => exact iha.mul ihb
  | neg a iha => exact iha.neg
  | exp a iha => exact analyticAt_cexp.comp iha
  | sin a iha => exact Complex.analyticAt_sin.comp iha
  | cos a iha => exact Complex.analyticAt_cos.comp iha

end LF

lemma analyticAt_snd_apply {r : ℕ} (i : Fin r) (w : ℂ × (Fin r → ℂ)) :
    AnalyticAt ℂ (fun w : ℂ × (Fin r → ℂ) => w.2 i) w :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) i).comp
    (ContinuousLinearMap.snd ℂ ℂ (Fin r → ℂ))).analyticAt w

/-- Log-free, division-free formulas in `x` and `y₀, …, y_{r-1}`. -/
inductive OF (r : ℕ)
  | var
  | y (i : Fin r)
  | const (c : ℝ)
  | add (a b : OF r)
  | mul (a b : OF r)
  | neg (a : OF r)
  | exp (a : OF r)
  | sin (a : OF r)
  | cos (a : OF r)

namespace OF
variable {r : ℕ}

noncomputable def evalR : OF r → ℝ → (Fin r → ℝ) → ℝ
  | var, x, _ => x
  | y i, _, v => v i
  | const c, _, _ => c
  | add a b, x, v => a.evalR x v + b.evalR x v
  | mul a b, x, v => a.evalR x v * b.evalR x v
  | neg a, x, v => -a.evalR x v
  | exp a, x, v => Real.exp (a.evalR x v)
  | sin a, x, v => Real.sin (a.evalR x v)
  | cos a, x, v => Real.cos (a.evalR x v)

noncomputable def evalC : OF r → ℂ × (Fin r → ℂ) → ℂ
  | var, w => w.1
  | y i, w => w.2 i
  | const c, _ => c
  | add a b, w => a.evalC w + b.evalC w
  | mul a b, w => a.evalC w * b.evalC w
  | neg a, w => -a.evalC w
  | exp a, w => Complex.exp (a.evalC w)
  | sin a, w => Complex.sin (a.evalC w)
  | cos a, w => Complex.cos (a.evalC w)

lemma evalC_ofReal (f : OF r) (x : ℝ) (v : Fin r → ℝ) :
    f.evalC ((x : ℂ), fun i => (v i : ℂ)) = (f.evalR x v : ℂ) := by
  induction f with
  | var => rfl
  | y i => rfl
  | const c => rfl
  | add a b iha ihb => simp [evalC, evalR, iha, ihb]
  | mul a b iha ihb => simp [evalC, evalR, iha, ihb]
  | neg a iha => simp [evalC, evalR, iha]
  | exp a iha => simp [evalC, evalR, iha, Complex.ofReal_exp]
  | sin a iha => simp [evalC, evalR, iha, Complex.ofReal_sin]
  | cos a iha => simp [evalC, evalR, iha, Complex.ofReal_cos]

lemma analytic (f : OF r) : AnalyticOnNhd ℂ f.evalC univ := by
  intro w _
  induction f with
  | var => exact analyticAt_fst
  | y i =>
    exact analyticAt_snd_apply i w
  | const c => exact analyticAt_const
  | add a b iha ihb => exact iha.add ihb
  | mul a b iha ihb => exact iha.mul ihb
  | neg a iha => exact iha.neg
  | exp a iha => exact analyticAt_cexp.comp iha
  | sin a iha => exact Complex.analyticAt_sin.comp iha
  | cos a iha => exact Complex.analyticAt_cos.comp iha

end OF

/-- A depth-1 formula `num(x, log g(x)) / den(x, log g(x))`. -/
structure D1 where
  r : ℕ
  g : Fin r → LF
  num : OF r
  den : OF r

namespace D1

/-- The real logs `log g_i(x)`. -/
noncomputable def L (T : D1) (x : ℝ) : Fin T.r → ℝ := fun i => Real.log ((T.g i).evalR x)

open Classical in
/-- Partial evaluation: defined iff every `g_i(x) > 0` and the denominator is nonzero. -/
noncomputable def eval (T : D1) (x : ℝ) : Option ℝ :=
  if (∀ i, 0 < (T.g i).evalR x) ∧ T.den.evalR x (T.L x) ≠ 0 then
    some (T.num.evalR x (T.L x) / T.den.evalR x (T.L x))
  else none

lemma eval_some {T : D1} {x v : ℝ} (h : T.eval x = some v) :
    (∀ i, 0 < (T.g i).evalR x) ∧ T.den.evalR x (T.L x) ≠ 0 ∧
      T.num.evalR x (T.L x) = v * T.den.evalR x (T.L x) := by
  unfold eval at h
  split_ifs at h with hc
  · obtain ⟨h1, h2⟩ := hc
    refine ⟨h1, h2, ?_⟩
    have := Option.some.inj h
    rw [← this, div_mul_cancel₀ _ h2]

end D1

/-! ### Extracting the zeros of an entire function -/

/-- Pull one zero out of an entire function, globally. -/
lemma extract_one (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f univ) (q : ℂ)
    (hne : analyticOrderAt f q ≠ ⊤) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F univ ∧ F q ≠ 0 ∧
      ∀ z, f z = (z - q) ^ analyticOrderNatAt f q * F z := by
  classical
  obtain ⟨G, hG, hGq, hev⟩ := ((hf q trivial).analyticOrderNatAt_eq_iff hne).1 rfl
  set n := analyticOrderNatAt f q
  let F : ℂ → ℂ := fun z => if z = q then G q else f z / (z - q) ^ n
  refine ⟨F, ?_, by simp [F, hGq], ?_⟩
  · intro w _
    by_cases hw : w = q
    · subst hw
      apply hG.congr
      filter_upwards [hev] with z hz
      by_cases hzq : z = w
      · simp [F, hzq]
      · simp only [F, hzq, ite_false, hz, smul_eq_mul]
        rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.2 hzq))]
    · have h1 : AnalyticAt ℂ (fun z => f z / (z - q) ^ n) w :=
        (hf w trivial).div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.2 hw))
      apply h1.congr
      filter_upwards [eventually_ne_nhds hw] with z hz
      simp [F, hz]
  · intro z
    by_cases hzq : z = q
    · subst hzq
      have := hev.self_of_nhds
      simp only [smul_eq_mul] at this
      simp [F, this]
    · simp only [F, hzq, ite_false]
      rw [mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.2 hzq))]

/-- Pull the zeros at `q 1, …, q m` out of an entire function. -/
lemma extract_all (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f univ) (q : ℕ → ℂ) (hq : Function.Injective q)
    (m : ℕ) (hne : ∀ k ∈ Finset.Icc 1 m, analyticOrderAt f (q k) ≠ ⊤) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F univ ∧ (∀ k ∈ Finset.Icc 1 m, F (q k) ≠ 0) ∧
      ∀ z, f z = (∏ k ∈ Finset.Icc 1 m, (z - q k) ^ analyticOrderNatAt f (q k)) * F z := by
  induction m with
  | zero => exact ⟨f, hf, by simp, fun z => by simp⟩
  | succ m ih =>
    obtain ⟨F, hF, hFq, hfF⟩ := ih (fun k hk => hne k (by
      simp only [Finset.mem_Icc] at hk ⊢; omega))
    have hmem : m + 1 ∈ Finset.Icc 1 (m + 1) := by simp
    have hPq : ∏ k ∈ Finset.Icc 1 m, (q (m + 1) - q k) ^ analyticOrderNatAt f (q k) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.2 fun k hk => pow_ne_zero _ (sub_ne_zero.2 ?_)
      intro h; have := hq h; simp only [Finset.mem_Icc] at hk; omega
    have hPan : AnalyticAt ℂ (fun z => ∏ k ∈ Finset.Icc 1 m,
        (z - q k) ^ analyticOrderNatAt f (q k)) (q (m + 1)) :=
      Finset.analyticAt_fun_prod _ fun k _ => by fun_prop
    -- F is not locally zero at q (m+1)
    have hFne : analyticOrderAt F (q (m + 1)) ≠ ⊤ := by
      intro htop
      apply hne (m + 1) hmem
      rw [analyticOrderAt_eq_top] at htop ⊢
      filter_upwards [htop] with z hz
      rw [hfF z, hz, mul_zero]
    obtain ⟨F', hF', hF'q, hFF'⟩ := extract_one F hF (q (m + 1)) hFne
    set n' := analyticOrderNatAt F (q (m + 1))
    -- the order of f at q (m+1) is n'
    have hord : analyticOrderNatAt f (q (m + 1)) = n' := by
      apply ((hf _ trivial).analyticOrderNatAt_eq_iff (hne (m + 1) hmem)).2
      refine ⟨fun z => (∏ k ∈ Finset.Icc 1 m, (z - q k) ^ analyticOrderNatAt f (q k)) * F' z,
        hPan.mul (hF' _ trivial), mul_ne_zero hPq hF'q, Filter.Eventually.of_forall fun z => ?_⟩
      rw [hfF z, hFF' z, smul_eq_mul]; ring
    refine ⟨F', hF', fun k hk => ?_, fun z => ?_⟩
    · rcases Nat.lt_or_ge k (m + 1) with hk' | hk'
      · have hk2 : k ∈ Finset.Icc 1 m := by simp only [Finset.mem_Icc] at hk ⊢; omega
        have h1 := hFq k hk2
        rw [hFF'] at h1
        exact right_ne_zero_of_mul h1
      · have : k = m + 1 := by simp only [Finset.mem_Icc] at hk; omega
        rw [this]; exact hF'q
    · rw [Finset.prod_Icc_succ_top (by omega), hfF z, hFF' z, hord]; ring

/-- A continuous function that is real on a punctured real neighbourhood is real at the point. -/
lemma im_zero_of_punctured (F : ℂ → ℂ) (hF : Continuous F) (y : ℝ)
    (h : ∀ᶠ t : ℝ in 𝓝[≠] y, (F t).im = 0) : (F y).im = 0 := by
  have : NeBot (𝓝[≠] y) := NormedField.nhdsNE_neBot y
  have ht : Tendsto (fun t : ℝ => (F t).im) (𝓝[≠] y) (𝓝 (F y).im) :=
    ((Complex.continuous_im.comp (hF.comp Complex.continuous_ofReal)).tendsto y).mono_left
      nhdsWithin_le_nhds
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (h.mono fun t ht => ht.symm))

/-- **Theorem C for formulas.** A depth-1 formula that equals `x - round x` at every non-half-integer
point of the window `(N - 1/2, N + m + 1/2)` has `m < 2 ^ s`, where `s` is the number of distinct vectors
`(ord_{q} g₁, …, ord_{q} g_r)` over the half-integers `q` inside the window. So it follows the sawtooth
through at most `2 ^ s` teeth. -/
theorem no_sawtooth_formula (T : D1) (N : ℤ) (m : ℕ)
    (hT : ∀ x ∈ Ioo ((N : ℝ) - 1 / 2) (N + m + 1 / 2),
      (∀ k ∈ Finset.Icc 1 m, x ≠ (N : ℝ) - 1 / 2 + k) → T.eval x = some (x - round x)) :
    m < 2 ^ ((Finset.Icc 1 m).image (fun k : ℕ => fun i =>
      analyticOrderNatAt (T.g i).evalC (((N : ℝ) - 1 / 2 + k : ℝ) : ℂ))).card := by
  classical
  set r := T.r
  let q : ℕ → ℝ := fun k => (N : ℝ) - 1 / 2 + k
  have hqinj : Function.Injective (fun k => ((q k : ℝ) : ℂ)) := by
    intro a b hab
    have : q a = q b := Complex.ofReal_injective hab
    simp only [q, add_right_inj, Nat.cast_inj] at this
    exact this
  let W := Ioo ((N : ℝ) - 1 / 2) (N + m + 1 / 2)
  -- near a half-integer of the window, all other real points are good points
  have hnear : ∀ k ∈ Finset.Icc 1 m, ∀ t ∈ Ioo (q k - 1 / 2) (q k + 1 / 2), t ≠ q k →
      t ∈ W ∧ ∀ j ∈ Finset.Icc 1 m, t ≠ q j := by
    intro k hk t ht htk
    simp only [Finset.mem_Icc] at hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
    have hk2 : (k : ℝ) ≤ m := by exact_mod_cast hk.2
    simp only [q] at ht htk
    refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, fun j _ htj => ?_⟩
    simp only [q] at htj
    rw [htj] at ht htk
    have h1 : (j : ℝ) < k + 1 := by linarith [ht.2]
    have h2 : (k : ℝ) < j + 1 := by linarith [ht.1]
    have h1' : j < k + 1 := by exact_mod_cast h1
    have h2' : k < j + 1 := by exact_mod_cast h2
    have : j = k := by omega
    exact htk (by rw [this])
  have hpos_g : ∀ i, ∀ t ∈ W, (∀ j ∈ Finset.Icc 1 m, t ≠ q j) → 0 < (T.g i).evalR t :=
    fun i t ht hj => (D1.eval_some (hT t ht hj)).1 i
  have hnbhd : ∀ k ∈ Finset.Icc 1 m, Ioo (q k - 1 / 2) (q k + 1 / 2) ∈ 𝓝 (q k) :=
    fun k _ => isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  -- finiteness of the orders
  have hne : ∀ i, ∀ k ∈ Finset.Icc 1 m, analyticOrderAt (T.g i).evalC ((q k : ℝ) : ℂ) ≠ ⊤ := by
    intro i k hk htop
    rw [analyticOrderAt_eq_top] at htop
    have h1 := freq_of_real (P := fun z => z = ((q k : ℝ) : ℂ) ∨ (T.g i).evalC z ≠ 0)
      (x0 := q k) (by
        filter_upwards [hnbhd k hk] with t ht
        by_cases htk : t = q k
        · left; rw [htk]
        · right
          obtain ⟨htW, htj⟩ := hnear k hk t ht htk
          rw [LF.evalC_ofReal]
          exact_mod_cast (hpos_g i t htW htj).ne')
    have h2 : ∀ᶠ z in 𝓝[≠] ((q k : ℝ) : ℂ), z ≠ ((q k : ℝ) : ℂ) ∧ (T.g i).evalC z = 0 :=
      eventually_mem_nhdsWithin.and (htop.filter_mono nhdsWithin_le_nhds)
    obtain ⟨z, hz1, hz2, hz3⟩ := (h1.and_eventually h2).exists
    rcases hz1 with h | h
    · exact hz2 h
    · exact h hz3
  -- factor each g_i
  choose F hF hFq hfF using fun i => extract_all (T.g i).evalC (LF.analytic _)
    (fun k => ((q k : ℝ) : ℂ)) hqinj m (hne i)
  let n : ℕ → Fin r → ℕ := fun k i => analyticOrderNatAt (T.g i).evalC ((q k : ℝ) : ℂ)
  have hcont : ∀ i, Continuous (F i) := fun i =>
    continuous_iff_continuousAt.2 fun z => (hF i z trivial).continuousAt
  -- F is real and nonzero on the good points of the window
  have hgood : ∀ i, ∀ t ∈ W, (∀ j ∈ Finset.Icc 1 m, t ≠ q j) →
      (F i t).im = 0 ∧ F i t ≠ 0 := by
    intro i t ht hj
    have hP : (∏ k ∈ Finset.Icc 1 m, ((t : ℂ) - ((q k : ℝ) : ℂ)) ^ n k i) =
        ((∏ k ∈ Finset.Icc 1 m, (t - q k) ^ n k i : ℝ) : ℂ) := by push_cast; rfl
    have hP0 : (∏ k ∈ Finset.Icc 1 m, (t - q k) ^ n k i : ℝ) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun k hk => pow_ne_zero _ (sub_ne_zero.2 (hj k hk))
    have e := hfF i (t : ℂ)
    rw [LF.evalC_ofReal, hP] at e
    have hFt : F i t = (((T.g i).evalR t / ∏ k ∈ Finset.Icc 1 m, (t - q k) ^ n k i : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, e, mul_div_cancel_left₀ _ (by exact_mod_cast hP0)]
    rw [hFt, Complex.ofReal_im]
    refine ⟨rfl, ?_⟩
    rw [Complex.ofReal_ne_zero]
    exact div_ne_zero (hpos_g i t ht hj).ne' hP0
  have hreal : ∀ i, ∀ t ∈ W, (F i t).im = 0 ∧ F i t ≠ 0 := by
    intro i t ht
    by_cases hj : ∀ j ∈ Finset.Icc 1 m, t ≠ q j
    · exact hgood i t ht hj
    · push Not at hj
      obtain ⟨k, hk, rfl⟩ := hj
      refine ⟨im_zero_of_punctured (F i) (hcont i) (q k) ?_, hFq i k hk⟩
      filter_upwards [nhdsWithin_le_nhds (hnbhd k hk), self_mem_nhdsWithin] with t ht htk
      obtain ⟨htW, htj⟩ := hnear k hk t ht htk
      exact (hgood i t htW htj).1
  -- data for the abstract corollary (squares make the orders even and the cofactor positive)
  let A' : ℂ × (Fin r → ℂ) → ℂ := fun w => T.num.evalC (w.1, fun i => w.2 i / 2)
  let B' : ℂ × (Fin r → ℂ) → ℂ := fun w => T.den.evalC (w.1, fun i => w.2 i / 2)
  have hmap : ∀ w : ℂ × (Fin r → ℂ),
      AnalyticAt ℂ (fun w : ℂ × (Fin r → ℂ) => (w.1, fun i => w.2 i / 2)) w := by
    intro w
    refine analyticAt_fst.prod (AnalyticAt.pi fun i => ?_)
    exact (analyticAt_snd_apply i w).div_const
  have hA' : AnalyticOnNhd ℂ A' univ := fun w _ => (T.num.analytic _ trivial).comp (hmap w)
  have hB' : AnalyticOnNhd ℂ B' univ := fun w _ => (T.den.analytic _ trivial).comp (hmap w)
  let H' : Fin r → ℂ → ℂ := fun i z => F i z ^ 2
  let h' : Fin r → ℝ → ℝ := fun i x => (F i x).re ^ 2
  let g' : Fin r → ℝ → ℝ := fun i x => (T.g i).evalR x ^ 2
  let o' : ℕ → Fin r → ℕ := fun k i => 2 * n k i
  have hH' : ∀ i, AnalyticOnNhd ℂ (H' i) univ := fun i z _ => (hF i z trivial).pow 2
  have hFre : ∀ i, ∀ x ∈ W, F i x = ((F i x).re : ℂ) := fun i x hx =>
    Complex.ext rfl (by simp [(hreal i x hx).1])
  have hHh' : ∀ i, ∀ x ∈ W, H' i x = h' i x := by
    intro i x hx
    simp only [H', h']
    rw [hFre i x hx]; push_cast; simp
  have hpos' : ∀ i, ∀ x ∈ W, 0 < h' i x := by
    intro i x hx
    have hre : (F i x).re ≠ 0 := by
      intro h0; apply (hreal i x hx).2; rw [hFre i x hx, h0, Complex.ofReal_zero]
    exact even_two.pow_pos hre
  have hg' : ∀ i, ∀ x ∈ W, (∀ k ∈ Finset.Icc 1 m, x ≠ (N : ℝ) - 1 / 2 + k) →
      g' i x = (∏ k ∈ Finset.Icc 1 m, (x - ((N : ℝ) - 1 / 2 + k)) ^ o' k i) * h' i x := by
    intro i x hx _
    have e := hfF i (x : ℂ)
    rw [LF.evalC_ofReal, hFre i x hx] at e
    have e' : (T.g i).evalR x = (∏ k ∈ Finset.Icc 1 m, (x - q k) ^ n k i) * (F i x).re := by
      apply Complex.ofReal_injective
      rw [e]; push_cast; rfl
    simp only [g', h', o', e', mul_pow, ← Finset.prod_pow, ← pow_mul]
    congr 1
    apply Finset.prod_congr rfl; intro k _; simp only [q]; ring_nf
  have hlog2 : ∀ x : ℝ, (fun i => (Real.log (g' i x) : ℂ) / 2) =
      fun i => ((T.L x i : ℝ) : ℂ) := by
    intro x; funext i
    simp only [g', D1.L, Real.log_pow]; push_cast; ring
  have hT' : ∀ x ∈ W, (∀ k ∈ Finset.Icc 1 m, x ≠ (N : ℝ) - 1 / 2 + k) →
      B' ((x : ℂ), fun i => (Real.log (g' i x) : ℂ)) ≠ 0 ∧
      A' ((x : ℂ), fun i => (Real.log (g' i x) : ℂ)) =
        ((x - round x : ℝ) : ℂ) * B' ((x : ℂ), fun i => (Real.log (g' i x) : ℂ)) := by
    intro x hx hj
    obtain ⟨_, hden, hnum⟩ := D1.eval_some (hT x hx hj)
    simp only [A', B']
    rw [hlog2 x, OF.evalC_ofReal, OF.evalC_ofReal]
    refine ⟨by exact_mod_cast hden, ?_⟩
    rw [hnum]; push_cast; ring
  have key := no_sawtooth A' B' hA' hB' N m o' H' hH' h' hHh' hpos' g' hg' hT'
  have hcard : ((Finset.Icc 1 m).image o').card = ((Finset.Icc 1 m).image n).card := by
    have : (Finset.Icc 1 m).image o' = ((Finset.Icc 1 m).image n).image
        (fun v : Fin r → ℕ => fun i => 2 * v i) := by
      rw [Finset.image_image]; rfl
    rw [this, Finset.card_image_of_injective]
    intro v w hvw
    funext i
    have := congr_fun hvw i
    simp only at this
    omega
  rw [hcard] at key
  exact key

end TheoremC
