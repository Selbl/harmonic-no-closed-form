/-
  Phase 4b of the Lean plan: hypothesis F4b of `Skeleton.lean` (Hölder's theorem),

      ψ = Re ∘ Complex.digamma (on ℝ) is not differentially algebraic near +∞.

  Route (the classical "shift" proof, written so that only polynomial algebra and one limit are used):

    * Analysis.   ψ is smooth on (0, ∞) (it is the real part of an analytic function there), and the
                  functional equation ψ(x+1) = ψ(x) + 1/x differentiates to
                      ψ⁽ᵏ⁾(x+1) = ψ⁽ᵏ⁾(x) + r_k(x),   r_k(x) = c_k · x^(−1−k),  c_k = (−1)(−2)⋯(−k).
    * Germs.      Work in the ring G of germs at +∞. `IsRat` = germ of a real rational function.
                  A nonzero rational germ is a unit. `sh` = shift x ↦ x + 1 (a ring map of G).
    * Polynomials over G in variables Y₀, Y₁, … with rational coefficients (`ratPoly`).
                  `evPsi` substitutes Yₖ ↦ ψ⁽ᵏ⁾; `Phi` shifts coefficients and substitutes Yₖ ↦ Yₖ + r_k.
                  Then evPsi (Phi Q) = sh (evPsi Q), so Phi maps relations to relations.
    * Step 1.     A relation Q of minimal total degree, and then with fewest top-degree monomials,
                  normalised to have one top coefficient equal to 1, satisfies Phi Q = Q
                  (Phi Q − Q is a relation with fewer top-degree monomials).
    * Step 2.     A fixed point L of Phi of minimal positive degree has all ∂L/∂Yᵢ constant (they are
                  fixed points of lower degree), so L = g + Σ aᵢ Yᵢ with sh aᵢ = aᵢ, i.e. aᵢ real
                  constants, not all 0, and   g − sh g = Σ aᵢ r_i.
    * Step 3.     No rational g does that: telescoping g(z−N) − g(z+N) = Σ_{|j|≤N} (Σ aᵢ r_i)(z+j)
                  and letting z → 0⁺ after multiplying by z^(n+1) kills the top aₙ (the pole of r at 0
                  cannot be matched). Induction on n gives all aᵢ = 0. Contradiction.
-/
import Skeleton
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Topology.Algebra.Polynomial

namespace HarmonicLE

open Filter Topology Set

set_option maxHeartbeats 1000000

/-! ### 1. Analysis: smoothness of ψ and the differentiated functional equation -/

/-- The open right half-plane. -/
def rightHalf : Set ℂ := {s | 0 < s.re}

lemma isOpen_rightHalf : IsOpen rightHalf := isOpen_lt continuous_const Complex.continuous_re

lemma analyticOnNhd_digamma : AnalyticOnNhd ℂ Complex.digamma rightHalf := by
  have hG : AnalyticOnNhd ℂ Complex.Gamma rightHalf := by
    rw [Complex.analyticOnNhd_iff_differentiableOn isOpen_rightHalf]
    intro s hs
    refine (Complex.differentiableAt_Gamma s ?_).differentiableWithinAt
    intro m hm
    have h1 : s.re = -(m : ℝ) := by rw [hm]; simp
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    simp only [rightHalf, Set.mem_setOf_eq] at hs
    linarith
  have hfun : Complex.digamma = fun s => deriv Complex.Gamma s / Complex.Gamma s := by
    funext s; rw [Complex.digamma_def, logDeriv_apply]
  rw [hfun]
  exact hG.deriv.div hG (fun s hs => Complex.Gamma_ne_zero_of_re_pos hs)

lemma analyticOnNhd_iteratedDeriv_digamma (k : ℕ) :
    AnalyticOnNhd ℂ (iteratedDeriv k Complex.digamma) rightHalf := by
  rw [iteratedDeriv_eq_iterate]; exact analyticOnNhd_digamma.iterated_deriv k

lemma iteratedDeriv_psi_eq (k : ℕ) : ∀ x : ℝ, 0 < x →
    iteratedDeriv k psi x = (iteratedDeriv k Complex.digamma (x : ℂ)).re := by
  induction k with
  | zero => intro x _; simp [psi]
  | succ k ih =>
    intro x hx
    have hx' : (x : ℂ) ∈ rightHalf := by simp [rightHalf, hx]
    have hd : HasDerivAt (iteratedDeriv k Complex.digamma)
        (iteratedDeriv (k + 1) Complex.digamma x) x := by
      rw [iteratedDeriv_succ]
      exact ((analyticOnNhd_iteratedDeriv_digamma k _ hx').differentiableAt).hasDerivAt
    have hr := hd.real_of_complex
    have heq : iteratedDeriv k psi =ᶠ[𝓝 x]
        fun t : ℝ => (iteratedDeriv k Complex.digamma (t : ℂ)).re := by
      filter_upwards [Ioi_mem_nhds hx] with t ht using ih t ht
    rw [iteratedDeriv_succ, heq.deriv_eq, hr.deriv]

lemma differentiableAt_iteratedDeriv_psi (k : ℕ) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (iteratedDeriv k psi) x := by
  have hx' : (x : ℂ) ∈ rightHalf := by simp [rightHalf, hx]
  have hd : HasDerivAt (iteratedDeriv k Complex.digamma)
      (deriv (iteratedDeriv k Complex.digamma) x) x :=
    ((analyticOnNhd_iteratedDeriv_digamma k _ hx').differentiableAt).hasDerivAt
  have hr := hd.real_of_complex
  have heq : iteratedDeriv k psi =ᶠ[𝓝 x]
      fun t : ℝ => (iteratedDeriv k Complex.digamma (t : ℂ)).re := by
    filter_upwards [Ioi_mem_nhds hx] with t ht using iteratedDeriv_psi_eq k t ht
  exact (hr.congr_of_eventuallyEq heq).differentiableAt

/-- c k = (−1)(−2)⋯(−k): the k-th derivative of 1/x is c k · x^(−1−k). -/
noncomputable def cc (k : ℕ) : ℝ := ∏ i ∈ Finset.range k, (-1 - (i : ℝ))

lemma cc_ne_zero (k : ℕ) : cc k ≠ 0 := by
  unfold cc
  rw [Finset.prod_ne_zero_iff]
  intro i _ h
  have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  linarith

/-- r k x = c k · x^(−1−k), the k-th derivative of 1/x. -/
noncomputable def rr (k : ℕ) (x : ℝ) : ℝ := cc k * x ^ (-1 - (k : ℤ))

lemma iteratedDeriv_psi_add_one (k : ℕ) : ∀ x : ℝ, 0 < x →
    iteratedDeriv k psi (x + 1) = iteratedDeriv k psi x + rr k x := by
  induction k with
  | zero =>
    intro x hx
    simp [rr, cc, psi_add_one hx]
  | succ k ih =>
    intro x hx
    have h1 : (fun t => iteratedDeriv k psi (t + 1)) =ᶠ[𝓝 x]
        fun t => iteratedDeriv k psi t + rr k t := by
      filter_upwards [Ioi_mem_nhds hx] with t ht using ih t ht
    have hL : iteratedDeriv (k + 1) psi (x + 1) =
        deriv (fun t => iteratedDeriv k psi (t + 1)) x := by
      rw [iteratedDeriv_succ, deriv_comp_add_const]
    have hr := (hasDerivAt_zpow (-1 - (k : ℤ)) x (Or.inl hx.ne')).const_mul (cc k)
    have hsum := ((differentiableAt_iteratedDeriv_psi k hx).hasDerivAt.add hr).deriv
    rw [hL, h1.deriv_eq]
    have e : (fun t => iteratedDeriv k psi t + rr k t) =
        (iteratedDeriv k psi + fun y => cc k * y ^ (-1 - (k : ℤ))) := rfl
    rw [e, hsum, iteratedDeriv_succ]
    simp only [rr, cc, Finset.prod_range_succ]
    have hexp : (-1 - ((k + 1 : ℕ) : ℤ)) = -1 - (k : ℤ) - 1 := by push_cast; ring
    rw [hexp]
    push_cast
    ring

/-! ### 2. Germs at +∞, rational germs, the shift -/

/-- Germs of real functions at +∞. -/
abbrev G := Germ (atTop : Filter ℝ) ℝ

/-- The germ of a function, as a ring map. -/
noncomputable def gm : (ℝ → ℝ) →+* G := Germ.coeRingHom atTop

lemma gm_eq_iff {f g : ℝ → ℝ} : gm f = gm g ↔ f =ᶠ[atTop] g := Germ.coe_eq

/-- Constant germ. -/
noncomputable def cg (c : ℝ) : G := gm (fun _ => c)

lemma cg_zero : cg 0 = 0 := map_zero gm

lemma tendsto_add_one : Tendsto (fun x : ℝ => x + 1) atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_id

/-- The shift f(x) ↦ f(x + 1) on germs. -/
noncomputable def sh : G →+* G where
  toFun f := f.compTendsto (fun x => x + 1) tendsto_add_one
  map_one' := rfl
  map_mul' f g := Germ.inductionOn₂ f g fun _ _ => rfl
  map_zero' := rfl
  map_add' f g := Germ.inductionOn₂ f g fun _ _ => rfl

lemma sh_gm (f : ℝ → ℝ) : sh (gm f) = gm (fun x => f (x + 1)) := rfl

/-- Polynomial functions as germs. -/
noncomputable def pg : Polynomial ℝ →+* G :=
  gm.comp (Pi.ringHom fun x => Polynomial.evalRingHom x)

lemma pg_apply (p : Polynomial ℝ) : pg p = gm (fun x => p.eval x) := rfl

lemma pg_C (c : ℝ) : pg (Polynomial.C c) = cg c := by
  rw [pg_apply, cg]; congr 1; funext x; simp

lemma poly_eventually_ne {q : Polynomial ℝ} (hq : q ≠ 0) : ∀ᶠ x in atTop, q.eval x ≠ 0 :=
  (Filter.Eventually.filter_mono atTop_le_cofinite
    (Polynomial.finite_setOfPred_isRoot hq).eventually_cofinite_notMem).mono fun _ hx h => hx h

lemma poly_eventually_ne_atBot {q : Polynomial ℝ} (hq : q ≠ 0) : ∀ᶠ x in atBot, q.eval x ≠ 0 :=
  (Filter.Eventually.filter_mono atBot_le_cofinite
    (Polynomial.finite_setOfPred_isRoot hq).eventually_cofinite_notMem).mono fun _ hx h => hx h

lemma poly_eq_zero_of_eventually {E : Polynomial ℝ} (h : ∀ᶠ x in atTop, E.eval x = 0) :
    E = 0 := by
  by_contra hE
  obtain ⟨x, h1, h2⟩ := (h.and (poly_eventually_ne hE)).exists
  exact h2 h1

lemma pg_eq_zero {p : Polynomial ℝ} (h : pg p = 0) : p = 0 := by
  apply poly_eq_zero_of_eventually
  have h' : gm (fun x => p.eval x) = gm 0 := by rw [map_zero]; exact h
  exact (gm_eq_iff.1 h').mono fun x hx => by simpa using hx

lemma pg_injective : Function.Injective pg := by
  intro p q h
  exact sub_eq_zero.1 (pg_eq_zero (by rw [map_sub, h, sub_self]))

lemma pg_isUnit {q : Polynomial ℝ} (hq : q ≠ 0) : IsUnit (pg q) := by
  refine IsUnit.of_mul_eq_one (gm fun x => (q.eval x)⁻¹) ?_
  rw [pg_apply, ← map_mul, ← map_one gm]
  apply gm_eq_iff.2
  filter_upwards [poly_eventually_ne hq] with x hx
  simp [hx]

lemma cg_isUnit {a : ℝ} (ha : a ≠ 0) : IsUnit (cg a) := by
  rw [← pg_C]; exact pg_isUnit (by simpa using ha)

lemma natCast_add_one_G (k : ℕ) : ((k : G) + 1) = cg ((k : ℝ) + 1) := by
  have : (fun _ : ℝ => (k : ℝ) + 1) = ((k : ℝ → ℝ) + 1) := by funext x; simp
  rw [cg, this, map_add, map_natCast, map_one]

lemma natCast_add_one_isUnit (k : ℕ) : IsUnit ((k : G) + 1) := by
  rw [natCast_add_one_G]
  exact cg_isUnit (by positivity)

/-- `c` is the germ of a real rational function. -/
def IsRat (c : G) : Prop := ∃ p q : Polynomial ℝ, q ≠ 0 ∧ c * pg q = pg p

namespace IsRat

lemma of_pg (p : Polynomial ℝ) : IsRat (pg p) := ⟨p, 1, one_ne_zero, by simp⟩

lemma zero : IsRat 0 := by simpa using of_pg 0

lemma one : IsRat 1 := by simpa using of_pg 1

lemma of_cg (c : ℝ) : IsRat (cg c) := by rw [← pg_C]; exact of_pg _

lemma add {a b : G} (ha : IsRat a) (hb : IsRat b) : IsRat (a + b) := by
  obtain ⟨p1, q1, hq1, h1⟩ := ha
  obtain ⟨p2, q2, hq2, h2⟩ := hb
  refine ⟨p1 * q2 + p2 * q1, q1 * q2, mul_ne_zero hq1 hq2, ?_⟩
  simp only [map_add, map_mul]
  rw [← h1, ← h2]; ring

lemma mul {a b : G} (ha : IsRat a) (hb : IsRat b) : IsRat (a * b) := by
  obtain ⟨p1, q1, hq1, h1⟩ := ha
  obtain ⟨p2, q2, hq2, h2⟩ := hb
  refine ⟨p1 * p2, q1 * q2, mul_ne_zero hq1 hq2, ?_⟩
  simp only [map_mul]
  rw [← h1, ← h2]; ring

lemma neg {a : G} (ha : IsRat a) : IsRat (-a) := by
  obtain ⟨p, q, hq, h⟩ := ha
  exact ⟨-p, q, hq, by rw [map_neg, ← h]; ring⟩

lemma sub {a b : G} (ha : IsRat a) (hb : IsRat b) : IsRat (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

lemma sum {ι : Type*} (s : Finset ι) {f : ι → G} (h : ∀ i ∈ s, IsRat (f i)) :
    IsRat (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

lemma natCast_add_one (k : ℕ) : IsRat ((k : G) + 1) := by
  rw [natCast_add_one_G]; exact of_cg _

/-- A nonzero rational germ is a unit, with rational inverse. -/
lemma exists_inv {c : G} (hc : IsRat c) (h0 : c ≠ 0) : ∃ u : G, c * u = 1 ∧ IsRat u := by
  obtain ⟨p, q, hq, h⟩ := hc
  have hp : p ≠ 0 := by
    rintro rfl
    apply h0
    rw [map_zero] at h
    exact (pg_isUnit hq).mul_left_eq_zero.1 h
  obtain ⟨v, hv⟩ := (pg_isUnit hp).exists_right_inv
  refine ⟨pg q * v, ?_, ⟨q, p, hp, ?_⟩⟩
  · rw [← mul_assoc, h, hv]
  · rw [mul_assoc, mul_comm v, hv, mul_one]

end IsRat

lemma sh_pg (p : Polynomial ℝ) : sh (pg p) = pg (Polynomial.taylor 1 p) := by
  rw [pg_apply, pg_apply, sh_gm]; congr 1; funext x; rw [Polynomial.taylor_eval]

lemma IsRat.sh' {c : G} (hc : IsRat c) : IsRat (sh c) := by
  obtain ⟨p, q, hq, h⟩ := hc
  refine ⟨Polynomial.taylor 1 p, Polynomial.taylor 1 q, ?_, ?_⟩
  · rwa [Ne, Polynomial.taylor_eq_zero]
  · rw [← sh_pg, ← sh_pg, ← map_mul, h]

/-- A rational germ fixed by the shift is constant. -/
lemma IsRat.eq_const_of_sh {c : G} (hc : IsRat c) (hs : sh c = c) : ∃ a : ℝ, c = cg a := by
  obtain ⟨p, q, hq, h⟩ := hc
  have hid : p * Polynomial.taylor 1 q = Polynomial.taylor 1 p * q := by
    apply pg_injective
    rw [map_mul, map_mul, ← sh_pg, ← sh_pg, ← h, map_mul, hs]
    ring
  obtain ⟨b, hb⟩ := eventually_atTop.1 (poly_eventually_ne hq)
  set a := p.eval b / q.eval b with ha
  have hstep : ∀ j : ℕ, p.eval (b + j) = a * q.eval (b + j) := by
    intro j
    induction j with
    | zero => simp [a, div_mul_cancel₀ _ (hb b le_rfl)]
    | succ j ih =>
      have e := congrArg (Polynomial.eval (b + j)) hid
      simp only [Polynomial.eval_mul, Polynomial.taylor_eval] at e
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hqj : q.eval (b + j) ≠ 0 := hb _ (by linarith)
      push_cast
      rw [← add_assoc]
      rw [ih] at e
      apply mul_right_cancel₀ hqj
      linear_combination -e
  have hpoly : p = Polynomial.C a * q := by
    have : p - Polynomial.C a * q = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply Set.infinite_of_injective_forall_mem (f := fun j : ℕ => b + j)
      · intro i j hij; simpa using hij
      · intro j; simp [hstep j]
    exact sub_eq_zero.1 this
  refine ⟨a, ?_⟩
  have h3 : c * pg q = cg a * pg q := by rw [h, hpoly, map_mul, pg_C]
  exact (pg_isUnit hq).mul_left_injective h3

/-- The germ of r k. -/
noncomputable def rg (k : ℕ) : G := gm (rr k)

lemma IsRat.rg' (k : ℕ) : IsRat (rg k) := by
  refine ⟨Polynomial.C (cc k), Polynomial.X ^ (k + 1), pow_ne_zero _ Polynomial.X_ne_zero, ?_⟩
  rw [rg, pg_apply, pg_apply, ← map_mul]
  apply gm_eq_iff.2
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Pi.mul_apply, rr, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hx.ne']
  have : (-1 - (k : ℤ)) + ((k + 1 : ℕ) : ℤ) = 0 := by push_cast; ring
  rw [this, zpow_zero, mul_one]

/-- The germ of ψ⁽ᵏ⁾. -/
noncomputable def psig (k : ℕ) : G := gm (iteratedDeriv k psi)

lemma sh_psig (k : ℕ) : sh (psig k) = psig k + rg k := by
  rw [psig, sh_gm, rg, ← map_add]
  apply gm_eq_iff.2
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact iteratedDeriv_psi_add_one k x hx

/-! ### 3. The pole argument: no rational g has g − sh g = Σ aₖ rₖ with some aₖ ≠ 0 -/

lemma poly_eventually_ne_nhdsGT {q : Polynomial ℝ} (hq : q ≠ 0) (a : ℝ) :
    ∀ᶠ z in 𝓝[>] (0 : ℝ), q.eval (z + a) ≠ 0 := by
  have hfin : {z : ℝ | q.eval (z + a) = 0}.Finite :=
    (Set.Finite.preimage (f := fun z : ℝ => z + a) (fun x _ y _ h => by simpa using h)
      (Polynomial.finite_setOfPred_isRoot hq)).subset fun z hz => hz
  have hT : ({z : ℝ | q.eval (z + a) = 0} \ {0}).Finite := hfin.subset sdiff_subset
  have hmem : ({z : ℝ | q.eval (z + a) = 0} \ {0})ᶜ ∈ 𝓝 (0 : ℝ) :=
    hT.isClosed.compl_mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with z hz hz0 hzero
  exact hz ⟨hzero, ne_of_gt (show (0 : ℝ) < z from hz0)⟩

lemma telescope (F s : ℕ → ℝ) (M : ℕ) (h : ∀ j < M, F j - F (j + 1) = s j) :
    F 0 - F M = ∑ j ∈ Finset.range M, s j :=
  (Finset.sum_range_sub' F M).symm.trans
    (Finset.sum_congr rfl fun j hj => h j (Finset.mem_range.1 hj))

lemma rr_continuousAt (k : ℕ) {w : ℝ} (hw : w ≠ 0) : ContinuousAt (rr k) w :=
  continuousAt_const.mul (continuousAt_zpow₀ w _ (Or.inl hw))

/-- The top coefficient vanishes. -/
lemma top_coeff_zero (n : ℕ) (β : ℕ → ℝ) {g : G} (hg : IsRat g)
    (h : g - sh g = ∑ k ∈ Finset.range (n + 1), cg (β k) * rg k) : β n = 0 := by
  obtain ⟨p, q, hq, hpq⟩ := hg
  -- the real function s
  set s : ℝ → ℝ := fun x => ∑ k ∈ Finset.range (n + 1), β k * rr k x with hs
  have hgG : g = gm (fun x => p.eval x / q.eval x) := by
    apply (pg_isUnit hq).mul_left_injective
    simp only
    rw [hpq, pg_apply, pg_apply, ← map_mul]
    apply gm_eq_iff.2
    filter_upwards [poly_eventually_ne hq] with x hx
    simp [hx]
  have h' : ∀ᶠ x in atTop, p.eval x / q.eval x - p.eval (x + 1) / q.eval (x + 1) = s x := by
    have e1 : gm (fun x => p.eval x / q.eval x - p.eval (x + 1) / q.eval (x + 1)) = g - sh g := by
      rw [hgG, sh_gm, ← map_sub]
      try rfl
    have e2 : gm s = ∑ k ∈ Finset.range (n + 1), cg (β k) * rg k := by
      have : s = ∑ k ∈ Finset.range (n + 1), ((fun _ => β k) * rr k) := by
        funext x; simp [hs, Finset.sum_apply]
      rw [this, map_sum]
      exact Finset.sum_congr rfl fun k _ => map_mul _ _ _
    exact gm_eq_iff.1 (by rw [e1, h, e2])
  -- the polynomial S with S(x) = x^(n+1) s(x)
  set S : Polynomial ℝ := ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (β k * cc k) * Polynomial.X ^ (n - k) with hSdef
  have hSeval : ∀ x, S.eval x = ∑ k ∈ Finset.range (n + 1), β k * cc k * x ^ (n - k) := by
    intro x; simp [hSdef, Polynomial.eval_finsetSum]
  have hxs : ∀ x : ℝ, x ≠ 0 → x ^ (n + 1) * s x = S.eval x := by
    intro x hx
    rw [hSeval]
    simp only [hs]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hpow : x ^ (n + 1) * x ^ (-1 - (k : ℤ)) = x ^ (n - k) := by
      rw [← zpow_natCast, ← zpow_add₀ hx, ← zpow_natCast]
      congr 1
      push_cast [Nat.cast_sub hk']
      ring
    simp only [rr]
    calc x ^ (n + 1) * (β k * (cc k * x ^ (-1 - (k : ℤ))))
        = β k * cc k * (x ^ (n + 1) * x ^ (-1 - (k : ℤ))) := by ring
      _ = β k * cc k * x ^ (n - k) := by rw [hpow]
  have hS0 : S.eval 0 = β n * cc n := by
    rw [hSeval, Finset.sum_eq_single n]
    · simp
    · intro k hk hkn
      have hk' : k < n := lt_of_le_of_ne (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hkn
      rw [zero_pow (by omega), mul_zero]
    · intro hn; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) hn
  -- the identity holds as a polynomial identity, hence at every real point
  set E : Polynomial ℝ := Polynomial.X ^ (n + 1) *
      (p * Polynomial.taylor 1 q - Polynomial.taylor 1 p * q) -
      q * Polynomial.taylor 1 q * S with hEdef
  have hEev : ∀ x, E.eval x = x ^ (n + 1) * (p.eval x * q.eval (x + 1) - p.eval (x + 1) * q.eval x)
      - q.eval x * q.eval (x + 1) * S.eval x := by
    intro x; simp [hEdef, Polynomial.taylor_eval]
  have hE0 : E = 0 := by
    apply poly_eq_zero_of_eventually
    filter_upwards [h', eventually_gt_atTop 0, poly_eventually_ne hq,
      tendsto_add_one.eventually (poly_eventually_ne hq)] with x hx hx0 hq0 hq1
    rw [hEev, ← hxs x hx0.ne']
    rw [div_sub_div _ _ hq0 hq1, div_eq_iff (mul_ne_zero hq0 hq1)] at hx
    linear_combination x ^ (n + 1) * hx
  have hpt : ∀ z : ℝ, z ≠ 0 → q.eval z ≠ 0 → q.eval (z + 1) ≠ 0 →
      p.eval z / q.eval z - p.eval (z + 1) / q.eval (z + 1) = s z := by
    intro z hz hq0 hq1
    have e := hEev z
    rw [hE0, Polynomial.eval_zero, ← hxs z hz] at e
    rw [div_sub_div _ _ hq0 hq1, div_eq_iff (mul_ne_zero hq0 hq1)]
    apply mul_left_cancel₀ (pow_ne_zero (n + 1) hz)
    linear_combination -e
  -- choose N with q(±N) ≠ 0
  obtain ⟨N, hN1, hqN, hqN'⟩ : ∃ N : ℕ, 1 ≤ N ∧ q.eval (N : ℝ) ≠ 0 ∧ q.eval (-(N : ℝ)) ≠ 0 := by
    have h1 := tendsto_natCast_atTop_atTop.eventually (poly_eventually_ne hq)
    have h2 : ∀ᶠ N : ℕ in atTop, q.eval (-(N : ℝ)) ≠ 0 :=
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).eventually
        (poly_eventually_ne_atBot hq)
    obtain ⟨N, hN⟩ := (h1.and (h2.and (eventually_ge_atTop 1))).exists
    exact ⟨N, hN.2.2, hN.1, hN.2.1⟩
  -- the telescoped identity near 0⁺
  set B : ℝ → ℝ := fun z => p.eval (z - N) / q.eval (z - N) - p.eval (z + N) / q.eval (z + N)
    - ∑ j ∈ (Finset.range (2 * N)).erase N, s (z - N + j) with hB
  have hnear : ∀ᶠ z in 𝓝[>] (0 : ℝ), z ^ (n + 1) * B z = S.eval z := by
    have hall : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ j ∈ Finset.range (2 * N + 1),
        q.eval (z + ((j : ℝ) - N)) ≠ 0 :=
      (Filter.eventually_all_finset _).2 fun j _ => poly_eventually_ne_nhdsGT hq _
    have hlt1 : ∀ᶠ z in 𝓝[>] (0 : ℝ), z < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [hall, hlt1, self_mem_nhdsWithin] with z hq' hz1 hz0
    have hz0' : (0 : ℝ) < z := hz0
    have hnz : ∀ j : ℕ, z - N + j ≠ 0 := by
      intro j
      rcases le_or_gt N j with hj | hj
      · have : (N : ℝ) ≤ j := by exact_mod_cast hj
        intro h0; linarith
      · have hj' : j + 1 ≤ N := hj
        have : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj'
        intro h0; linarith
    have htel := telescope (fun j => p.eval (z - N + j) / q.eval (z - N + j))
      (fun j => s (z - N + j)) (2 * N) (by
        intro j hj
        have hqa := hq' j (Finset.mem_range.2 (by omega))
        have hqb := hq' (j + 1) (Finset.mem_range.2 (by omega))
        have e1 : z + ((j : ℝ) - N) = z - N + j := by ring
        have e2 : z + (((j + 1 : ℕ) : ℝ) - N) = z - N + j + 1 := by push_cast; ring
        rw [e1] at hqa
        rw [e2] at hqb
        have e3 : z - (N : ℝ) + ((j + 1 : ℕ) : ℝ) = z - N + j + 1 := by push_cast; ring
        try simp only
        rw [e3]
        exact hpt _ (hnz j) hqa hqb)
    try simp only at htel
    have e4 : z - (N : ℝ) + ((0 : ℕ) : ℝ) = z - N := by simp
    have e5 : z - (N : ℝ) + ((2 * N : ℕ) : ℝ) = z + N := by push_cast; ring
    rw [e4, e5, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 (by omega : N < 2 * N))] at htel
    have e6 : z - (N : ℝ) + (N : ℝ) = z := by ring
    rw [e6] at htel
    rw [← hxs z hz0'.ne', hB]
    try simp only
    rw [htel]
    ring
  -- continuity at 0 of B
  have hBc : ContinuousAt B 0 := by
    have c1 : ContinuousAt (fun z : ℝ => p.eval (z - N) / q.eval (z - N)) 0 := by
      refine ContinuousAt.div ?_ ?_ ?_
      · exact (p.continuous.comp (continuous_sub_right _)).continuousAt
      · exact (q.continuous.comp (continuous_sub_right _)).continuousAt
      · rw [zero_sub]; exact hqN'
    have c2 : ContinuousAt (fun z : ℝ => p.eval (z + N) / q.eval (z + N)) 0 := by
      refine ContinuousAt.div ?_ ?_ ?_
      · exact (p.continuous.comp (continuous_id.add continuous_const)).continuousAt
      · exact (q.continuous.comp (continuous_id.add continuous_const)).continuousAt
      · rw [zero_add]; exact hqN
    have c3 : ContinuousAt (fun z : ℝ =>
        ∑ j ∈ (Finset.range (2 * N)).erase N, s (z - N + j)) 0 := by
      apply tendsto_finsetSum
      intro j hj
      have hjN : j ≠ N := Finset.ne_of_mem_erase hj
      have hw : (0 : ℝ) - N + j ≠ 0 := by
        intro h0
        apply hjN
        have : (j : ℝ) = N := by linarith
        exact_mod_cast this
      show ContinuousAt (fun z : ℝ => s (z - N + j)) 0
      have hcomp : ContinuousAt (fun z : ℝ => z - N + j) 0 := by fun_prop
      have hsc : ContinuousAt s ((0 : ℝ) - N + j) := by
        rw [hs]
        apply tendsto_finsetSum
        intro k _
        exact continuousAt_const.mul (rr_continuousAt k hw)
      exact ContinuousAt.comp (f := fun z : ℝ => z - N + j) hsc hcomp
    exact (c1.sub c2).sub c3
  have hlim1 : Tendsto (fun z => z ^ (n + 1) * B z) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have : Tendsto (fun z => z ^ (n + 1) * B z) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ (n + 1) * B 0)) :=
      ((continuous_pow (n + 1)).continuousAt.mul hBc).tendsto
    rw [zero_pow (by omega), zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun z => S.eval z) (𝓝[>] (0 : ℝ)) (𝓝 (S.eval 0)) :=
    (S.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim1' : Tendsto (fun z => S.eval z) (𝓝[>] (0 : ℝ)) (𝓝 0) := hlim1.congr' hnear
  have h00 := tendsto_nhds_unique hlim2 hlim1'
  rw [hS0] at h00
  exact (mul_eq_zero.1 h00).resolve_right (cc_ne_zero n)

lemma coeffs_zero : ∀ n : ℕ, ∀ (β : ℕ → ℝ) {g : G}, IsRat g →
    g - sh g = ∑ k ∈ Finset.range n, cg (β k) * rg k → ∀ k < n, β k = 0 := by
  intro n
  induction n with
  | zero => intro β g _ _ k hk; exact absurd hk (Nat.not_lt_zero _)
  | succ n ih =>
    intro β g hg h k hk
    have hn : β n = 0 := top_coeff_zero n β hg h
    have h' : g - sh g = ∑ k ∈ Finset.range n, cg (β k) * rg k := by
      rw [h, Finset.sum_range_succ, hn, cg_zero, zero_mul, add_zero]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact ih β hg h' k hk
    · exact hn

lemma coeffs_zero_finset (S : Finset ℕ) (α : ℕ → ℝ) {g : G} (hg : IsRat g)
    (h : g - sh g = ∑ i ∈ S, cg (α i) * rg i) : ∀ i ∈ S, α i = 0 := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, S ⊆ Finset.range n :=
    ⟨S.sup id + 1, fun i hi =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))⟩
  set β : ℕ → ℝ := fun i => if i ∈ S then α i else 0 with hβ
  have hsub := Finset.sum_subset hn (f := fun k => cg (β k) * rg k)
    (fun i _ hi => by simp [hβ, hi, cg_zero])
  have h' : g - sh g = ∑ k ∈ Finset.range n, cg (β k) * rg k := by
    rw [h, ← hsub]
    exact Finset.sum_congr rfl fun i hi => by simp [hβ, hi]
  intro i hi
  have := coeffs_zero n β hg h' i (Finset.mem_range.1 (hn hi))
  simpa [hβ, hi] using this

/-! ### 4. Polynomials over the germ ring -/

open MvPolynomial

/-- Polynomials in Y₀, Y₁, … with germ coefficients. -/
abbrev Pol := MvPolynomial ℕ G

/-- Polynomials with rational-germ coefficients. -/
def ratPoly : Subring Pol where
  carrier := {Q | ∀ m, IsRat (Q.coeff m)}
  mul_mem' := by
    intro a b ha hb m
    rw [coeff_mul]
    exact IsRat.sum _ fun x _ => (ha _).mul (hb _)
  one_mem' := by
    intro m
    classical
    rw [coeff_one]
    split_ifs
    exacts [IsRat.one, IsRat.zero]
  add_mem' := by intro a b ha hb m; rw [MvPolynomial.coeff_add]; exact (ha m).add (hb m)
  zero_mem' := by intro m; rw [MvPolynomial.coeff_zero]; exact IsRat.zero
  neg_mem' := by intro a ha m; rw [coeff_neg]; exact (ha m).neg

lemma mem_ratPoly {Q : Pol} : Q ∈ ratPoly ↔ ∀ m, IsRat (Q.coeff m) := Iff.rfl

lemma C_mem_ratPoly {c : G} (hc : IsRat c) : (C c : Pol) ∈ ratPoly := by
  rw [mem_ratPoly]
  intro m
  classical
  rw [coeff_C]
  split_ifs
  exacts [hc, IsRat.zero]

lemma X_mem_ratPoly (i : ℕ) : (X i : Pol) ∈ ratPoly := by
  rw [mem_ratPoly]
  intro m
  classical
  rw [coeff_X']
  split_ifs
  exacts [IsRat.one, IsRat.zero]

/-- Translation Yₖ ↦ Yₖ + rₖ. -/
noncomputable def tr : Pol →ₐ[G] Pol := aeval fun k => (X k + C (rg k) : Pol)

/-- The shift on polynomials: shift the coefficients, then translate. -/
noncomputable def Phi : Pol →+* Pol := (tr : Pol →ₐ[G] Pol).toRingHom.comp (MvPolynomial.map sh)

lemma tr_C (c : G) : tr (C c) = C c := by simp [tr, MvPolynomial.algebraMap_eq]

lemma Phi_C (c : G) : Phi (C c) = C (sh c) := by simp [Phi, tr_C]

lemma Phi_X (i : ℕ) : Phi (X i) = X i + C (rg i) := by simp [Phi, tr]

/-- Evaluation Yₖ ↦ ψ⁽ᵏ⁾. -/
noncomputable def evPsi : Pol →+* G := eval psig

lemma ev_Phi (Q : Pol) : evPsi (Phi Q) = sh (evPsi Q) := by
  have : evPsi.comp Phi = sh.comp evPsi := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [Phi_C, evPsi]
    · intro k; simp [Phi_X, evPsi, sh_psig]
  exact RingHom.congr_fun this Q

lemma pderiv_tr (i : ℕ) (Q : Pol) : pderiv i (tr Q) = tr (pderiv i Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => rw [tr_C, pderiv_C, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p k h =>
    have hX : pderiv i (tr (X k)) = tr (pderiv i (X k)) := by
      have e : tr (X k) = X k + C (rg k) := by simp [tr]
      rw [e, map_add, pderiv_C, add_zero]
      rcases eq_or_ne k i with rfl | hki
      · rw [pderiv_X_self, map_one]
      · rw [pderiv_X_of_ne hki, map_zero]
    rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, h, hX]

lemma pderiv_Phi (i : ℕ) (Q : Pol) : pderiv i (Phi Q) = Phi (pderiv i Q) := by
  show pderiv i (tr (MvPolynomial.map sh Q)) = tr (MvPolynomial.map sh (pderiv i Q))
  rw [pderiv_tr, pderiv_map]

lemma ratPoly_tr {Q : Pol} (hQ : Q ∈ ratPoly) : tr Q ∈ ratPoly := by
  rw [Q.as_sum, map_sum]
  refine Subring.sum_mem _ fun m _ => ?_
  rw [tr, aeval_monomial]
  refine Subring.mul_mem _ ?_ ?_
  · rw [MvPolynomial.algebraMap_eq]; exact C_mem_ratPoly (mem_ratPoly.1 hQ m)
  · rw [Finsupp.prod]
    exact Subring.prod_mem _ fun n _ => Subring.pow_mem _
      (Subring.add_mem _ (X_mem_ratPoly n) (C_mem_ratPoly (IsRat.rg' n))) _

lemma ratPoly_map {Q : Pol} (hQ : Q ∈ ratPoly) : MvPolynomial.map sh Q ∈ ratPoly := by
  rw [mem_ratPoly]; intro m; rw [coeff_map]; exact (mem_ratPoly.1 hQ m).sh'

lemma ratPoly_Phi {Q : Pol} (hQ : Q ∈ ratPoly) : Phi Q ∈ ratPoly := ratPoly_tr (ratPoly_map hQ)

lemma ratPoly_pderiv {Q : Pol} (hQ : Q ∈ ratPoly) (i : ℕ) : pderiv i Q ∈ ratPoly := by
  rw [mem_ratPoly]; intro m; rw [coeff_pderiv]
  exact (mem_ratPoly.1 hQ _).mul (IsRat.natCast_add_one _)

/-! #### Degrees -/

/-- Degree of a monomial. -/
def dg (m : ℕ →₀ ℕ) : ℕ := m.sum fun _ e => e

lemma dg_add_single (m : ℕ →₀ ℕ) (i : ℕ) : dg (m + Finsupp.single i 1) = dg m + 1 := by
  unfold dg
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

lemma dg_zero : dg 0 = 0 := by simp [dg]

lemma exists_split {m : ℕ →₀ ℕ} (hm : m ≠ 0) : ∃ i n, m = n + Finsupp.single i 1 := by
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hm (Finsupp.ext h)
  refine ⟨i, m - Finsupp.single i 1, ?_⟩
  ext j
  rcases eq_or_ne i j with rfl | h
  · rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
  · rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, if_neg h]; omega

lemma totalDegree_pderiv_le {Q : Pol} {D : ℕ} (h : Q.totalDegree ≤ D + 1) (i : ℕ) :
    (pderiv i Q).totalDegree ≤ D := by
  refine Finset.sup_le fun n hn => ?_
  rw [mem_support_iff, coeff_pderiv] at hn
  have hn' : n + Finsupp.single i 1 ∈ Q.support := by
    rw [mem_support_iff]; intro h0; apply hn; rw [h0, zero_mul]
  have h1 := le_totalDegree hn'
  change dg _ ≤ _ at h1
  rw [dg_add_single] at h1
  change dg n ≤ D
  omega

lemma eq_C_of_pderiv_zero {M : Pol} (h : ∀ j, pderiv j M = 0) : M = C (M.coeff 0) := by
  refine totalDegree_eq_zero_iff_eq_C.1 (Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_))
  change dg m ≤ 0
  by_contra hpos
  have hm0 : m ≠ 0 := by rintro rfl; exact hpos (by rw [dg_zero])
  obtain ⟨i, n, rfl⟩ := exists_split hm0
  have e := congrArg (fun P : Pol => P.coeff n) (h i)
  try simp only at e
  rw [coeff_pderiv, MvPolynomial.coeff_zero] at e
  rw [mem_support_iff] at hm
  exact hm ((natCast_add_one_isUnit _).mul_left_eq_zero.1 e)

/-- Translation only changes monomials of lower degree. -/
lemma tr_sub_low : ∀ D : ℕ, ∀ Q : Pol, Q.totalDegree ≤ D →
    ∀ m ∈ (tr Q - Q).support, dg m + 1 ≤ D := by
  intro D
  induction D with
  | zero =>
    intro Q hQ m hm
    exfalso
    have hc : Q = C (Q.coeff 0) := totalDegree_eq_zero_iff_eq_C.1 (by omega)
    rw [hc, tr_C, sub_self] at hm
    simp at hm
  | succ D ih =>
    intro Q hQ m hm
    by_cases hm0 : m = 0
    · subst hm0; rw [dg_zero]; omega
    obtain ⟨i, n, rfl⟩ := exists_split hm0
    rw [dg_add_single]
    have hn : n ∈ (tr (pderiv i Q) - pderiv i Q).support := by
      rw [← pderiv_tr, ← map_sub, mem_support_iff, coeff_pderiv]
      rw [mem_support_iff] at hm
      exact fun h0 => hm ((natCast_add_one_isUnit _).mul_left_eq_zero.1 h0)
    have := ih _ (totalDegree_pderiv_le hQ i) n hn
    omega

lemma coeff_tr_of_le {Q : Pol} {D : ℕ} (hQ : Q.totalDegree ≤ D) {m : ℕ →₀ ℕ} (hm : D ≤ dg m) :
    (tr Q).coeff m = Q.coeff m := by
  by_contra h
  have hmem : m ∈ (tr Q - Q).support := by
    rw [mem_support_iff, coeff_sub]; exact sub_ne_zero.2 h
  have := tr_sub_low D Q hQ m hmem
  omega

lemma totalDegree_tr_le (Q : Pol) : (tr Q).totalDegree ≤ Q.totalDegree := by
  refine Finset.sup_le fun m hm => ?_
  change dg m ≤ _
  by_contra h
  push_neg at h
  have e := coeff_tr_of_le (le_refl _) h.le
  rw [mem_support_iff, e] at hm
  exact hm (coeff_eq_zero_of_totalDegree_lt (d := m) h)

lemma totalDegree_map_sh_le (Q : Pol) : (MvPolynomial.map sh Q).totalDegree ≤ Q.totalDegree :=
  totalDegree_le_of_support_subset (support_map_subset sh Q)

lemma totalDegree_Phi_le (Q : Pol) : (Phi Q).totalDegree ≤ Q.totalDegree :=
  (totalDegree_tr_le _).trans (totalDegree_map_sh_le Q)

lemma coeff_Phi_top {Q : Pol} {m : ℕ →₀ ℕ} (hm : Q.totalDegree ≤ dg m) :
    (Phi Q).coeff m = sh (Q.coeff m) := by
  have e : Phi Q = tr (MvPolynomial.map sh Q) := rfl
  rw [e, coeff_tr_of_le ((totalDegree_map_sh_le Q).trans le_rfl) hm, coeff_map]

/-! ### 5. Step 1: a relation fixed by Phi -/

/-- `Q` is a relation: rational coefficients, nonzero, and Q(ψ, ψ′, …) = 0 near +∞. -/
def Van (Q : Pol) : Prop := Q ∈ ratPoly ∧ Q ≠ 0 ∧ evPsi Q = 0

/-- Number of monomials of top degree. -/
noncomputable def topCard (Q : Pol) : ℕ :=
  (Q.support.filter fun m => dg m = Q.totalDegree).card

lemma exists_fixed (h : ∃ Q, Van Q) : ∃ Q, Van Q ∧ Phi Q = Q := by
  classical
  have hD : ∃ D, ∃ Q, Van Q ∧ Q.totalDegree = D := by
    obtain ⟨Q, hQ⟩ := h; exact ⟨_, Q, hQ, rfl⟩
  have hDmin : ∀ Q, Van Q → Nat.find hD ≤ Q.totalDegree :=
    fun Q hQ => Nat.find_min' hD ⟨Q, hQ, rfl⟩
  have hS : ∃ s, ∃ Q, Van Q ∧ Q.totalDegree = Nat.find hD ∧ topCard Q = s := by
    obtain ⟨Q, hQ, hQD⟩ := Nat.find_spec hD
    exact ⟨_, Q, hQ, hQD, rfl⟩
  obtain ⟨Q0, hQ0, hQ0D, hQ0s⟩ := Nat.find_spec hS
  have hSmin : ∀ Q, Van Q → Q.totalDegree = Nat.find hD → Nat.find hS ≤ topCard Q :=
    fun Q hQ hd => Nat.find_min' hS ⟨Q, hQ, hd, rfl⟩
  -- a top monomial of Q0
  have hne : Q0.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]; exact hQ0.2.1
  obtain ⟨m0, hm0s, hm0max⟩ := Q0.support.exists_max_image dg hne
  have hm0deg : dg m0 = Q0.totalDegree :=
    le_antisymm (le_totalDegree hm0s) (Finset.sup_le fun m hm => hm0max m hm)
  -- normalise the coefficient at m0 to 1
  obtain ⟨u, hu, hur⟩ := (mem_ratPoly.1 hQ0.1 m0).exists_inv (mem_support_iff.1 hm0s)
  have huU : IsUnit u := IsUnit.of_mul_eq_one (Q0.coeff m0) (by rw [mul_comm]; exact hu)
  set Q := C u * Q0 with hQdef
  have hsupp : Q.support = Q0.support := by
    ext m; simp only [mem_support_iff, hQdef, coeff_C_mul, Ne, huU.mul_right_eq_zero]
  have hQdeg : Q.totalDegree = Q0.totalDegree := by
    unfold totalDegree; rw [hsupp]
  have hQtop : topCard Q = topCard Q0 := by
    unfold topCard; rw [hsupp, hQdeg]
  have hQvan : Van Q := by
    refine ⟨Subring.mul_mem _ (C_mem_ratPoly hur) hQ0.1, ?_, ?_⟩
    · intro h0
      apply hQ0.2.1
      rw [← support_eq_empty, ← hsupp, support_eq_empty]; exact h0
    · rw [hQdef, map_mul, hQ0.2.2, mul_zero]
  have hQm0 : Q.coeff m0 = 1 := by rw [hQdef, coeff_C_mul, mul_comm, hu]
  refine ⟨Q, hQvan, ?_⟩
  by_contra hne'
  set R := Phi Q - Q with hRdef
  have hRvan : Van R := by
    refine ⟨Subring.sub_mem _ (ratPoly_Phi hQvan.1) hQvan.1, sub_ne_zero.2 hne', ?_⟩
    rw [hRdef, map_sub, ev_Phi, hQvan.2.2, map_zero, sub_zero]
  have hRdeg_le : R.totalDegree ≤ Nat.find hD :=
    (totalDegree_sub _ _).trans (max_le ((totalDegree_Phi_le Q).trans (by omega)) (by omega))
  have hRdeg : R.totalDegree = Nat.find hD := le_antisymm hRdeg_le (hDmin R hRvan)
  have hsub : R.support.filter (fun m => dg m = R.totalDegree) ⊆
      (Q.support.filter fun m => dg m = Q.totalDegree).erase m0 := by
    intro m hm
    rw [Finset.mem_filter, mem_support_iff] at hm
    have hmd : Q.totalDegree ≤ dg m := by omega
    have hcR : R.coeff m = sh (Q.coeff m) - Q.coeff m := by
      rw [hRdef, coeff_sub, coeff_Phi_top hmd]
    rw [Finset.mem_erase, Finset.mem_filter, mem_support_iff]
    refine ⟨?_, ?_, by omega⟩
    · rintro rfl; apply hm.1; rw [hcR, hQm0, map_one, sub_self]
    · intro h0; apply hm.1; rw [hcR, h0, map_zero, sub_self]
  have hlt : topCard R < topCard Q := by
    calc topCard R ≤ ((Q.support.filter fun m => dg m = Q.totalDegree).erase m0).card :=
          Finset.card_le_card hsub
      _ < topCard Q := Finset.card_erase_lt_of_mem (by
          rw [Finset.mem_filter, hsupp, hQdeg]; exact ⟨hm0s, hm0deg⟩)
  have := hSmin R hRvan hRdeg
  omega

/-! ### 6. Step 2: an affine fixed point, and the contradiction -/

lemma no_fixed : ¬ ∃ L : Pol, L ∈ ratPoly ∧ Phi L = L ∧ 1 ≤ L.totalDegree := by
  classical
  intro hex
  have hD : ∃ D, ∃ L : Pol, (L ∈ ratPoly ∧ Phi L = L ∧ 1 ≤ L.totalDegree) ∧
      L.totalDegree = D := by
    obtain ⟨L, hL⟩ := hex; exact ⟨_, L, hL, rfl⟩
  obtain ⟨L, ⟨hLr, hLf, hL1⟩, hLD⟩ := Nat.find_spec hD
  have hmin : ∀ L' : Pol, (L' ∈ ratPoly ∧ Phi L' = L' ∧ 1 ≤ L'.totalDegree) →
      Nat.find hD ≤ L'.totalDegree := fun L' h => Nat.find_min' hD ⟨L', h, rfl⟩
  -- all partial derivatives are constants
  have hA : ∀ i, (pderiv i L).totalDegree = 0 := by
    intro i
    by_contra h
    have h1 := hmin (pderiv i L) ⟨ratPoly_pderiv hLr i, by rw [← pderiv_Phi, hLf], by omega⟩
    have h2 := totalDegree_pderiv_le (D := L.totalDegree - 1) (Q := L) (by omega) i
    omega
  obtain ⟨a, ha⟩ : ∃ a : ℕ → G, ∀ i, pderiv i L = C (a i) :=
    ⟨fun i => (pderiv i L).coeff 0, fun i => totalDegree_eq_zero_iff_eq_C.1 (hA i)⟩
  have ha_rat : ∀ i, IsRat (a i) := by
    intro i
    have := mem_ratPoly.1 (ratPoly_pderiv hLr i) 0
    rwa [ha i, coeff_C, if_pos rfl] at this
  have ha_sh : ∀ i, sh (a i) = a i := by
    intro i
    have e : (C (sh (a i)) : Pol) = C (a i) := by
      rw [← Phi_C, ← ha i, ← pderiv_Phi, hLf]
    have := congrArg (fun P : Pol => P.coeff 0) e
    simpa using this
  choose α hα using fun i => (ha_rat i).eq_const_of_sh (ha_sh i)
  -- L = g + Σ aᵢ Yᵢ
  set M := L - ∑ i ∈ L.vars, C (a i) * X i with hMdef
  have hM : ∀ j, pderiv j M = 0 := by
    intro j
    have hs : pderiv j (∑ i ∈ L.vars, C (a i) * X i) = if j ∈ L.vars then C (a j) else 0 := by
      rw [map_sum]
      simp [pderiv_C_mul, pderiv_X, Pi.single_apply]
    rw [hMdef, map_sub, hs]
    by_cases hj : j ∈ L.vars
    · rw [if_pos hj, ha j, sub_self]
    · rw [if_neg hj, sub_zero]; exact pderiv_eq_zero_of_notMem_vars hj
  have hMr : M ∈ ratPoly := Subring.sub_mem _ hLr (Subring.sum_mem _ fun i _ =>
    Subring.mul_mem _ (C_mem_ratPoly (ha_rat i)) (X_mem_ratPoly i))
  set g := M.coeff 0 with hg
  have hgr : IsRat g := mem_ratPoly.1 hMr 0
  have hLform : L = C g + ∑ i ∈ L.vars, C (a i) * X i := by
    have e := eq_C_of_pderiv_zero hM
    rw [← hg] at e
    rw [← e, hMdef, sub_add_cancel]
  -- apply Phi and evaluate at Y = 0
  have key := congrArg (MvPolynomial.eval (0 : ℕ → G)) hLf
  rw [hLform] at key
  simp only [map_add, map_sum, map_mul, Phi_C, Phi_X, eval_C, eval_X, Pi.zero_apply, zero_add,
    mul_zero, Finset.sum_const_zero, add_zero, ha_sh] at key
  have hrel : g - sh g = ∑ i ∈ L.vars, cg (α i) * rg i := by
    simp only [hα] at key
    linear_combination -key
  have hzero := coeffs_zero_finset L.vars α hgr hrel
  -- then L would be constant
  have hLc : L = C g := by
    conv_lhs => rw [hLform]
    rw [Finset.sum_eq_zero fun i hi => by rw [hα i, hzero i hi, cg_zero, map_zero, zero_mul],
      add_zero]
  have : L.totalDegree = 0 := by rw [hLc, totalDegree_C]
  omega

/-! ### 7. From a DA relation for ψ to a relation over the germs -/

/-- Put the real polynomial in x, Y₀, Y₁, … into `Pol` (x becomes its germ). -/
noncomputable def iota : MvPolynomial (Option ℕ) ℝ →+* Pol :=
  (MvPolynomial.map pg).comp (optionEquivRight ℝ ℕ).toRingEquiv.toRingHom

lemma iota_injective : Function.Injective iota :=
  (map_injective pg pg_injective).comp (optionEquivRight ℝ ℕ).injective

lemma iota_apply (P : MvPolynomial (Option ℕ) ℝ) :
    iota P = MvPolynomial.map pg (optionEquivRight ℝ ℕ P) := rfl

lemma ratPoly_iota (P : MvPolynomial (Option ℕ) ℝ) : iota P ∈ ratPoly := by
  rw [mem_ratPoly]
  intro m
  rw [iota_apply, coeff_map]
  exact IsRat.of_pg _

lemma ev_iota (P : MvPolynomial (Option ℕ) ℝ) :
    evPsi (iota P) = gm (fun x => MvPolynomial.eval
      (fun o : Option ℕ => o.elim x fun i => iteratedDeriv i psi x) P) := by
  have : evPsi.comp iota = gm.comp (Pi.ringHom fun x => MvPolynomial.eval
      (fun o : Option ℕ => o.elim x fun i => iteratedDeriv i psi x)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      show evPsi (iota (C r)) = gm (fun x => MvPolynomial.eval
        (fun o : Option ℕ => o.elim x fun i => iteratedDeriv i psi x) (C r))
      rw [iota_apply, optionEquivRight_C, map_C, evPsi, eval_C, pg_apply]
      congr 1
      funext x
      simp
    · intro o
      show evPsi (iota (X o)) = gm (fun x => MvPolynomial.eval
        (fun o : Option ℕ => o.elim x fun i => iteratedDeriv i psi x) (X o))
      cases o with
      | none =>
        rw [iota_apply, optionEquivRight_X_none, map_C, evPsi, eval_C, pg_apply]
        congr 1
        funext x
        simp
      | some i =>
        rw [iota_apply, optionEquivRight_X_some, map_X, evPsi, eval_X, psig]
        congr 1
        funext x
        simp
  exact RingHom.congr_fun this P

/-! ### 8. Hölder's theorem -/

/-- **F4b (Hölder).** ψ satisfies no algebraic differential equation near +∞. -/
theorem F4b_holds : F4b := by
  rintro ⟨P, hP, hev⟩
  have hvan : Van (iota P) := by
    refine ⟨ratPoly_iota P, fun h => hP (iota_injective (by rw [h, map_zero])), ?_⟩
    rw [ev_iota, ← map_zero gm]
    exact gm_eq_iff.2 (hev.mono fun x hx => hx)
  obtain ⟨Q, hQ, hfix⟩ := exists_fixed ⟨_, hvan⟩
  have hQ1 : 1 ≤ Q.totalDegree := by
    by_contra h
    have hc := totalDegree_eq_zero_iff_eq_C.1 (by omega : Q.totalDegree = 0)
    have h0 := hQ.2.2
    rw [hc] at h0
    simp only [evPsi, eval_C] at h0
    apply hQ.2.1
    rw [hc, h0, map_zero]
  exact no_fixed ⟨Q, hQ.1, hfix, hQ1⟩

end HarmonicLE

#print axioms HarmonicLE.F4b_holds
