/-
  Phase 2 of the Lean plan: the skeleton of the proof of Theorem 1.

  We prove `harmonic_no_LE_closed_form_of`: Theorem 1, exactly as stated in `LEFormula.lean`,
  from four named hypotheses. Each one is a true, published fact, and Phases 3–5 prove them:

    F1  (Hardy)   Every LE formula defined on a half-line is eventually = 0, > 0 or < 0.
    F3  (DA)      Every LE formula defined on a half-line is differentially algebraic.
    F4a (ψ ~ log) ψ(x+1) − log x → 0 as x → ∞.
    F4b (Hölder)  ψ is not differentially algebraic.

  Here ψ is Mathlib's `Complex.digamma`, restricted to the reals.

  The proof follows the note (Steps 1–5):
    1. g(x) = f(x+1) − f(x) − 1/(x+1) is again an LE formula and vanishes at all large integers.
       By F1 it vanishes on a whole half-line.
    2. So p(x) = f(x) − ψ(x+1) satisfies p(x+1) = p(x) there.
    3. p is constant: if p(x) < p(y), the LE formula f(t) − log t − c (c the midpoint) is
       negative at t = x+k and positive at t = y+k for all large k (by F4a), contradicting F1.
    4. So ψ(t) = f(t−1) − C for large t, and f(t−1) − C is an LE formula, hence DA by F3.
       That contradicts F4b.
-/
import LEFormula
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Algebra.MvPolynomial.Basic

namespace HarmonicLE

open Filter Topology

namespace Formula

/-- The value of a formula as a total function (junk value 0 where undefined). -/
noncomputable def toFun (e : Formula) (x : ℝ) : ℝ := (e.eval x).getD 0

lemma toFun_of_eval {e : Formula} {x v : ℝ} (h : e.eval x = some v) : e.toFun x = v := by
  simp [toFun, h]

lemma eval_of_isSome {e : Formula} {x : ℝ} (h : (e.eval x).isSome) :
    e.eval x = some (e.toFun x) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
  simp [toFun, hv]

/-- Substitute x + c for x. -/
def shiftBy (c : ℝ) : Formula → Formula
  | var => add var (const c)
  | const d => const d
  | add a b => add (shiftBy c a) (shiftBy c b)
  | mul a b => mul (shiftBy c a) (shiftBy c b)
  | neg a => neg (shiftBy c a)
  | inv a => inv (shiftBy c a)
  | exp a => exp (shiftBy c a)
  | log a => log (shiftBy c a)
  | root m a => root m (shiftBy c a)

lemma eval_shiftBy (c : ℝ) (e : Formula) (x : ℝ) :
    (shiftBy c e).eval x = e.eval (x + c) := by
  induction e <;> simp [shiftBy, eval, *]

/-! Evaluating compound formulas from the values of their parts. -/

lemma eval_var' (x : ℝ) : var.eval x = some x := rfl

lemma eval_const' (c x : ℝ) : (const c).eval x = some c := rfl

lemma eval_add_of {a b : Formula} {x u v : ℝ} (ha : a.eval x = some u) (hb : b.eval x = some v) :
    (add a b).eval x = some (u + v) := by
  simp [eval, ha, hb]

lemma eval_neg_of {a : Formula} {x u : ℝ} (ha : a.eval x = some u) :
    (neg a).eval x = some (-u) := by
  simp [eval, ha]

lemma eval_sub_of {a b : Formula} {x u v : ℝ} (ha : a.eval x = some u) (hb : b.eval x = some v) :
    (sub a b).eval x = some (u - v) := by
  rw [sub, eval_add_of ha (eval_neg_of hb), sub_eq_add_neg]

lemma eval_inv_of {a : Formula} {x u : ℝ} (ha : a.eval x = some u) (hu : u ≠ 0) :
    (inv a).eval x = some u⁻¹ := by
  simp [eval, ha, hu]

lemma eval_log_of {a : Formula} {x u : ℝ} (ha : a.eval x = some u) (hu : 0 < u) :
    (log a).eval x = some (Real.log u) := by
  simp [eval, ha, hu]

end Formula

open Formula

/-! ### The digamma function on the reals -/

/-- ψ on the reals: the real part of Mathlib's complex digamma function. -/
noncomputable def psi (x : ℝ) : ℝ := (Complex.digamma (x : ℂ)).re

lemma psi_add_one {x : ℝ} (hx : 0 < x) : psi (x + 1) = psi x + x⁻¹ := by
  have hs : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := by
    intro m h
    have h' := congrArg Complex.re h
    simp at h'
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  unfold psi
  rw [show ((x + 1 : ℝ) : ℂ) = (x : ℂ) + 1 by push_cast; ring,
    Complex.digamma_apply_add_one _ hs, Complex.add_re, ← Complex.ofReal_inv, Complex.ofReal_re]

/-! ### Differentially algebraic functions -/

/-- `f` is differentially algebraic near +∞: some nonzero real polynomial P in the variables
    x (index `none`) and y₀, y₁, y₂, … (index `some i`) vanishes at (x, f x, f' x, f'' x, …)
    for all large x. A polynomial only uses finitely many variables, so this is the usual
    "P(x, f, f', …, f⁽ʳ⁾) = 0 for some r". -/
def IsDANearTop (f : ℝ → ℝ) : Prop :=
  ∃ P : MvPolynomial (Option ℕ) ℝ, P ≠ 0 ∧
    ∀ᶠ x in atTop, MvPolynomial.eval (fun o : Option ℕ => o.elim x fun i => iteratedDeriv i f x) P = 0

/-- Being DA near +∞ only depends on the function on a half-line. -/
lemma IsDANearTop.congr {f g : ℝ → ℝ} {b : ℝ} (hf : IsDANearTop f) (hfg : ∀ x ≥ b, f x = g x) :
    IsDANearTop g := by
  obtain ⟨P, hP, hev⟩ := hf
  refine ⟨P, hP, ?_⟩
  filter_upwards [hev, eventually_gt_atTop b] with x hx hbx
  have hloc : f =ᶠ[𝓝 x] g := by
    filter_upwards [Ioi_mem_nhds hbx] with y hy using hfg y (le_of_lt (Set.mem_Ioi.1 hy))
  have hfun : (fun o : Option ℕ => o.elim x fun i => iteratedDeriv i f x) =
      (fun o : Option ℕ => o.elim x fun i => iteratedDeriv i g x) := by
    funext o
    cases o with
    | none => rfl
    | some i => exact (hloc.iteratedDeriv i).eq_of_nhds
  rw [← hfun]
  exact hx

/-! ### The four hypotheses -/

/-- **F1 (Hardy).** LE functions have an eventual sign. Proved in Phase 5
    (the LE germs form a Hardy field). -/
def F1 : Prop := ∀ e : Formula, e.DefinedNearTop →
  (∀ᶠ x in atTop, e.toFun x = 0) ∨ (∀ᶠ x in atTop, 0 < e.toFun x) ∨ (∀ᶠ x in atTop, e.toFun x < 0)

/-- **F3.** LE functions are differentially algebraic. Proved in Phase 3. -/
def F3 : Prop := ∀ e : Formula, e.DefinedNearTop → IsDANearTop e.toFun

/-- **F4a.** ψ(x+1) − log x → 0. Proved in Phase 4a. -/
def F4a : Prop := Tendsto (fun x => psi (x + 1) - Real.log x) atTop (𝓝 0)

/-- **F4b (Hölder).** ψ satisfies no algebraic differential equation. Proved in Phase 4b. -/
def F4b : Prop := ¬ IsDANearTop psi

/-! ### The skeleton -/

lemma exists_nat_ge (N : ℕ) (c : ℝ) : ∃ n : ℕ, N ≤ n ∧ c ≤ n :=
  ⟨max N ⌈c⌉₊, le_max_left _ _, (Nat.le_ceil c).trans (by exact_mod_cast le_max_right _ _)⟩

/-- **Theorem 1, from F1, F3, F4a, F4b.** Same conclusion as
    `harmonic_no_LE_closed_form` in `LEFormula.lean`. -/
theorem harmonic_no_LE_closed_form_of (hF1 : F1) (hF3 : F3) (hF4a : F4a) (hF4b : F4b)
    (e : Formula) (hdef : e.DefinedNearTop) :
    ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → e.eval (n : ℝ) = some (harmonic n : ℝ) := by
  rintro ⟨N, hN⟩
  obtain ⟨a, ha⟩ := hdef
  have hfe : ∀ x ≥ a, e.eval x = some (e.toFun x) :=
    fun x hx => eval_of_isSome (ha x (Set.mem_Ici.2 hx))
  -- Step 1. g(x) = f(x+1) − f(x) − 1/(x+1) vanishes on a half-line.
  let g : Formula := sub (sub (shiftBy 1 e) e) (inv (add var (const 1)))
  have hg : ∀ x ≥ max a 0, g.eval x = some (e.toFun (x + 1) - e.toFun x - (x + 1)⁻¹) := by
    intro x hx
    have hxa : a ≤ x := le_trans (le_max_left _ _) hx
    have hx0 : (0 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
    have hsh : (shiftBy 1 e).eval x = some (e.toFun (x + 1)) := by
      rw [eval_shiftBy]; exact hfe (x + 1) (by linarith)
    exact eval_sub_of (eval_sub_of hsh (hfe x hxa))
      (eval_inv_of (eval_add_of (eval_var' x) (eval_const' 1 x)) (by linarith : (0 : ℝ) < x + 1).ne')
  have hgdef : g.DefinedNearTop := ⟨max a 0, fun x hx => by rw [hg x (Set.mem_Ici.1 hx)]; rfl⟩
  have hint : ∀ n : ℕ, N ≤ n → max a 0 ≤ (n : ℝ) → g.toFun n = 0 := by
    intro n hNn han
    rw [toFun_of_eval (hg n han)]
    have han' : a ≤ (n : ℝ) := le_trans (le_max_left _ _) han
    have h0 := hN n hNn
    have h1 := hN (n + 1) (by omega)
    rw [hfe n han'] at h0
    push_cast at h1
    rw [hfe ((n : ℝ) + 1) (by linarith)] at h1
    simp only [Option.some.injEq] at h0 h1
    rw [h0, h1, harmonic_succ]
    push_cast
    ring
  have hg0 : ∃ b, ∀ x ≥ b, g.toFun x = 0 := by
    rcases hF1 g hgdef with h | h | h
    · exact eventually_atTop.1 h
    all_goals
      exfalso
      obtain ⟨b, hb⟩ := eventually_atTop.1 h
      obtain ⟨n, hn1, hn2⟩ := exists_nat_ge N (max (max a 0) b)
      have := hb n (le_trans (le_max_right _ _) hn2)
      rw [hint n hn1 (le_trans (le_max_left _ _) hn2)] at this
      exact lt_irrefl _ this
  obtain ⟨b, hb⟩ := hg0
  set b₁ := max b (max a 0) with hb₁
  have hb₁a : a ≤ b₁ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hb₁0 : (0 : ℝ) ≤ b₁ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hstep : ∀ x ≥ b₁, e.toFun (x + 1) = e.toFun x + (x + 1)⁻¹ := by
    intro x hx
    have h := hb x (le_trans (le_max_left _ _) hx)
    rw [toFun_of_eval (hg x (le_trans (le_max_right _ _) hx))] at h
    linarith
  -- Step 2. p(x) = f(x) − ψ(x+1) is 1-periodic on [b₁, ∞).
  have hper : ∀ x ≥ b₁, e.toFun (x + 1) - psi (x + 1 + 1) = e.toFun x - psi (x + 1) := by
    intro x hx
    rw [hstep x hx, psi_add_one (by linarith : (0 : ℝ) < x + 1)]
    ring
  have hperk : ∀ x ≥ b₁, ∀ k : ℕ,
      e.toFun (x + k) - psi (x + k + 1) = e.toFun x - psi (x + 1) := by
    intro x hx k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [show x + ((k + 1 : ℕ) : ℝ) = (x + k) + 1 by push_cast; ring,
        hper (x + k) (by linarith), ih]
  -- Step 3. p is constant on [b₁, ∞).
  have hlt : ∀ x ≥ b₁, ∀ y ≥ b₁, ¬ e.toFun x - psi (x + 1) < e.toFun y - psi (y + 1) := by
    intro x hx y hy hxy
    set px := e.toFun x - psi (x + 1) with hpx
    set py := e.toFun y - psi (y + 1) with hpy
    set c := (px + py) / 2 with hc
    set δ := (py - px) / 2 with hδ
    have hδpos : 0 < δ := by rw [hδ]; linarith
    let h : Formula := sub (sub e (log var)) (const c)
    have hh : ∀ t ≥ max a 1, h.eval t = some (e.toFun t - Real.log t - c) := by
      intro t ht
      have hta : a ≤ t := le_trans (le_max_left _ _) ht
      have ht0 : (0 : ℝ) < t := by linarith [le_max_right a 1]
      exact eval_sub_of (eval_sub_of (hfe t hta) (eval_log_of (eval_var' t) ht0)) (eval_const' c t)
    have hdefh : h.DefinedNearTop := ⟨max a 1, fun t ht => by rw [hh t (Set.mem_Ici.1 ht)]; rfl⟩
    have hup := (tendsto_order.1 hF4a).2 δ hδpos
    have hlo := (tendsto_order.1 hF4a).1 (-δ) (by linarith)
    have key : ∀ᶠ t in atTop, h.toFun t = e.toFun t - Real.log t - c ∧
        psi (t + 1) - Real.log t < δ ∧ -δ < psi (t + 1) - Real.log t := by
      filter_upwards [eventually_ge_atTop (max a 1), hup, hlo] with t ht h1 h2
      exact ⟨toFun_of_eval (hh t ht), h1, h2⟩
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 key
    -- h takes both signs arbitrarily far out.
    have hfar : ∀ T : ℝ, ∃ t₁ ≥ T, ∃ t₂ ≥ T, h.toFun t₁ < 0 ∧ 0 < h.toFun t₂ := by
      intro T
      obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, max T T₀ ≤ x + k ∧ max T T₀ ≤ y + k := by
        refine ⟨⌈max T T₀ - x⌉₊ + ⌈max T T₀ - y⌉₊, ?_, ?_⟩ <;> push_cast <;>
          linarith [Nat.le_ceil (max T T₀ - x), Nat.le_ceil (max T T₀ - y),
            (Nat.cast_nonneg _ : (0 : ℝ) ≤ ⌈max T T₀ - x⌉₊),
            (Nat.cast_nonneg _ : (0 : ℝ) ≤ ⌈max T T₀ - y⌉₊)]
      obtain ⟨e1, u1, -⟩ := hT₀ (x + k) (le_trans (le_max_right _ _) hk1)
      obtain ⟨e2, -, l2⟩ := hT₀ (y + k) (le_trans (le_max_right _ _) hk2)
      have hx' := hperk x hx k
      have hy' := hperk y hy k
      refine ⟨x + k, le_trans (le_max_left _ _) hk1, y + k, le_trans (le_max_left _ _) hk2, ?_, ?_⟩
      · rw [e1]; linarith
      · rw [e2]; linarith
    rcases hF1 h hdefh with hs | hs | hs
    · obtain ⟨T, hT⟩ := eventually_atTop.1 hs
      obtain ⟨t₁, ht₁, -, -, hneg, -⟩ := hfar T
      have := hT t₁ ht₁
      linarith
    · obtain ⟨T, hT⟩ := eventually_atTop.1 hs
      obtain ⟨t₁, ht₁, -, -, hneg, -⟩ := hfar T
      have := hT t₁ ht₁
      linarith
    · obtain ⟨T, hT⟩ := eventually_atTop.1 hs
      obtain ⟨-, -, t₂, ht₂, -, hpos⟩ := hfar T
      have := hT t₂ ht₂
      linarith
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x ≥ b₁, e.toFun x - psi (x + 1) = C :=
    ⟨e.toFun b₁ - psi (b₁ + 1), fun x hx =>
      le_antisymm (not_lt.1 (hlt b₁ le_rfl x hx)) (not_lt.1 (hlt x hx b₁ le_rfl))⟩
  -- Step 4. ψ(t) = f(t − 1) − C is an LE function, so it is DA: contradiction.
  let h₂ : Formula := sub (shiftBy (-1) e) (const C)
  have hh₂ : ∀ t ≥ a + 1, h₂.eval t = some (e.toFun (t + -1) - C) := by
    intro t ht
    have hsh : (shiftBy (-1) e).eval t = some (e.toFun (t + -1)) := by
      rw [eval_shiftBy]; exact hfe (t + -1) (by linarith)
    exact eval_sub_of hsh (eval_const' C t)
  have hDA : IsDANearTop h₂.toFun :=
    hF3 h₂ ⟨a + 1, fun t ht => by rw [hh₂ t (Set.mem_Ici.1 ht)]; rfl⟩
  apply hF4b
  refine hDA.congr (b := max (a + 1) (b₁ + 1)) ?_
  intro t ht
  have ht1 : a + 1 ≤ t := le_trans (le_max_left _ _) ht
  have ht2 : b₁ + 1 ≤ t := le_trans (le_max_right _ _) ht
  have hCt := hC (t + -1) (by linarith)
  rw [toFun_of_eval (hh₂ t ht1)]
  rw [show t + -1 + 1 = t by ring] at hCt
  linarith

/-- Sanity check: the skeleton's conclusion is literally the statement of Theorem 1. -/
example (hF1 : F1) (hF3 : F3) (hF4a : F4a) (hF4b : F4b) (e : Formula) (hdef : e.DefinedNearTop) :
    ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → e.eval (n : ℝ) = some (harmonic n : ℝ) :=
  harmonic_no_LE_closed_form_of hF1 hF3 hF4a hF4b e hdef

end HarmonicLE

#print axioms HarmonicLE.harmonic_no_LE_closed_form_of
