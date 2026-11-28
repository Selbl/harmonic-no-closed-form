/-
  Two extensions of Theorem A (`TheoremA.lean`).

  (1) Remark A(1): the holes may be filled with values of finitely many LE functions of n
      (for example cos(πn)·eⁿ), not only with finitely many constants.
        `HarmonicLE.TheoremAPlus.harmonic_not_LE_with_LE_parts`

  (2) Theorem A for n! in place of H_n (Remark A(2), Question "n!"):
        `HarmonicLE.TheoremAPlus.factorial_not_LE_with_LE_parts`
        `HarmonicLE.TheoremAPlus.factorial_not_LE_with_finite_parts`

  Proof of (2). The finite-branch argument of `TheoremA.lean` gives, for one LE formula e,
  e(t+p) = (t+1)⋯(t+p)·e(t) on a ray, with e not eventually 0. Up to sign e > 0, so g = log e is LE
  and g(t+p) = g(t) + Σ log(t+i). Its derivative ℓ = g′ lies in the Hardy field of g and satisfies
  ℓ(t+p) = ℓ(t) + Σ 1/(t+i), the period equation of Theorem A. The midpoint argument then makes
  ℓ(t) − ψ(t+1) constant, so ψ is a rational function of a derivative-closed finite set inside a
  Hardy field, hence DA, contradicting Hölder (F4b). Everything uses the Hardy-field tower of
  `DA.lean` and F1, F4a, F4b; no new hypotheses.
-/
import TheoremA

namespace HarmonicLE

namespace TheoremAPlus

open Filter Topology Formula TheoremA

/-! ### Filling holes with formulas -/

namespace HFormula

variable {r : ℕ}

/-- Replace every hole `i` by the formula `fs i`. -/
def substF (fs : Fin r → Formula) : TheoremA.HFormula r → Formula
  | .var => Formula.var
  | .const c => Formula.const c
  | .hole i => fs i
  | .add a b => Formula.add (substF fs a) (substF fs b)
  | .mul a b => Formula.mul (substF fs a) (substF fs b)
  | .neg a => Formula.neg (substF fs a)
  | .inv a => Formula.inv (substF fs a)
  | .exp a => Formula.exp (substF fs a)
  | .log a => Formula.log (substF fs a)
  | .root m a => Formula.root m (substF fs a)

lemma eval_substF (fs : Fin r → Formula) (v : Fin r → ℝ) (x : ℝ)
    (hv : ∀ i, (fs i).eval x = some (v i)) (e : TheoremA.HFormula r) :
    (substF fs e).eval x = e.eval v x := by
  induction e <;> simp [substF, TheoremA.HFormula.eval, Formula.eval, *]

end HFormula

/-- **Remark A(1) in Lean.** Fill the holes with sequences `G i` such that, for large n, `G i n` is
    the value at n of one of finitely many LE formulas. The result is not H_n for all large n. -/
theorem harmonic_not_LE_with_LE_parts {r : ℕ} (e : TheoremA.HFormula r) (G : Fin r → ℕ → ℝ)
    (hG : ∀ i, ∃ S : Finset Formula, ∀ᶠ n : ℕ in atTop, ∃ f ∈ S, f.eval (n : ℝ) = some (G i n)) :
    ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → e.eval (fun i => G i n) (n : ℝ) = some (harmonic n : ℝ) := by
  classical
  rintro ⟨N, hN⟩
  choose S hS using hG
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (eventually_all.2 hS)
  refine thmA_finite_branch
    (fun ε : ((i : Fin r) → S i) => HFormula.substF (fun i => (ε i : Formula)) e) (max N N₁)
    fun n hn => ?_
  have h := fun i => hN₁ n (le_of_max_le_right hn) i
  choose f hfS hf using h
  refine ⟨fun i => ⟨f i, hfS i⟩, ?_⟩
  rw [HFormula.eval_substF _ (fun i => G i n) _ hf]
  exact hN n (le_of_max_le_left hn)

/-! ### Theorem A for n!: the period lemma -/

lemma log_mem_hardy : ∃ K : Subring (ℝ → ℝ), IsHardy K ∧ Real.log ∈ K := by
  have hdef : ∀ᶠ x in atTop, ((Formula.log Formula.var).eval x).isSome := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [eval_log_of (eval_var' x) hx]; rfl
  obtain ⟨K, hK, -, hmem⟩ := exists_hardy_of (Formula.log Formula.var) constField
    isHardy_constField hdef
  refine ⟨K, hK, hK.congr hmem ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact toFun_of_eval (eval_log_of (eval_var' x) hx)

/-- The period lemma for n!, for an eventually positive LE formula. -/
theorem fact_no_period_pos (e : Formula) (he : ∀ᶠ x in atTop, (e.eval x).isSome)
    (hpos : ∀ᶠ x in atTop, 0 < e.toFun x) (p : ℕ) (hp : 1 ≤ p)
    (hper : ∀ᶠ t in atTop,
      e.toFun (t + p) = (∏ i ∈ Finset.range p, (t + i + 1)) * e.toFun t) : False := by
  classical
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  -- g = log e
  let g : Formula := Formula.log e
  have hgv : ∀ᶠ x in atTop, g.eval x = some (Real.log (e.toFun x)) := by
    filter_upwards [he, hpos] with x hx hx'
    exact eval_log_of (eval_of_isSome hx) hx'
  have hgdef : ∀ᶠ x in atTop, (g.eval x).isSome := hgv.mono fun x hx => by rw [hx]; rfl
  have hgfun : ∀ᶠ x in atTop, g.toFun x = Real.log (e.toFun x) :=
    hgv.mono fun x hx => toFun_of_eval hx
  -- a Hardy field containing log, then the tower of g over it
  obtain ⟨K, hK, hlogK⟩ := log_mem_hardy
  obtain ⟨L, S, hL, hKL, hSL, hSd, hg⟩ := exists_tower g K hK hgdef
  have hSL' : (↑S : Set (ℝ → ℝ)) ⊆ L := fun s hs => hSL s hs
  have hgL : g.toFun ∈ L := hg.mem hL hSL'
  set ℓ := deriv g.toFun with hℓdef
  have hℓL : ℓ ∈ L := hL.deriv_mem hgL
  have hlogL : Real.log ∈ L := hKL hlogK
  have hdg : ∀ᶠ x in atTop, HasDerivAt g.toFun (ℓ x) x := hL.hasDeriv hgL
  -- g(t+p) = g(t) + Σ log(t+i+1)
  have hgper : ∀ᶠ t in atTop,
      g.toFun (t + p) = g.toFun t + ∑ i ∈ Finset.range p, Real.log (t + i + 1) := by
    obtain ⟨a, ha⟩ := eventually_atTop.1 hgfun
    obtain ⟨a', ha'⟩ := eventually_atTop.1 hpos
    filter_upwards [hper, eventually_ge_atTop a, eventually_ge_atTop a',
      eventually_ge_atTop (0 : ℝ)] with t ht h1 h2 h3
    have hne : ∀ i ∈ Finset.range p, (t + i + 1 : ℝ) ≠ 0 := by
      intro i _
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      exact (by linarith : (0 : ℝ) < t + i + 1).ne'
    have hprod : (∏ i ∈ Finset.range p, (t + i + 1 : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 hne
    rw [ha (t + p) (by linarith), ha t h1, ht, Real.log_mul hprod (ha' t h2).ne',
      Real.log_prod hne]
    ring
  -- ℓ(t+p) = ℓ(t) + Σ 1/(t+i+1)
  have hℓper : ∀ᶠ t in atTop, ℓ (t + p) = ℓ t + ∑ i ∈ Finset.range p, (t + i + 1)⁻¹ := by
    have hD := deriv_eventuallyEq (f := fun t => g.toFun (t + p))
      (g := fun t => g.toFun t + ∑ i ∈ Finset.range p, Real.log (t + i + 1)) hgper
    obtain ⟨a, ha⟩ := eventually_atTop.1 hdg
    filter_upwards [hD, eventually_ge_atTop a, eventually_ge_atTop (0 : ℝ)] with t ht h1 h2
    have d1 : HasDerivAt (fun t => g.toFun (t + p)) (ℓ (t + p)) t :=
      HasDerivAt.comp_add_const t (p : ℝ) (ha (t + p) (by linarith))
    have dlog : ∀ i ∈ Finset.range p,
        HasDerivAt (fun t : ℝ => Real.log (t + i + 1)) (t + i + 1)⁻¹ t := by
      intro i _
      have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have h0 : (t + i + 1 : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < t + i + 1).ne'
      have := (((hasDerivAt_id' t).add_const (i : ℝ)).add_const 1).log h0
      rw [one_div] at this
      exact this
    have d2 : HasDerivAt (fun t => g.toFun t + ∑ i ∈ Finset.range p, Real.log (t + i + 1))
        (ℓ t + ∑ i ∈ Finset.range p, (t + i + 1)⁻¹) t :=
      (ha t h1).add (by
        have hs := HasDerivAt.sum (A := fun (i : ℕ) (t : ℝ) => Real.log (t + i + 1)) dlog
        rwa [Finset.sum_fn] at hs)
    rw [← d1.deriv, ← d2.deriv]
    exact ht
  -- q(x) = ℓ(x) − ψ(x+1) is p-periodic on a ray
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 hℓper
  set b := max b₀ 0 with hbdef
  have hbb : b₀ ≤ b := le_max_left _ _
  have hb0 : (0 : ℝ) ≤ b := le_max_right _ _
  have hq : ∀ x ≥ b, ℓ (x + p) - psi (x + p + 1) = ℓ x - psi (x + 1) := by
    intro x hx
    rw [hb₀ x (le_trans hbb hx), thmA_psi_add_nat (le_trans hb0 hx) p]
    ring
  have hqk : ∀ x ≥ b, ∀ k : ℕ, ℓ (x + k * p) - psi (x + k * p + 1) = ℓ x - psi (x + 1) := by
    intro x hx k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : (0 : ℝ) ≤ k * p := by positivity
      rw [show x + ((k + 1 : ℕ) : ℝ) * p = (x + k * p) + p by push_cast; ring,
        hq (x + k * p) (by linarith), ih]
  -- q is constant (midpoint argument, as in `thmA_no_period`)
  have hlt : ∀ x ≥ b, ∀ y ≥ b, ¬ ℓ x - psi (x + 1) < ℓ y - psi (y + 1) := by
    intro x hx y hy hxy
    set px := ℓ x - psi (x + 1) with hpx
    set py := ℓ y - psi (y + 1) with hpy
    set c := (px + py) / 2 with hc
    set δ := (py - px) / 2 with hδ
    have hδpos : 0 < δ := by rw [hδ]; linarith
    let h : ℝ → ℝ := fun t => ℓ t - Real.log t - c
    have hhL : h ∈ L :=
      hL.congr (sub_mem (sub_mem hℓL hlogL) (hL.const_mem c)) (Eventually.of_forall fun _ => rfl)
    have hup := (tendsto_order.1 F4a_holds).2 δ hδpos
    have hlo := (tendsto_order.1 F4a_holds).1 (-δ) (by linarith)
    have key : ∀ᶠ t in atTop, psi (t + 1) - Real.log t < δ ∧ -δ < psi (t + 1) - Real.log t := by
      filter_upwards [hup, hlo] with t h1 h2
      exact ⟨h1, h2⟩
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 key
    have hfar : ∀ T : ℝ, ∃ t₁ ≥ T, ∃ t₂ ≥ T, h t₁ < 0 ∧ 0 < h t₂ := by
      intro T
      set K' := max T T₀ with hK'
      obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, K' ≤ x + k * p ∧ K' ≤ y + k * p := by
        have hkp := le_mul_of_one_le_right
          (Nat.cast_nonneg _ : (0 : ℝ) ≤ ((⌈K' - x⌉₊ + ⌈K' - y⌉₊ : ℕ) : ℝ)) hp1
        have hcx := Nat.le_ceil (K' - x)
        have hcy := Nat.le_ceil (K' - y)
        have hnx : (0 : ℝ) ≤ (⌈K' - x⌉₊ : ℝ) := Nat.cast_nonneg _
        have hny : (0 : ℝ) ≤ (⌈K' - y⌉₊ : ℝ) := Nat.cast_nonneg _
        refine ⟨⌈K' - x⌉₊ + ⌈K' - y⌉₊, ?_, ?_⟩ <;> push_cast at hkp ⊢ <;> linarith
      obtain ⟨u1, -⟩ := hT₀ (x + k * p) (le_trans (le_max_right _ _) hk1)
      obtain ⟨-, l2⟩ := hT₀ (y + k * p) (le_trans (le_max_right _ _) hk2)
      have hx' := hqk x hx k
      have hy' := hqk y hy k
      refine ⟨x + k * p, le_trans (le_max_left _ _) hk1, y + k * p, le_trans (le_max_left _ _) hk2,
        ?_, ?_⟩
      · show ℓ (x + k * p) - Real.log (x + k * p) - c < 0
        linarith
      · show 0 < ℓ (y + k * p) - Real.log (y + k * p) - c
        linarith
    rcases hL.trich hhL with hs | hs | hs
    · obtain ⟨T, hT⟩ := eventually_atTop.1 hs
      obtain ⟨t₁, ht₁, -, -, hneg, -⟩ := hfar T
      have := hT t₁ ht₁
      linarith
    · obtain ⟨T, hT⟩ := eventually_atTop.1 hs
      obtain ⟨t₁, ht₁, -, -, hneg, -⟩ := hfar T
      have := hT t₁ ht₁
      linarith
    · obtain ⟨T, hT⟩ := eventually_atTop.1 hs
      obtain ⟨-, -, t₂, ht₂, -, hpos'⟩ := hfar T
      have := hT t₂ ht₂
      linarith
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x ≥ b, ℓ x - psi (x + 1) = C :=
    ⟨ℓ b - psi (b + 1), fun x hx =>
      le_antisymm (not_lt.1 (hlt b le_rfl x hx)) (not_lt.1 (hlt x hx b le_rfl))⟩
  -- ψ(s) = ℓ(s − 1) − C is DA: use the tower of g₁ = log(e(x − 1)).
  let g₁ : Formula := Formula.log (shiftBy (-1) e)
  have hg₁v : ∀ᶠ s in atTop, g₁.eval s = some (g.toFun (s + -1)) := by
    obtain ⟨a, ha⟩ := eventually_atTop.1 ((he.and hpos).and hgfun)
    filter_upwards [eventually_ge_atTop (a + 1)] with s hs
    obtain ⟨⟨h1, h2⟩, h3⟩ := ha (s + -1) (by linarith)
    have hsh : (shiftBy (-1) e).eval s = some (e.toFun (s + -1)) := by
      rw [eval_shiftBy]; exact eval_of_isSome h1
    rw [h3]
    exact eval_log_of hsh h2
  have hg₁def : ∀ᶠ s in atTop, (g₁.eval s).isSome := hg₁v.mono fun s hs => by rw [hs]; rfl
  have hg₁fun : g₁.toFun =ᶠ[atTop] fun s => g.toFun (s + -1) :=
    hg₁v.mono fun s hs => toFun_of_eval hs
  obtain ⟨L₁, S₁, hL₁, -, hS₁L, hS₁d, hg₁⟩ := exists_tower g₁ constField isHardy_constField hg₁def
  have hS₁L' : (↑S₁ : Set (ℝ → ℝ)) ⊆ L₁ := fun s hs => hS₁L s hs
  have hS₁d' : ∀ s ∈ (↑S₁ : Set (ℝ → ℝ)), InRat ↑S₁ (deriv s) := fun s hs => hS₁d s hs
  have hInR : InRat ↑S₁ (deriv g₁.toFun + fun _ => -C) :=
    InRat.add (InRat.deriv' hL₁ hS₁L' hS₁d' hg₁) (InRat.const (-C))
  have hDA := isDA_of_inRat hL₁ hS₁L hS₁d hInR
  have hd1 : ∀ᶠ s in atTop, deriv g₁.toFun s = ℓ (s + -1) := by
    obtain ⟨a, ha⟩ := eventually_atTop.1 hdg
    filter_upwards [deriv_eventuallyEq hg₁fun, eventually_ge_atTop (a + 1)] with s hs hsa
    rw [hs]
    exact (HasDerivAt.comp_add_const s (-1 : ℝ) (ha (s + -1) (by linarith))).deriv
  obtain ⟨B, hB⟩ := eventually_atTop.1 hd1
  apply F4b_holds
  refine hDA.congr (b := max B (b + 1)) ?_
  intro s hs
  have hsB : B ≤ s := le_trans (le_max_left _ _) hs
  have hsb : b + 1 ≤ s := le_trans (le_max_right _ _) hs
  have hCs := hC (s + -1) (by linarith)
  rw [show s + -1 + 1 = s by ring] at hCs
  show deriv g₁.toFun s + -C = psi s
  rw [hB s hsB]
  linarith

/-- **The period lemma for n!.** No LE formula `e`, not eventually 0, satisfies
    `e(t+p) = (t+1)⋯(t+p)·e(t)` on a ray, for `p ≥ 1`. -/
theorem fact_no_period (e : Formula) (he : ∀ᶠ x in atTop, (e.eval x).isSome)
    (hnz : ¬ ∀ᶠ x in atTop, e.toFun x = 0) (p : ℕ) (hp : 1 ≤ p)
    (hper : ∀ᶠ t in atTop,
      e.toFun (t + p) = (∏ i ∈ Finset.range p, (t + i + 1)) * e.toFun t) : False := by
  rcases F1_holds e (thmA_dnt_of he) with h0 | hpos | hneg
  · exact hnz h0
  · exact fact_no_period_pos e he hpos p hp hper
  · have hnv : ∀ᶠ x in atTop, (Formula.neg e).eval x = some (-e.toFun x) :=
      he.mono fun x hx => eval_neg_of (eval_of_isSome hx)
    have hnf : ∀ᶠ x in atTop, (Formula.neg e).toFun x = -e.toFun x :=
      hnv.mono fun x hx => toFun_of_eval hx
    refine fact_no_period_pos (Formula.neg e) (hnv.mono fun x hx => by rw [hx]; rfl) ?_ p hp ?_
    · filter_upwards [hnf, hneg] with x h1 h2
      rw [h1]; linarith
    · obtain ⟨a, ha⟩ := eventually_atTop.1 hnf
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
      filter_upwards [hper, eventually_ge_atTop a] with t ht hta
      rw [ha (t + p) (by linarith), ha t hta, ht]
      ring

/-! ### Theorem A for n!: the finite-branch lemma -/

/-- `stepFact a b` is the LE formula b(t+1) − (t+1)·a(t). -/
def stepFact (a b : Formula) : Formula :=
  Formula.sub (shiftBy 1 b) (Formula.mul (Formula.add Formula.var (Formula.const 1)) a)

lemma eval_stepFact {a b : Formula} {t u v : ℝ} (ha : a.eval t = some u)
    (hb : b.eval (t + 1) = some v) :
    (stepFact a b).eval t = some (v - (t + 1) * u) := by
  have hsh : (shiftBy 1 b).eval t = some v := by rw [eval_shiftBy]; exact hb
  exact eval_sub_of hsh (Formula.eval_mul_of (eval_add_of (eval_var' t) (eval_const' 1 t)) ha)

/-- **Finite-branch lemma for n!.** For finitely many LE formulas `E i`, it is not true that for
    every large n some `E i` takes the value n! at n. -/
theorem fact_finite_branch {ι : Type*} [Finite ι] (E : ι → Formula) (N : ℕ)
    (hN : ∀ n : ℕ, N ≤ n → ∃ i, (E i).eval (n : ℝ) = some (n.factorial : ℝ)) : False := by
  have hN' : ∀ m : ℕ, ∃ i, (E i).eval ((N + m : ℕ) : ℝ) = some ((N + m).factorial : ℝ) :=
    fun m => hN (N + m) (Nat.le_add_right N m)
  choose k hk using hN'
  have hstep : ∀ m, (stepFact (E (k m)) (E (k (m + 1)))).eval ((N + m : ℕ) : ℝ) = some 0 := by
    intro m
    have h1 := hk (m + 1)
    rw [show ((N + (m + 1) : ℕ) : ℝ) = ((N + m : ℕ) : ℝ) + 1 by push_cast; ring] at h1
    rw [eval_stepFact (hk m) h1, show N + (m + 1) = (N + m) + 1 from rfl, Nat.factorial_succ]
    congr 1
    push_cast
    ring
  -- Indices whose formula is eventually undefined are used only finitely often.
  have hidx : ∀ i, ∀ᶠ m in atTop, (∀ᶠ x in atTop, ((E i).eval x).isSome) ∨ k m ≠ i := by
    intro i
    rcases thmA_dichotomy (E i) with h | h
    · exact Eventually.of_forall fun _ => Or.inl h
    · obtain ⟨a, ha⟩ := eventually_atTop.1 h
      filter_upwards [eventually_ge_atTop ⌈a⌉₊] with m hm
      right
      intro hki
      subst hki
      have := ha ((N + m : ℕ) : ℝ) (thmA_cast_le hm)
      rw [hk m] at this
      exact Option.some_ne_none _ this
  -- Indices whose formula is eventually 0 are used only finitely often.
  have hzero : ∀ i, ∀ᶠ m in atTop, (¬ ∀ᶠ x in atTop, (E i).toFun x = 0) ∨ k m ≠ i := by
    intro i
    by_cases h : ∀ᶠ x in atTop, (E i).toFun x = 0
    · obtain ⟨a, ha⟩ := eventually_atTop.1 h
      filter_upwards [eventually_ge_atTop ⌈a⌉₊] with m hm
      right
      intro hki
      subst hki
      have h1 := ha ((N + m : ℕ) : ℝ) (thmA_cast_le hm)
      rw [toFun_of_eval (hk m)] at h1
      exact (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (N + m))) h1
    · exact Eventually.of_forall fun _ => Or.inl h
  -- Bad pairs are used only finitely often.
  have hpair : ∀ i j, ∀ᶠ m in atTop,
      (∀ᶠ x in atTop, (stepFact (E i) (E j)).eval x = some 0) ∨ ¬ (k m = i ∧ k (m + 1) = j) := by
    intro i j
    rcases thmA_dichotomy (stepFact (E i) (E j)) with h | h
    · rcases thmA_sign_cases h with hs | hs | hs
      · exact Eventually.of_forall fun _ => Or.inl hs
      · obtain ⟨a, ha⟩ := eventually_atTop.1 hs
        filter_upwards [eventually_ge_atTop ⌈a⌉₊] with m hm
        right
        rintro ⟨h1, h2⟩
        subst h1 h2
        obtain ⟨u, hu, hpos⟩ := ha ((N + m : ℕ) : ℝ) (thmA_cast_le hm)
        rw [hstep m] at hu
        have := Option.some.inj hu
        linarith
      · obtain ⟨a, ha⟩ := eventually_atTop.1 hs
        filter_upwards [eventually_ge_atTop ⌈a⌉₊] with m hm
        right
        rintro ⟨h1, h2⟩
        subst h1 h2
        obtain ⟨u, hu, hneg⟩ := ha ((N + m : ℕ) : ℝ) (thmA_cast_le hm)
        rw [hstep m] at hu
        have := Option.some.inj hu
        linarith
    · obtain ⟨a, ha⟩ := eventually_atTop.1 h
      filter_upwards [eventually_ge_atTop ⌈a⌉₊] with m hm
      right
      rintro ⟨h1, h2⟩
      subst h1 h2
      have := ha ((N + m : ℕ) : ℝ) (thmA_cast_le hm)
      rw [hstep m] at this
      exact Option.some_ne_none _ this
  obtain ⟨M, hM⟩ := eventually_atTop.1
    (((eventually_all.2 hidx).and (eventually_all.2 hzero)).and
      (eventually_all.2 fun i => eventually_all.2 fun j => hpair i j))
  have hgood : ∀ m ≥ M, (∀ᶠ x in atTop, ((E (k m)).eval x).isSome) ∧
      (¬ ∀ᶠ x in atTop, (E (k m)).toFun x = 0) ∧
      (∀ᶠ x in atTop, (stepFact (E (k m)) (E (k (m + 1)))).eval x = some 0) := fun m hm =>
    ⟨((hM m hm).1.1 (k m)).resolve_right fun h => h rfl,
      ((hM m hm).1.2 (k m)).resolve_right fun h => h rfl,
      ((hM m hm).2 (k m) (k (m + 1))).resolve_right fun h => h ⟨rfl, rfl⟩⟩
  have hrel : ∀ m ≥ M, ∀ᶠ t in atTop,
      (E (k (m + 1))).toFun (t + 1) = (t + 1) * (E (k m)).toFun t := by
    intro m hm
    obtain ⟨hd0, -, hg⟩ := hgood m hm
    have hd1 := (hgood (m + 1) (by omega)).1
    obtain ⟨a0, ha0⟩ := eventually_atTop.1 hd0
    obtain ⟨a1, ha1⟩ := eventually_atTop.1 hd1
    filter_upwards [hg, eventually_ge_atTop a0, eventually_ge_atTop (a1 - 1)] with t ht h0 h1
    have e0 := eval_of_isSome (ha0 t h0)
    have e1 := eval_of_isSome (ha1 (t + 1) (by linarith))
    rw [eval_stepFact e0 e1] at ht
    have := Option.some.inj ht
    linarith
  obtain ⟨n₁, p, hn₁, hp, hrep⟩ : ∃ n₁ p : ℕ, M ≤ n₁ ∧ 1 ≤ p ∧ k (n₁ + p) = k n₁ := by
    obtain ⟨x, y, hxy, hkxy⟩ := Finite.exists_ne_map_eq_of_infinite (fun m : ℕ => k (M + m))
    replace hkxy : k (M + x) = k (M + y) := hkxy
    rcases Nat.lt_or_gt_of_ne hxy with h | h
    · refine ⟨M + x, y - x, by omega, by omega, ?_⟩
      rw [show M + x + (y - x) = M + y by omega]
      exact hkxy.symm
    · refine ⟨M + y, x - y, by omega, by omega, ?_⟩
      rw [show M + y + (x - y) = M + x by omega]
      exact hkxy
  have htel : ∀ s : ℕ, ∀ᶠ t in atTop, (E (k (n₁ + s))).toFun (t + s) =
      (∏ i ∈ Finset.range s, (t + i + 1)) * (E (k n₁)).toFun t := by
    intro s
    induction s with
    | zero => exact Eventually.of_forall fun t => by simp
    | succ s ih =>
      obtain ⟨a, ha⟩ := eventually_atTop.1 (hrel (n₁ + s) (by omega))
      filter_upwards [ih, eventually_ge_atTop a] with t ht hta
      have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
      have := ha (t + s) (by linarith)
      rw [show n₁ + (s + 1) = n₁ + s + 1 from rfl, Finset.prod_range_succ]
      push_cast
      rw [show t + ((s : ℝ) + 1) = (t + s) + 1 by ring, this, ht]
      ring
  have hper := htel p
  rw [hrep] at hper
  exact fact_no_period (E (k n₁)) (hgood n₁ hn₁).1 (hgood n₁ hn₁).2.1 p hp hper

/-! ### Theorem A for n! -/

/-- **Theorem A for n!, LE parts.** Fill the holes of an LE formula with sequences `G i` such that,
    for large n, `G i n` is the value at n of one of finitely many LE formulas. The result is not
    n! for all large n. -/
theorem factorial_not_LE_with_LE_parts {r : ℕ} (e : TheoremA.HFormula r) (G : Fin r → ℕ → ℝ)
    (hG : ∀ i, ∃ S : Finset Formula, ∀ᶠ n : ℕ in atTop, ∃ f ∈ S, f.eval (n : ℝ) = some (G i n)) :
    ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → e.eval (fun i => G i n) (n : ℝ) = some (n.factorial : ℝ) := by
  classical
  rintro ⟨N, hN⟩
  choose S hS using hG
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (eventually_all.2 hS)
  refine fact_finite_branch
    (fun ε : ((i : Fin r) → S i) => HFormula.substF (fun i => (ε i : Formula)) e) (max N N₁)
    fun n hn => ?_
  have h := fun i => hN₁ n (le_of_max_le_right hn) i
  choose f hfS hf using h
  refine ⟨fun i => ⟨f i, hfS i⟩, ?_⟩
  rw [HFormula.eval_substF _ (fun i => G i n) _ hf]
  exact hN n (le_of_max_le_left hn)

/-- **Theorem A for n!.** Fill the holes of an LE formula with sequences `G i` that each take only
    finitely many values for large n. The result is not n! for all large n. -/
theorem factorial_not_LE_with_finite_parts {r : ℕ} (e : TheoremA.HFormula r) (G : Fin r → ℕ → ℝ)
    (hG : ∀ i, ∃ S : Finset ℝ, ∀ᶠ n in atTop, G i n ∈ S) :
    ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → e.eval (fun i => G i n) (n : ℝ) = some (n.factorial : ℝ) := by
  classical
  refine factorial_not_LE_with_LE_parts e G fun i => ?_
  obtain ⟨S, hS⟩ := hG i
  refine ⟨S.image Formula.const, hS.mono fun n hn => ⟨Formula.const (G i n), ?_, rfl⟩⟩
  exact Finset.mem_image_of_mem _ hn

/-- Sanity check: with no holes, no LE formula equals n! at every large integer (no definedness
    hypothesis). -/
example (e : TheoremA.HFormula 0) :
    ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → e.eval (fun i => Fin.elim0 i) (n : ℝ) = some (n.factorial : ℝ) :=
  factorial_not_LE_with_finite_parts e (fun i _ => Fin.elim0 i) (fun i => Fin.elim0 i)

end TheoremAPlus

end HarmonicLE
