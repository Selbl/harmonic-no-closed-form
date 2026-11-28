/-
  Phase 8 of the Lean plan: Theorem A (the "digit trick" / sealed-trig theorem).

  Informal statement (nested-trig/theorem_A_fixed.md, Theorem A′). Let E be an exp-log-root formula in x with
  r extra parameter slots ("holes"), and let G₁, …, G_r : ℕ → ℝ be sequences that each take only finitely
  many values for large n. Then E(G₁(n), …, G_r(n); n) = H_n cannot hold for all large n.

  Trig plays no role: the seals of the trig version (sub-formulas such as sign(sin(eⁿ)) or a binary digit
  read off with sin) are exactly finitely-valued sequences plugged into holes. No definedness hypothesis is
  needed.

  Structure (each step uses only F1_holds, F3_holds, F4a_holds, F4b_holds):
    Lemma 1  `thmA_dichotomy`     an LE formula is eventually defined or eventually undefined (F1).
    Lemma 2  `thmA_no_period`     no LE e with e(t+p) = e(t) + Σ_{i<p} 1/(t+i+1) on a ray, p ≥ 1
                                  (period-p version of Skeleton Steps 2–4: F1, F3, F4a, F4b).
    Lemma 3  `thmA_finite_branch` H_n is not always among finitely many LE formulas' values.
    Theorem  `harmonic_not_LE_with_finite_parts`.

  Everything lives in namespace `HarmonicLE.TheoremA` (Phase 7 works in parallel in another namespace).
-/
import Theorem1

namespace HarmonicLE

namespace TheoremA

open Filter Topology

/-! ### Formulas with holes -/

/-- Exp-log-root formulas in `x` with `r` parameter slots `hole i`. -/
inductive HFormula (r : ℕ) : Type
  | var : HFormula r
  | const : ℝ → HFormula r
  | hole : Fin r → HFormula r
  | add : HFormula r → HFormula r → HFormula r
  | mul : HFormula r → HFormula r → HFormula r
  | neg : HFormula r → HFormula r
  | inv : HFormula r → HFormula r
  | exp : HFormula r → HFormula r
  | log : HFormula r → HFormula r
  | root : ℕ → HFormula r → HFormula r

namespace HFormula

variable {r : ℕ}

/-- Value at `x`, with the holes filled by `v`. Same partial semantics as `Formula.eval`. -/
noncomputable def eval (v : Fin r → ℝ) : HFormula r → ℝ → Option ℝ
  | var, x => some x
  | const c, _ => some c
  | hole i, _ => some (v i)
  | add a b, x => (eval v a x).bind fun u => (eval v b x).map fun w => u + w
  | mul a b, x => (eval v a x).bind fun u => (eval v b x).map fun w => u * w
  | neg a, x => (eval v a x).map fun u => -u
  | inv a, x => (eval v a x).bind fun u => if u = 0 then none else some u⁻¹
  | exp a, x => (eval v a x).map Real.exp
  | log a, x => (eval v a x).bind fun u => if 0 < u then some (Real.log u) else none
  | root m a, x => (eval v a x).bind (Formula.realRoot m)

/-- Replace every hole by the constant `v i`, giving an ordinary LE formula. -/
def subst (v : Fin r → ℝ) : HFormula r → Formula
  | var => Formula.var
  | const c => Formula.const c
  | hole i => Formula.const (v i)
  | add a b => Formula.add (subst v a) (subst v b)
  | mul a b => Formula.mul (subst v a) (subst v b)
  | neg a => Formula.neg (subst v a)
  | inv a => Formula.inv (subst v a)
  | exp a => Formula.exp (subst v a)
  | log a => Formula.log (subst v a)
  | root m a => Formula.root m (subst v a)

lemma eval_subst (v : Fin r → ℝ) (e : HFormula r) (x : ℝ) :
    (subst v e).eval x = e.eval v x := by
  induction e <;> simp [subst, eval, Formula.eval, *]

end HFormula

section Lemmas

open Formula

/-! ### Lemma 1: definedness dichotomy -/

lemma thmA_dnt_of {e : Formula} (h : ∀ᶠ x in atTop, (e.eval x).isSome) : e.DefinedNearTop := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 h
  exact ⟨a, fun x hx => ha x hx⟩

/-- F1 in the form used below: an eventually defined formula is eventually 0, > 0 or < 0. -/
lemma thmA_sign_cases {e : Formula} (h : ∀ᶠ x in atTop, (e.eval x).isSome) :
    (∀ᶠ x in atTop, e.eval x = some 0) ∨
    (∀ᶠ x in atTop, ∃ u, e.eval x = some u ∧ 0 < u) ∨
    (∀ᶠ x in atTop, ∃ u, e.eval x = some u ∧ u < 0) := by
  rcases F1_holds e (thmA_dnt_of h) with hs | hs | hs
  · left
    filter_upwards [h, hs] with x hx hs'
    rw [eval_of_isSome hx, hs']
  · right; left
    filter_upwards [h, hs] with x hx hs'
    exact ⟨_, eval_of_isSome hx, hs'⟩
  · right; right
    filter_upwards [h, hs] with x hx hs'
    exact ⟨_, eval_of_isSome hx, hs'⟩

/-- **Lemma 1.** Every LE formula is defined on a whole ray or undefined on a whole ray. -/
theorem thmA_dichotomy (e : Formula) :
    (∀ᶠ x in atTop, (e.eval x).isSome) ∨ (∀ᶠ x in atTop, e.eval x = none) := by
  induction e with
  | var => exact Or.inl (Eventually.of_forall fun x => by simp [Formula.eval])
  | const c => exact Or.inl (Eventually.of_forall fun x => by simp [Formula.eval])
  | add a b iha ihb =>
    rcases iha with ha | ha
    · rcases ihb with hb | hb
      · left
        filter_upwards [ha, hb] with x hx hy
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hx
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hy
        simp [Formula.eval, hu, hw]
      · right
        filter_upwards [hb] with x hy
        cases h : a.eval x <;> simp [Formula.eval, h, hy]
    · right
      filter_upwards [ha] with x hx
      simp [Formula.eval, hx]
  | mul a b iha ihb =>
    rcases iha with ha | ha
    · rcases ihb with hb | hb
      · left
        filter_upwards [ha, hb] with x hx hy
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hx
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hy
        simp [Formula.eval, hu, hw]
      · right
        filter_upwards [hb] with x hy
        cases h : a.eval x <;> simp [Formula.eval, h, hy]
    · right
      filter_upwards [ha] with x hx
      simp [Formula.eval, hx]
  | neg a ih =>
    rcases ih with ha | ha
    · left
      filter_upwards [ha] with x hx
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hx
      simp [Formula.eval, hu]
    · right
      filter_upwards [ha] with x hx
      simp [Formula.eval, hx]
  | exp a ih =>
    rcases ih with ha | ha
    · left
      filter_upwards [ha] with x hx
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hx
      simp [Formula.eval, hu]
    · right
      filter_upwards [ha] with x hx
      simp [Formula.eval, hx]
  | inv a ih =>
    rcases ih with ha | ha
    · rcases thmA_sign_cases ha with hs | hs | hs
      · right
        filter_upwards [hs] with x hx
        simp [Formula.eval, hx]
      · left
        filter_upwards [hs] with x hx
        obtain ⟨u, hu, hpos⟩ := hx
        simp [Formula.eval, hu, hpos.ne']
      · left
        filter_upwards [hs] with x hx
        obtain ⟨u, hu, hneg⟩ := hx
        simp [Formula.eval, hu, hneg.ne]
    · right
      filter_upwards [ha] with x hx
      simp [Formula.eval, hx]
  | log a ih =>
    rcases ih with ha | ha
    · rcases thmA_sign_cases ha with hs | hs | hs
      · right
        filter_upwards [hs] with x hx
        simp [Formula.eval, hx]
      · left
        filter_upwards [hs] with x hx
        obtain ⟨u, hu, hpos⟩ := hx
        simp [Formula.eval, hu, hpos]
      · right
        filter_upwards [hs] with x hx
        obtain ⟨u, hu, hneg⟩ := hx
        simp [Formula.eval, hu, not_lt.2 hneg.le]
    · right
      filter_upwards [ha] with x hx
      simp [Formula.eval, hx]
  | root m a ih =>
    by_cases hm : m = 0
    · right
      exact Eventually.of_forall fun x => by
        cases h : a.eval x <;> simp [Formula.eval, h, realRoot, hm]
    rcases ih with ha | ha
    · rcases thmA_sign_cases ha with hs | hs | hs
      · left
        filter_upwards [hs] with x hx
        simp [Formula.eval, hx, realRoot, hm]
      · left
        filter_upwards [hs] with x hx
        obtain ⟨u, hu, hpos⟩ := hx
        simp [Formula.eval, hu, realRoot, hm, hpos.le]
      · rcases Nat.mod_two_eq_zero_or_one m with h2 | h2
        · right
          filter_upwards [hs] with x hx
          obtain ⟨u, hu, hneg⟩ := hx
          simp [Formula.eval, hu, realRoot, hm, not_le.2 hneg, h2]
        · left
          filter_upwards [hs] with x hx
          obtain ⟨u, hu, hneg⟩ := hx
          simp [Formula.eval, hu, realRoot, hm, not_le.2 hneg, h2]
    · right
      filter_upwards [ha] with x hx
      simp [Formula.eval, hx]

/-! ### Lemma 2: the period-p version of Skeleton Steps 2–4 -/

lemma thmA_psi_add_nat {t : ℝ} (ht : 0 ≤ t) (p : ℕ) :
    psi (t + p + 1) = psi (t + 1) + ∑ i ∈ Finset.range p, (t + i + 1)⁻¹ := by
  induction p with
  | zero => simp
  | succ p ih =>
    have h : (0 : ℝ) < t + p + 1 := by positivity
    rw [show t + ((p + 1 : ℕ) : ℝ) + 1 = (t + p + 1) + 1 by push_cast; ring, psi_add_one h, ih,
      Finset.sum_range_succ]
    ring

/-- **Lemma 2.** No LE formula `e` satisfies `e(t+p) = e(t) + Σ_{i<p} 1/(t+i+1)` on a ray, for `p ≥ 1`. -/
theorem thmA_no_period (e : Formula) (he : ∀ᶠ x in atTop, (e.eval x).isSome) (p : ℕ) (hp : 1 ≤ p)
    (hper : ∀ᶠ t in atTop, e.toFun (t + p) = e.toFun t + ∑ i ∈ Finset.range p, (t + i + 1)⁻¹) :
    False := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 (he.and hper)
  set b := max b₀ 0 with hbdef
  have hbb : b₀ ≤ b := le_max_left _ _
  have hb0 : (0 : ℝ) ≤ b := le_max_right _ _
  have hfe : ∀ x ≥ b, e.eval x = some (e.toFun x) :=
    fun x hx => eval_of_isSome (hb₀ x (le_trans hbb hx)).1
  -- q(x) = e(x) − ψ(x+1) is p-periodic on [b, ∞).
  have hq : ∀ x ≥ b, e.toFun (x + p) - psi (x + p + 1) = e.toFun x - psi (x + 1) := by
    intro x hx
    rw [(hb₀ x (le_trans hbb hx)).2, thmA_psi_add_nat (le_trans hb0 hx) p]
    ring
  have hqk : ∀ x ≥ b, ∀ k : ℕ,
      e.toFun (x + k * p) - psi (x + k * p + 1) = e.toFun x - psi (x + 1) := by
    intro x hx k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : (0 : ℝ) ≤ k * p := by positivity
      rw [show x + ((k + 1 : ℕ) : ℝ) * p = (x + k * p) + p by push_cast; ring,
        hq (x + k * p) (by linarith), ih]
  -- q is constant on [b, ∞) (midpoint argument, as in Skeleton Step 3).
  have hlt : ∀ x ≥ b, ∀ y ≥ b, ¬ e.toFun x - psi (x + 1) < e.toFun y - psi (y + 1) := by
    intro x hx y hy hxy
    set px := e.toFun x - psi (x + 1) with hpx
    set py := e.toFun y - psi (y + 1) with hpy
    set c := (px + py) / 2 with hc
    set δ := (py - px) / 2 with hδ
    have hδpos : 0 < δ := by rw [hδ]; linarith
    let h : Formula := Formula.sub (Formula.sub e (Formula.log Formula.var)) (Formula.const c)
    have hh : ∀ t ≥ max b 1, h.eval t = some (e.toFun t - Real.log t - c) := by
      intro t ht
      have htb : b ≤ t := le_trans (le_max_left _ _) ht
      have ht0 : (0 : ℝ) < t := by linarith [le_max_right b 1]
      exact eval_sub_of (eval_sub_of (hfe t htb) (eval_log_of (eval_var' t) ht0)) (eval_const' c t)
    have hdefh : h.DefinedNearTop := ⟨max b 1, fun t ht => by rw [hh t (Set.mem_Ici.1 ht)]; rfl⟩
    have hup := (tendsto_order.1 F4a_holds).2 δ hδpos
    have hlo := (tendsto_order.1 F4a_holds).1 (-δ) (by linarith)
    have key : ∀ᶠ t in atTop, h.toFun t = e.toFun t - Real.log t - c ∧
        psi (t + 1) - Real.log t < δ ∧ -δ < psi (t + 1) - Real.log t := by
      filter_upwards [eventually_ge_atTop (max b 1), hup, hlo] with t ht h1 h2
      exact ⟨toFun_of_eval (hh t ht), h1, h2⟩
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 key
    have hfar : ∀ T : ℝ, ∃ t₁ ≥ T, ∃ t₂ ≥ T, h.toFun t₁ < 0 ∧ 0 < h.toFun t₂ := by
      intro T
      set K := max T T₀ with hK
      obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, K ≤ x + k * p ∧ K ≤ y + k * p := by
        have hkp := le_mul_of_one_le_right
          (Nat.cast_nonneg _ : (0 : ℝ) ≤ ((⌈K - x⌉₊ + ⌈K - y⌉₊ : ℕ) : ℝ)) hp1
        have hcx := Nat.le_ceil (K - x)
        have hcy := Nat.le_ceil (K - y)
        have hnx : (0 : ℝ) ≤ (⌈K - x⌉₊ : ℝ) := Nat.cast_nonneg _
        have hny : (0 : ℝ) ≤ (⌈K - y⌉₊ : ℝ) := Nat.cast_nonneg _
        refine ⟨⌈K - x⌉₊ + ⌈K - y⌉₊, ?_, ?_⟩ <;> push_cast at hkp ⊢ <;> linarith
      obtain ⟨e1, u1, -⟩ := hT₀ (x + k * p) (le_trans (le_max_right _ _) hk1)
      obtain ⟨e2, -, l2⟩ := hT₀ (y + k * p) (le_trans (le_max_right _ _) hk2)
      have hx' := hqk x hx k
      have hy' := hqk y hy k
      refine ⟨x + k * p, le_trans (le_max_left _ _) hk1, y + k * p, le_trans (le_max_left _ _) hk2,
        ?_, ?_⟩
      · rw [e1]; linarith
      · rw [e2]; linarith
    rcases F1_holds h hdefh with hs | hs | hs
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
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x ≥ b, e.toFun x - psi (x + 1) = C :=
    ⟨e.toFun b - psi (b + 1), fun x hx =>
      le_antisymm (not_lt.1 (hlt b le_rfl x hx)) (not_lt.1 (hlt x hx b le_rfl))⟩
  -- ψ(t) = e(t − 1) − C is LE, hence DA (F3), contradicting Hölder (F4b).
  let h₂ : Formula := Formula.sub (shiftBy (-1) e) (Formula.const C)
  have hh₂ : ∀ t ≥ b + 1, h₂.eval t = some (e.toFun (t + -1) - C) := by
    intro t ht
    have hsh : (shiftBy (-1) e).eval t = some (e.toFun (t + -1)) := by
      rw [eval_shiftBy]; exact hfe (t + -1) (by linarith)
    exact eval_sub_of hsh (eval_const' C t)
  have hDA : IsDANearTop h₂.toFun :=
    F3_holds h₂ ⟨b + 1, fun t ht => by rw [hh₂ t (Set.mem_Ici.1 ht)]; rfl⟩
  apply F4b_holds
  refine hDA.congr (b := b + 1) ?_
  intro t ht
  have hCt := hC (t + -1) (by linarith)
  rw [toFun_of_eval (hh₂ t ht)]
  rw [show t + -1 + 1 = t by ring] at hCt
  linarith

/-! ### Lemma 3: the finite-branch lemma -/

/-- `stepFormula a b` is the LE formula b(t+1) − a(t) − 1/(t+1). -/
def stepFormula (a b : Formula) : Formula :=
  Formula.sub (Formula.sub (shiftBy 1 b) a) (Formula.inv (Formula.add Formula.var (Formula.const 1)))

lemma eval_stepFormula {a b : Formula} {t u v : ℝ} (ha : a.eval t = some u)
    (hb : b.eval (t + 1) = some v) (ht : t + 1 ≠ 0) :
    (stepFormula a b).eval t = some (v - u - (t + 1)⁻¹) := by
  have hsh : (shiftBy 1 b).eval t = some v := by rw [eval_shiftBy]; exact hb
  exact eval_sub_of (eval_sub_of hsh ha)
    (eval_inv_of (eval_add_of (eval_var' t) (eval_const' 1 t)) ht)

lemma thmA_cast_le {a : ℝ} {N m : ℕ} (hm : ⌈a⌉₊ ≤ m) : a ≤ ((N + m : ℕ) : ℝ) := by
  have h1 : a ≤ (m : ℝ) := (Nat.le_ceil a).trans (by exact_mod_cast hm)
  have h2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  push_cast
  linarith

/-- **Lemma 3 (finite-branch lemma).** For finitely many LE formulas `E i`, it is not true that
    for every large n some `E i` takes the value H_n at n. -/
theorem thmA_finite_branch {ι : Type*} [Finite ι] (E : ι → Formula) (N : ℕ)
    (hN : ∀ n : ℕ, N ≤ n → ∃ i, (E i).eval (n : ℝ) = some (harmonic n : ℝ)) : False := by
  have hN' : ∀ m : ℕ, ∃ i, (E i).eval ((N + m : ℕ) : ℝ) = some (harmonic (N + m) : ℝ) :=
    fun m => hN (N + m) (Nat.le_add_right N m)
  choose k hk using hN'
  -- A step k(m) → k(m+1) makes the step formula vanish at N + m.
  have hstep : ∀ m, (stepFormula (E (k m)) (E (k (m + 1)))).eval ((N + m : ℕ) : ℝ) = some 0 := by
    intro m
    have h1 := hk (m + 1)
    rw [show ((N + (m + 1) : ℕ) : ℝ) = ((N + m : ℕ) : ℝ) + 1 by push_cast; ring] at h1
    have hpos : (0 : ℝ) < ((N + m : ℕ) : ℝ) + 1 := by positivity
    rw [eval_stepFormula (hk m) h1 hpos.ne', show N + (m + 1) = (N + m) + 1 from rfl, harmonic_succ]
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
  -- Bad pairs are used only finitely often.
  have hpair : ∀ i j, ∀ᶠ m in atTop,
      (∀ᶠ x in atTop, (stepFormula (E i) (E j)).eval x = some 0) ∨ ¬ (k m = i ∧ k (m + 1) = j) := by
    intro i j
    rcases thmA_dichotomy (stepFormula (E i) (E j)) with h | h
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
  -- After some M, every index used is eventually defined and every step is a good pair.
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((eventually_all.2 hidx).and (eventually_all.2 fun i => eventually_all.2 fun j => hpair i j))
  have hgood : ∀ m ≥ M, (∀ᶠ x in atTop, ((E (k m)).eval x).isSome) ∧
      (∀ᶠ x in atTop, (stepFormula (E (k m)) (E (k (m + 1)))).eval x = some 0) := fun m hm =>
    ⟨((hM m hm).1 (k m)).resolve_right fun h => h rfl,
      ((hM m hm).2 (k m) (k (m + 1))).resolve_right fun h => h ⟨rfl, rfl⟩⟩
  -- Each good step gives a functional equation on a real ray.
  have hrel : ∀ m ≥ M, ∀ᶠ t in atTop,
      (E (k (m + 1))).toFun (t + 1) = (E (k m)).toFun t + (t + 1)⁻¹ := by
    intro m hm
    obtain ⟨hd0, hg⟩ := hgood m hm
    have hd1 := (hgood (m + 1) (by omega)).1
    obtain ⟨a0, ha0⟩ := eventually_atTop.1 hd0
    obtain ⟨a1, ha1⟩ := eventually_atTop.1 hd1
    filter_upwards [hg, eventually_ge_atTop a0, eventually_ge_atTop (a1 - 1),
      eventually_ge_atTop (0 : ℝ)] with t ht h0 h1 h2
    have e0 := eval_of_isSome (ha0 t h0)
    have e1 := eval_of_isSome (ha1 (t + 1) (by linarith))
    rw [eval_stepFormula e0 e1 (by linarith : (0 : ℝ) < t + 1).ne'] at ht
    have := Option.some.inj ht
    linarith
  -- Pigeonhole: some index repeats after M.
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
  -- Telescoping along the chain of good steps.
  have htel : ∀ s : ℕ, ∀ᶠ t in atTop, (E (k (n₁ + s))).toFun (t + s) =
      (E (k n₁)).toFun t + ∑ i ∈ Finset.range s, (t + i + 1)⁻¹ := by
    intro s
    induction s with
    | zero => exact Eventually.of_forall fun t => by simp
    | succ s ih =>
      obtain ⟨a, ha⟩ := eventually_atTop.1 (hrel (n₁ + s) (by omega))
      filter_upwards [ih, eventually_ge_atTop a] with t ht hta
      have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
      have := ha (t + s) (by linarith)
      rw [show n₁ + (s + 1) = n₁ + s + 1 from rfl, Finset.sum_range_succ]
      push_cast
      rw [show t + ((s : ℝ) + 1) = (t + s) + 1 by ring, this, ht]
      ring
  have hper := htel p
  rw [hrep] at hper
  exact thmA_no_period (E (k n₁)) (hgood n₁ hn₁).1 p hp hper

end Lemmas

/-! ### Theorem A′ -/

/-- **Theorem A′.** Fill the holes of an LE formula with sequences `G i` that each take only finitely
    many values for large n. The result is not H_n for all large n. (No definedness hypothesis.) -/
theorem harmonic_not_LE_with_finite_parts {r : ℕ} (e : HFormula r) (G : Fin r → ℕ → ℝ)
    (hG : ∀ i, ∃ S : Finset ℝ, ∀ᶠ n in atTop, G i n ∈ S) :
    ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → e.eval (fun i => G i n) (n : ℝ) = some (harmonic n : ℝ) := by
  rintro ⟨N, hN⟩
  choose S hS using hG
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (eventually_all.2 hS)
  refine thmA_finite_branch (fun ε : ((i : Fin r) → S i) => e.subst fun i => (ε i : ℝ)) (max N N₁)
    fun n hn => ⟨fun i => ⟨G i n, hN₁ n (le_of_max_le_right hn) i⟩, ?_⟩
  show (e.subst fun i => G i n).eval (n : ℝ) = _
  rw [HFormula.eval_subst]
  exact hN n (le_of_max_le_left hn)

/-- Sanity check: with no holes this is Theorem 1, with the definedness hypothesis dropped. -/
example (e : HFormula 0) :
    ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → e.eval (fun i => Fin.elim0 i) (n : ℝ) = some (harmonic n : ℝ) :=
  harmonic_not_LE_with_finite_parts e (fun i _ => Fin.elim0 i) (fun i => Fin.elim0 i)

/-- Example of a finitely-valued part: the sign pattern (−1)ⁿ, which `cos (π n)` would produce. -/
example (e : HFormula 1) :
    ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → e.eval (fun _ => (-1 : ℝ) ^ n) (n : ℝ) = some (harmonic n : ℝ) := by
  refine harmonic_not_LE_with_finite_parts e (fun _ n => (-1 : ℝ) ^ n) fun _ => ⟨{1, -1}, ?_⟩
  refine Eventually.of_forall fun n => ?_
  rcases neg_one_pow_eq_or ℝ n with h | h <;> simp [h]

end TheoremA

end HarmonicLE

#print axioms HarmonicLE.TheoremA.harmonic_not_LE_with_finite_parts
