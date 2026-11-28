/-
  Phase 3 of the Lean plan: hypothesis F3 of `Skeleton.lean`,

      every LE formula defined on a half-line is differentially algebraic.

  Route (transcendence degree, inside a Hardy field):
    * `InRat S g`   : g is built from the functions in S and real constants by +, ·, −, pointwise 1/·
                      and eventual equality ("g is a rational function of S").
    * Tower         : for every LE formula e there are a Hardy field L (from `Hardy.lean`) and a
                      finite set S ⊆ L with `deriv s` rational in S for each s ∈ S, and e rational in S.
                      Each new function y added by the Hardy induction (x, log u, exp u, u^(1/m))
                      has y′ rational in the old S together with y.
    * Derivatives   : then `deriv` maps rational functions of S to rational functions of S
                      (quotient rule; inverses are fine because L has eventual signs).
                      So f, f′, f″, … are all rational in S.
    * Algebra       : the germs of {g ∈ L | g rational in S} form an integral domain A
                      (B ⧸ eventually-zero ideal; prime because L has eventual signs),
                      algebraic over ℝ[germs of S]. Mathlib: trdeg ℝ A ≤ |S|.
                      So the |S| + 1 germs f, f′, …, f^(|S|) are algebraically dependent:
                      a nonzero real polynomial Q has Q(f, f′, …, f^(|S|)) = 0 for all large x.
-/
import Hardy
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.MvPolynomial.Rename

namespace HarmonicLE

open Filter Topology Set Cardinal

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

lemma algebraMap_fun (c : ℝ) : algebraMap ℝ (ℝ → ℝ) c = fun _ => c := by
  ext; simp

lemma deriv_const_fun (c : ℝ) : deriv (fun _ : ℝ => c) = fun _ => 0 := by
  funext x; exact deriv_const x c

/-! ### Rational functions of a set of functions -/

/-- `g` is a rational function (real coefficients) of the functions in `S`, up to eventual
    equality near +∞. -/
inductive InRat (S : Set (ℝ → ℝ)) : (ℝ → ℝ) → Prop
  | gen {g : ℝ → ℝ} : g ∈ S → InRat S g
  | const (c : ℝ) : InRat S fun _ => c
  | add {f g : ℝ → ℝ} : InRat S f → InRat S g → InRat S (f + g)
  | mul {f g : ℝ → ℝ} : InRat S f → InRat S g → InRat S (f * g)
  | neg {f : ℝ → ℝ} : InRat S f → InRat S (-f)
  | inv {f : ℝ → ℝ} : InRat S f → InRat S f⁻¹
  | congr {f g : ℝ → ℝ} : InRat S f → f =ᶠ[atTop] g → InRat S g

namespace InRat

variable {S T : Set (ℝ → ℝ)}

lemma mono (hST : S ⊆ T) {g : ℝ → ℝ} (h : InRat S g) : InRat T g := by
  induction h with
  | gen h => exact gen (hST h)
  | const c => exact const c
  | add _ _ h1 h2 => exact add h1 h2
  | mul _ _ h1 h2 => exact mul h1 h2
  | neg _ h1 => exact neg h1
  | inv _ h1 => exact inv h1
  | congr _ h h1 => exact congr h1 h

/-- Rational functions of elements of a Hardy field stay in it. -/
lemma mem {L : Subring (ℝ → ℝ)} (hL : IsHardy L) (hSL : S ⊆ (L : Set (ℝ → ℝ))) {g : ℝ → ℝ}
    (h : InRat S g) : g ∈ L := by
  induction h with
  | gen h => exact hSL h
  | const c => exact hL.const_mem c
  | add _ _ h1 h2 => exact add_mem h1 h2
  | mul _ _ h1 h2 => exact mul_mem h1 h2
  | neg _ h1 => exact neg_mem h1
  | inv _ h1 => exact hL.inv_mem h1
  | congr _ h h1 => exact hL.congr h1 h

/-- If S sits in a Hardy field and `deriv s` is rational in S for every s ∈ S, then the
    derivative of every rational function of S is rational in S. -/
lemma deriv' {L : Subring (ℝ → ℝ)} (hL : IsHardy L) (hSL : S ⊆ (L : Set (ℝ → ℝ)))
    (hS : ∀ s ∈ S, InRat S (deriv s)) {g : ℝ → ℝ} (h : InRat S g) : InRat S (deriv g) := by
  induction h with
  | gen h => exact hS _ h
  | const c => rw [deriv_const_fun]; exact const 0
  | @add f g hf hg h1 h2 =>
    refine congr (add h1 h2) ?_
    filter_upwards [hL.hasDeriv (hf.mem hL hSL), hL.hasDeriv (hg.mem hL hSL)] with x hx1 hx2
    exact ((hx1.add hx2).deriv).symm
  | @mul f g hf hg h1 h2 =>
    refine congr (add (mul h1 hg) (mul hf h2)) ?_
    filter_upwards [hL.hasDeriv (hf.mem hL hSL), hL.hasDeriv (hg.mem hL hSL)] with x hx1 hx2
    exact ((hx1.mul hx2).deriv).symm
  | @neg f hf h1 =>
    refine congr (neg h1) ?_
    filter_upwards [hL.hasDeriv (hf.mem hL hSL)] with x hx1
    exact (hx1.neg.deriv).symm
  | @inv f hf h1 =>
    have hfL := hf.mem hL hSL
    by_cases h0 : ∀ᶠ x in atTop, f x = 0
    · refine congr (const 0) ?_
      have h0' : f⁻¹ =ᶠ[atTop] fun _ => (0 : ℝ) := by
        filter_upwards [h0] with x hx
        show (f x)⁻¹ = 0
        rw [hx, inv_zero]
      filter_upwards [deriv_eventuallyEq h0'] with x hx
      rw [hx, deriv_const_fun]
    · have hne : ∀ᶠ x in atTop, f x ≠ 0 := by
        rcases hL.trich hfL with h | h | h
        · exact absurd h h0
        · exact h.mono fun x hx => hx.ne'
        · exact h.mono fun x hx => hx.ne
      refine congr (mul (neg h1) (mul (inv hf) (inv hf))) ?_
      filter_upwards [hL.hasDeriv hfL, hne] with x hx hx0
      rw [(hx.inv hx0).deriv]
      simp only [Pi.mul_apply, Pi.neg_apply, Pi.inv_apply]
      rw [div_eq_mul_inv]
      ring
  | congr _ h h1 => exact congr h1 (deriv_eventuallyEq h)

end InRat

/-! ### The tower: every LE formula is rational in a derivative-closed finite set -/

section tower

variable [DecidableEq (ℝ → ℝ)]

lemma finset_coe_mono {S T : Finset (ℝ → ℝ)} (h : S ⊆ T) :
    (↑S : Set (ℝ → ℝ)) ⊆ ↑T := Finset.coe_subset.2 h

/-- Adding one function y with y′ rational in S ∪ {y}. -/
lemma tower_insert {L₁ L₂ : Subring (ℝ → ℝ)} (hL₁₂ : L₁ ≤ L₂) {S : Finset (ℝ → ℝ)}
    (hSL : ∀ s ∈ S, s ∈ L₁) (hSd : ∀ s ∈ S, InRat ↑S (deriv s)) {y : ℝ → ℝ} (hy : y ∈ L₂)
    (hdy : InRat ↑(insert y S) (deriv y)) :
    (∀ s ∈ insert y S, s ∈ L₂) ∧ (∀ s ∈ insert y S, InRat ↑(insert y S) (deriv s)) ∧
      InRat ↑(insert y S) y := by
  refine ⟨fun s hs => ?_, fun s hs => ?_, InRat.gen (Finset.mem_insert_self y S)⟩
  · rcases Finset.mem_insert.1 hs with h | h
    · rw [h]; exact hy
    · exact hL₁₂ (hSL s h)
  · rcases Finset.mem_insert.1 hs with h | h
    · rw [h]; exact hdy
    · exact (hSd s h).mono (finset_coe_mono (Finset.subset_insert y S))

/-- Merging the sets of two subformulas. -/
lemma tower_union {L₁ L₂ : Subring (ℝ → ℝ)} (hL₁₂ : L₁ ≤ L₂) {S₁ S₂ : Finset (ℝ → ℝ)}
    (h1L : ∀ s ∈ S₁, s ∈ L₁) (h1d : ∀ s ∈ S₁, InRat ↑S₁ (deriv s))
    (h2L : ∀ s ∈ S₂, s ∈ L₂) (h2d : ∀ s ∈ S₂, InRat ↑S₂ (deriv s)) :
    (∀ s ∈ S₁ ∪ S₂, s ∈ L₂) ∧ (∀ s ∈ S₁ ∪ S₂, InRat ↑(S₁ ∪ S₂) (deriv s)) := by
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · rcases Finset.mem_union.1 hs with h | h
    · exact hL₁₂ (h1L s h)
    · exact h2L s h
  · rcases Finset.mem_union.1 hs with h | h
    · exact (h1d s h).mono (finset_coe_mono Finset.subset_union_left)
    · exact (h2d s h).mono (finset_coe_mono Finset.subset_union_right)

/-- Derivative of u^(1/m) for u > 0 in a Hardy field (as in `exists_rpow`). -/
lemma hasDerivAt_rpow_inv {L : Subring (ℝ → ℝ)} (hL : IsHardy L) {u : ℝ → ℝ} (hu : u ∈ L)
    (hpos : ∀ᶠ x in atTop, 0 < u x) (m : ℕ) :
    ∀ᶠ x in atTop, HasDerivAt (fun x => u x ^ ((m : ℝ)⁻¹))
      ((deriv u * u⁻¹ * fun _ => (m : ℝ)⁻¹ : ℝ → ℝ) x * u x ^ ((m : ℝ)⁻¹)) x := by
  filter_upwards [hL.hasDeriv hu, hpos] with x hx h
  refine (hx.rpow_const (p := (m : ℝ)⁻¹) (Or.inl h.ne')).congr_deriv ?_
  rw [Real.rpow_sub_one h.ne', div_eq_mul_inv]
  simp only [Pi.mul_apply, Pi.inv_apply]
  ring

/-- Adjoining u^(1/m) for a positive u that is rational in S. -/
lemma tower_rpow {L₁ : Subring (ℝ → ℝ)} (hL₁ : IsHardy L₁) {S : Finset (ℝ → ℝ)}
    (hSL : ∀ s ∈ S, s ∈ L₁) (hSd : ∀ s ∈ S, InRat ↑S (deriv s)) {u : ℝ → ℝ} (hu : InRat ↑S u)
    (hpos : ∀ᶠ x in atTop, 0 < u x) (m : ℕ) :
    ∃ L₂ : Subring (ℝ → ℝ), IsHardy L₂ ∧ L₁ ≤ L₂ ∧
      (∀ s ∈ insert (fun x => u x ^ ((m : ℝ)⁻¹)) S, s ∈ L₂) ∧
      (∀ s ∈ insert (fun x => u x ^ ((m : ℝ)⁻¹)) S,
        InRat ↑(insert (fun x => u x ^ ((m : ℝ)⁻¹)) S) (deriv s)) ∧
      InRat ↑(insert (fun x => u x ^ ((m : ℝ)⁻¹)) S) (fun x => u x ^ ((m : ℝ)⁻¹)) := by
  have hSL' : (↑S : Set (ℝ → ℝ)) ⊆ L₁ := fun s hs => hSL s hs
  have huL : u ∈ L₁ := hu.mem hL₁ hSL'
  obtain ⟨L₂, hL₂, hL₁₂, hy⟩ := exists_rpow hL₁ huL hpos m
  have hsub := finset_coe_mono (Finset.subset_insert (fun x => u x ^ ((m : ℝ)⁻¹)) S)
  have hdy : InRat ↑(insert (fun x => u x ^ ((m : ℝ)⁻¹)) S) (deriv fun x => u x ^ ((m : ℝ)⁻¹)) := by
    refine InRat.congr (InRat.mul (InRat.mul (InRat.mul
      ((InRat.deriv' hL₁ hSL' (fun s hs => hSd s hs) hu).mono hsub) (InRat.inv (hu.mono hsub)))
      (InRat.const ((m : ℝ)⁻¹))) (InRat.gen (Finset.mem_insert_self _ S))) ?_
    filter_upwards [hasDerivAt_rpow_inv hL₁ huL hpos m] with x hx
    exact hx.deriv.symm
  exact ⟨L₂, hL₂, hL₁₂, tower_insert hL₁₂ hSL hSd hy hdy⟩

end tower

open Formula

/-- **Tower theorem.** Every LE formula (defined near +∞) is a rational function of a finite set S
    of functions inside a Hardy field, with S closed under `deriv` up to rational functions. -/
theorem exists_tower (e : Formula) : ∀ K : Subring (ℝ → ℝ), IsHardy K →
    (∀ᶠ x in atTop, (e.eval x).isSome) → ∃ L : Subring (ℝ → ℝ), ∃ S : Finset (ℝ → ℝ),
      IsHardy L ∧ K ≤ L ∧ (∀ s ∈ S, s ∈ L) ∧ (∀ s ∈ S, InRat ↑S (deriv s)) ∧
      InRat ↑S e.toFun := by
  classical
  induction e with
  | var =>
    intro K hK _
    obtain ⟨L, hL, hKL, hy⟩ := exists_adjoin_deriv hK (y := fun x => x) (b := fun _ => 1)
      (hK.const_mem 1) (Eventually.of_forall fun x => hasDerivAt_id' x)
    have hdy : InRat ↑(insert (fun x : ℝ => x) (∅ : Finset (ℝ → ℝ))) (deriv fun x : ℝ => x) := by
      have h : deriv (fun x : ℝ => x) = fun _ => 1 := by funext x; simp
      rw [h]; exact InRat.const 1
    obtain ⟨h1, h2, h3⟩ := tower_insert (L₁ := K) hKL (S := ∅) (by simp) (by simp) hy hdy
    exact ⟨L, _, hL, hKL, h1, h2, InRat.congr h3 (Eventually.of_forall fun x => rfl)⟩
  | const c =>
    intro K hK _
    exact ⟨K, ∅, hK, le_rfl, by simp, by simp,
      InRat.congr (InRat.const c) (Eventually.of_forall fun x => rfl)⟩
  | add a b iha ihb =>
    intro K hK hs
    have hv := hs.mono fun x hx => add_some hx
    obtain ⟨L₁, S₁, hL₁, hKL₁, h1L, h1d, ha⟩ := iha K hK (hv.mono fun x h => h.1)
    obtain ⟨L₂, S₂, hL₂, hL₁₂, h2L, h2d, hb⟩ := ihb L₁ hL₁ (hv.mono fun x h => h.2.1)
    obtain ⟨hL, hd⟩ := tower_union hL₁₂ h1L h1d h2L h2d
    refine ⟨L₂, S₁ ∪ S₂, hL₂, hKL₁.trans hL₁₂, hL, hd, InRat.congr (InRat.add
      (ha.mono (finset_coe_mono Finset.subset_union_left))
      (hb.mono (finset_coe_mono Finset.subset_union_right))) ?_⟩
    filter_upwards [hv] with x h
    exact h.2.2.symm
  | mul a b iha ihb =>
    intro K hK hs
    have hv := hs.mono fun x hx => mul_some hx
    obtain ⟨L₁, S₁, hL₁, hKL₁, h1L, h1d, ha⟩ := iha K hK (hv.mono fun x h => h.1)
    obtain ⟨L₂, S₂, hL₂, hL₁₂, h2L, h2d, hb⟩ := ihb L₁ hL₁ (hv.mono fun x h => h.2.1)
    obtain ⟨hL, hd⟩ := tower_union hL₁₂ h1L h1d h2L h2d
    refine ⟨L₂, S₁ ∪ S₂, hL₂, hKL₁.trans hL₁₂, hL, hd, InRat.congr (InRat.mul
      (ha.mono (finset_coe_mono Finset.subset_union_left))
      (hb.mono (finset_coe_mono Finset.subset_union_right))) ?_⟩
    filter_upwards [hv] with x h
    exact h.2.2.symm
  | neg a iha =>
    intro K hK hs
    have hv := hs.mono fun x hx => neg_some hx
    obtain ⟨L, S, hL, hKL, hSL, hSd, ha⟩ := iha K hK (hv.mono fun x h => h.1)
    refine ⟨L, S, hL, hKL, hSL, hSd, InRat.congr (InRat.neg ha) ?_⟩
    filter_upwards [hv] with x h
    exact h.2.symm
  | inv a iha =>
    intro K hK hs
    have hv := hs.mono fun x hx => inv_some hx
    obtain ⟨L, S, hL, hKL, hSL, hSd, ha⟩ := iha K hK (hv.mono fun x h => h.1)
    refine ⟨L, S, hL, hKL, hSL, hSd, InRat.congr (InRat.inv ha) ?_⟩
    filter_upwards [hv] with x h
    exact h.2.symm
  | exp a iha =>
    intro K hK hs
    have hv := hs.mono fun x hx => exp_some hx
    obtain ⟨L₁, S₁, hL₁, hKL₁, h1L, h1d, ha⟩ := iha K hK (hv.mono fun x h => h.1)
    have h1L' : (↑S₁ : Set (ℝ → ℝ)) ⊆ L₁ := fun s hs => h1L s hs
    have haL : a.toFun ∈ L₁ := ha.mem hL₁ h1L'
    have hdy : ∀ᶠ x in atTop, HasDerivAt (fun x => Real.exp (a.toFun x))
        (deriv a.toFun x * Real.exp (a.toFun x)) x := by
      filter_upwards [hL₁.hasDeriv haL] with x hx
      rw [mul_comm]
      exact hx.exp
    obtain ⟨L₂, hL₂, hL₁₂, hy⟩ := exists_adjoin_logDeriv hL₁ (y := fun x => Real.exp (a.toFun x))
      (hL₁.deriv_mem haL) (Eventually.of_forall fun x => Real.exp_pos _) hdy
    have hsub := finset_coe_mono (Finset.subset_insert (fun x => Real.exp (a.toFun x)) S₁)
    have hD : InRat ↑(insert (fun x => Real.exp (a.toFun x)) S₁)
        (deriv fun x => Real.exp (a.toFun x)) := by
      refine InRat.congr (InRat.mul ((InRat.deriv' hL₁ h1L' (fun s hs => h1d s hs) ha).mono hsub)
        (InRat.gen (Finset.mem_insert_self _ S₁))) ?_
      filter_upwards [hdy] with x hx
      exact hx.deriv.symm
    obtain ⟨hL, hd, hgen⟩ := tower_insert hL₁₂ h1L h1d hy hD
    refine ⟨L₂, _, hL₂, hKL₁.trans hL₁₂, hL, hd, InRat.congr hgen ?_⟩
    filter_upwards [hv] with x h
    exact h.2.symm
  | log a iha =>
    intro K hK hs
    have hv := hs.mono fun x hx => log_some hx
    obtain ⟨L₁, S₁, hL₁, hKL₁, h1L, h1d, ha⟩ := iha K hK (hv.mono fun x h => h.1)
    have h1L' : (↑S₁ : Set (ℝ → ℝ)) ⊆ L₁ := fun s hs => h1L s hs
    have haL : a.toFun ∈ L₁ := ha.mem hL₁ h1L'
    have hdy : ∀ᶠ x in atTop, HasDerivAt (fun x => Real.log (a.toFun x))
        ((deriv a.toFun * a.toFun⁻¹) x) x := by
      filter_upwards [hL₁.hasDeriv haL, hv] with x hx h
      have h1 := hx.log h.2.1.ne'
      rw [div_eq_mul_inv] at h1
      exact h1
    obtain ⟨L₂, hL₂, hL₁₂, hy⟩ := exists_adjoin_deriv hL₁ (y := fun x => Real.log (a.toFun x))
      (b := deriv a.toFun * a.toFun⁻¹) (mul_mem (hL₁.deriv_mem haL) (hL₁.inv_mem haL)) hdy
    have hsub := finset_coe_mono (Finset.subset_insert (fun x => Real.log (a.toFun x)) S₁)
    have hD : InRat ↑(insert (fun x => Real.log (a.toFun x)) S₁)
        (deriv fun x => Real.log (a.toFun x)) := by
      refine InRat.congr (InRat.mul ((InRat.deriv' hL₁ h1L' (fun s hs => h1d s hs) ha).mono hsub)
        (InRat.inv (ha.mono hsub))) ?_
      filter_upwards [hdy] with x hx
      exact hx.deriv.symm
    obtain ⟨hL, hd, hgen⟩ := tower_insert hL₁₂ h1L h1d hy hD
    refine ⟨L₂, _, hL₂, hKL₁.trans hL₁₂, hL, hd, InRat.congr hgen ?_⟩
    filter_upwards [hv] with x h
    exact h.2.2.symm
  | root m a iha =>
    intro K hK hs
    have hv := hs.mono fun x hx => root_some hx
    obtain ⟨L₁, S₁, hL₁, hKL₁, h1L, h1d, ha⟩ := iha K hK (hv.mono fun x h => h.1)
    have h1L' : (↑S₁ : Set (ℝ → ℝ)) ⊆ L₁ := fun s hs => h1L s hs
    have haL : a.toFun ∈ L₁ := ha.mem hL₁ h1L'
    rcases hL₁.trich haL with h0 | hpos | hneg
    · refine ⟨L₁, S₁, hL₁, hKL₁, h1L, h1d, InRat.congr (InRat.const 0) ?_⟩
      filter_upwards [hv, h0] with x h1 h2
      have h3 := h1.2
      rw [h2] at h3
      exact (realRoot_of_zero h3).symm
    · obtain ⟨L₂, hL₂, hL₁₂, hL, hd, hgen⟩ := tower_rpow hL₁ h1L h1d ha hpos m
      refine ⟨L₂, _, hL₂, hKL₁.trans hL₁₂, hL, hd, InRat.congr hgen ?_⟩
      filter_upwards [hv, hpos] with x h1 h2
      exact (realRoot_of_pos h1.2 h2).symm
    · obtain ⟨L₂, hL₂, hL₁₂, hL, hd, hgen⟩ := tower_rpow hL₁ h1L h1d (InRat.neg ha)
        (hneg.mono fun x h => by simp only [Pi.neg_apply]; linarith) m
      refine ⟨L₂, _, hL₂, hKL₁.trans hL₁₂, hL, hd, InRat.congr (InRat.neg hgen) ?_⟩
      filter_upwards [hv, hneg] with x h1 h2
      exact (realRoot_of_neg h1.2 h2).symm

/-! ### The algebra: a domain of finite transcendence degree -/

section alg

variable {L : Subring (ℝ → ℝ)} (hL : IsHardy L) {S : Set (ℝ → ℝ)}

/-- Functions of L that are rational in S, as an ℝ-subalgebra of ℝ → ℝ. -/
def ratAlg (L : Subring (ℝ → ℝ)) (hL : IsHardy L) (S : Set (ℝ → ℝ)) : Subalgebra ℝ (ℝ → ℝ) where
  carrier := {g | g ∈ L ∧ InRat S g}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    exact ⟨mul_mem ha.1 hb.1, InRat.mul ha.2 hb.2⟩
  one_mem' := by
    simp only [Set.mem_setOf_eq]
    exact ⟨one_mem L, InRat.const 1⟩
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    exact ⟨add_mem ha.1 hb.1, InRat.add ha.2 hb.2⟩
  zero_mem' := by
    simp only [Set.mem_setOf_eq]
    exact ⟨zero_mem L, InRat.const 0⟩
  algebraMap_mem' := by
    intro c
    simp only [Set.mem_setOf_eq]
    rw [algebraMap_fun]
    exact ⟨hL.const_mem c, InRat.const c⟩

lemma mem_ratAlg {g : ℝ → ℝ} : g ∈ ratAlg L hL S ↔ g ∈ L ∧ InRat S g := Iff.rfl

/-- The ideal of eventually-zero elements. -/
def ezIdeal (B : Subalgebra ℝ (ℝ → ℝ)) : Ideal B where
  carrier := {b | ∀ᶠ x in atTop, (b : ℝ → ℝ) x = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    filter_upwards [ha, hb] with x h1 h2
    simp [h1, h2]
  zero_mem' := by
    simp only [Set.mem_setOf_eq]
    exact Eventually.of_forall fun x => by simp
  smul_mem' := by
    intro c b hb
    simp only [Set.mem_setOf_eq] at *
    filter_upwards [hb] with x h
    simp [h]

lemma mem_ezIdeal {B : Subalgebra ℝ (ℝ → ℝ)} {b : B} :
    b ∈ ezIdeal B ↔ ∀ᶠ x in atTop, (b : ℝ → ℝ) x = 0 := Iff.rfl

/-- Eventual signs make the eventually-zero ideal prime. -/
instance ezIdeal_isPrime : (ezIdeal (ratAlg L hL S)).IsPrime where
  ne_top' := by
    intro h
    have h1 : (1 : ratAlg L hL S) ∈ ezIdeal (ratAlg L hL S) := by
      rw [h]; exact Submodule.mem_top
    obtain ⟨x, hx⟩ := (mem_ezIdeal.1 h1).exists
    have : (1 : ℝ) = 0 := hx
    exact one_ne_zero this
  mem_or_mem' := by
    intro a b hab
    have hab' := mem_ezIdeal.1 hab
    rcases hL.trich ((mem_ratAlg hL).1 a.2).1 with h0 | hpos | hneg
    · left; exact mem_ezIdeal.2 h0
    · right
      refine mem_ezIdeal.2 ?_
      filter_upwards [hab', hpos] with x h1 h2
      have h3 : (a : ℝ → ℝ) x * (b : ℝ → ℝ) x = 0 := h1
      exact (mul_eq_zero.1 h3).resolve_left h2.ne'
    · right
      refine mem_ezIdeal.2 ?_
      filter_upwards [hab', hneg] with x h1 h2
      have h3 : (a : ℝ → ℝ) x * (b : ℝ → ℝ) x = 0 := h1
      exact (mul_eq_zero.1 h3).resolve_left h2.ne

/-- The domain of germs of functions in L that are rational in S. A `def` (not `abbrev`) with one
    `CommRing` instance, so that every `Semiring` instance on it goes through the same path. -/
def GermDom (L : Subring (ℝ → ℝ)) (hL : IsHardy L) (S : Set (ℝ → ℝ)) : Type :=
  ratAlg L hL S ⧸ ezIdeal (ratAlg L hL S)

noncomputable instance : CommRing (GermDom L hL S) := Ideal.Quotient.commRing _

noncomputable instance : Algebra ℝ (GermDom L hL S) :=
  inferInstanceAs (Algebra ℝ (ratAlg L hL S ⧸ ezIdeal (ratAlg L hL S)))

instance : IsDomain (GermDom L hL S) :=
  inferInstanceAs (IsDomain (ratAlg L hL S ⧸ ezIdeal (ratAlg L hL S)))

/-- The germ map. -/
noncomputable def mkG : ratAlg L hL S →ₐ[ℝ] GermDom L hL S :=
  Ideal.Quotient.mkₐ ℝ (ezIdeal (ratAlg L hL S))

lemma mkG_eq_zero {b : ratAlg L hL S} : mkG hL b = 0 ↔ b ∈ ezIdeal (ratAlg L hL S) :=
  Ideal.Quotient.eq_zero_iff_mem (I := ezIdeal (ratAlg L hL S)) (a := b)

lemma mkG_eq {a b : ratAlg L hL S} : mkG hL a = mkG hL b ↔ a - b ∈ ezIdeal (ratAlg L hL S) :=
  Ideal.Quotient.eq (I := ezIdeal (ratAlg L hL S)) (x := a) (y := b)

lemma mkG_surjective : Function.Surjective (mkG hL (S := S)) := fun z => by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := ezIdeal (ratAlg L hL S)) z
  exact ⟨a, ha⟩

variable (hSL : S ⊆ (L : Set (ℝ → ℝ)))

/-- The germs of the functions in S. -/
noncomputable def genSet : Set (GermDom L hL S) :=
  Set.range fun s : S => mkG hL ⟨s.1, (mem_ratAlg hL).2 ⟨hSL s.2, InRat.gen s.2⟩⟩

/-- Every rational function of S is a quotient p/q with p, q ∈ ℝ[germs of S], q ≠ 0. -/
theorem exists_frac {g : ℝ → ℝ} (hg : InRat S g) :
    ∃ hgB : g ∈ ratAlg L hL S, ∃ p ∈ Algebra.adjoin ℝ (genSet hL hSL),
      ∃ q ∈ Algebra.adjoin ℝ (genSet hL hSL), q ≠ 0 ∧ q * mkG hL ⟨g, hgB⟩ = p := by
  induction hg with
  | @gen g h =>
    have hgB : g ∈ ratAlg L hL S := (mem_ratAlg hL).2 ⟨hSL h, InRat.gen h⟩
    refine ⟨hgB, mkG hL ⟨g, hgB⟩, ?_, 1, one_mem _, one_ne_zero, one_mul _⟩
    exact Algebra.subset_adjoin ⟨⟨g, h⟩, rfl⟩
  | const c =>
    have hgB : (fun _ : ℝ => c) ∈ ratAlg L hL S := (mem_ratAlg hL).2 ⟨hL.const_mem c, InRat.const c⟩
    refine ⟨hgB, mkG hL ⟨_, hgB⟩, ?_, 1, one_mem _, one_ne_zero, one_mul _⟩
    have h : (⟨fun _ => c, hgB⟩ : ratAlg L hL S) = algebraMap ℝ (ratAlg L hL S) c :=
      Subtype.ext (algebraMap_fun c).symm
    rw [h, AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ c
  | @add f g _ _ ihf ihg =>
    obtain ⟨hfB, pf, hpf, qf, hqf, hqf0, hf⟩ := ihf
    obtain ⟨hgB, pg, hpg, qg, hqg, hqg0, hg⟩ := ihg
    refine ⟨add_mem hfB hgB, pf * qg + pg * qf, add_mem (mul_mem hpf hqg) (mul_mem hpg hqf),
      qf * qg, mul_mem hqf hqg, mul_ne_zero hqf0 hqg0, ?_⟩
    have h : mkG hL ⟨f + g, add_mem hfB hgB⟩ = mkG hL ⟨f, hfB⟩ + mkG hL ⟨g, hgB⟩ :=
      map_add (mkG hL) ⟨f, hfB⟩ ⟨g, hgB⟩
    rw [h]
    linear_combination qg * hf + qf * hg
  | @mul f g _ _ ihf ihg =>
    obtain ⟨hfB, pf, hpf, qf, hqf, hqf0, hf⟩ := ihf
    obtain ⟨hgB, pg, hpg, qg, hqg, hqg0, hg⟩ := ihg
    refine ⟨mul_mem hfB hgB, pf * pg, mul_mem hpf hpg,
      qf * qg, mul_mem hqf hqg, mul_ne_zero hqf0 hqg0, ?_⟩
    have h : mkG hL ⟨f * g, mul_mem hfB hgB⟩ = mkG hL ⟨f, hfB⟩ * mkG hL ⟨g, hgB⟩ :=
      map_mul (mkG hL) ⟨f, hfB⟩ ⟨g, hgB⟩
    rw [h]
    linear_combination (qg * mkG hL ⟨g, hgB⟩) * hf + pf * hg
  | @neg f _ ihf =>
    obtain ⟨hfB, pf, hpf, qf, hqf, hqf0, hf⟩ := ihf
    refine ⟨neg_mem hfB, -pf, neg_mem hpf, qf, hqf, hqf0, ?_⟩
    have h : mkG hL ⟨-f, neg_mem hfB⟩ = -mkG hL ⟨f, hfB⟩ :=
      map_neg (mkG hL) ⟨f, hfB⟩
    rw [h]
    linear_combination -hf
  | @inv f hfR ihf =>
    obtain ⟨hfB, pf, hpf, qf, hqf, hqf0, hf⟩ := ihf
    have hfL : f ∈ L := ((mem_ratAlg hL).1 hfB).1
    have hiB : f⁻¹ ∈ ratAlg L hL S := (mem_ratAlg hL).2 ⟨hL.inv_mem hfL, InRat.inv hfR⟩
    refine ⟨hiB, ?_⟩
    by_cases h0 : ∀ᶠ x in atTop, f x = 0
    · refine ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, ?_⟩
      rw [one_mul, mkG_eq_zero hL, mem_ezIdeal]
      filter_upwards [h0] with x hx
      show (f x)⁻¹ = 0
      rw [hx, inv_zero]
    · have hne : ∀ᶠ x in atTop, f x ≠ 0 := by
        rcases hL.trich hfL with h | h | h
        · exact absurd h h0
        · exact h.mono fun x hx => hx.ne'
        · exact h.mono fun x hx => hx.ne
      have hinv : mkG hL ⟨f⁻¹, hiB⟩ * mkG hL ⟨f, hfB⟩ = 1 := by
        rw [← map_mul, ← map_one (mkG hL), mkG_eq hL, mem_ezIdeal]
        filter_upwards [hne] with x hx
        show (f x)⁻¹ * f x - 1 = 0
        rw [inv_mul_cancel₀ hx, sub_self]
      have hpf0 : pf ≠ 0 := by
        rintro rfl
        have h1 : mkG hL ⟨f, hfB⟩ = 0 := (mul_eq_zero.1 hf).resolve_left hqf0
        rw [h1, mul_zero] at hinv
        exact zero_ne_one hinv
      exact ⟨qf, hqf, pf, hpf, hpf0, by
        linear_combination (-(mkG hL ⟨f⁻¹, hiB⟩)) * hf + qf * hinv⟩
  | @congr f g hfR hfg ihf =>
    obtain ⟨hfB, pf, hpf, qf, hqf, hqf0, hf⟩ := ihf
    have hgB : g ∈ ratAlg L hL S :=
      (mem_ratAlg hL).2 ⟨hL.congr ((mem_ratAlg hL).1 hfB).1 hfg, InRat.congr hfR hfg⟩
    have heq : mkG hL ⟨g, hgB⟩ = mkG hL ⟨f, hfB⟩ := by
      rw [mkG_eq hL, mem_ezIdeal]
      filter_upwards [hfg] with x hx
      show g x - f x = 0
      rw [hx, sub_self]
    exact ⟨hgB, pf, hpf, qf, hqf, hqf0, by rw [heq]; exact hf⟩

/-- The domain is algebraic over ℝ[germs of S]. -/
theorem isAlgebraic_germDom :
    Algebra.IsAlgebraic (Algebra.adjoin ℝ (genSet hL hSL)) (GermDom L hL S) := by
  refine ⟨fun z => ?_⟩
  obtain ⟨⟨g, hgB⟩, rfl⟩ := mkG_surjective hL z
  obtain ⟨hgB', p, hp, q, hq, hq0, hpq⟩ := exists_frac hL hSL ((mem_ratAlg hL).1 hgB).2
  refine ⟨Polynomial.C ⟨q, hq⟩ * Polynomial.X - Polynomial.C ⟨p, hp⟩, ?_, ?_⟩
  · intro h
    apply hq0
    have h1 := Polynomial.ext_iff.1 h 1
    simp at h1
    first
      | exact h1
      | exact congrArg Subtype.val h1
      | simpa using congrArg Subtype.val h1
  · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    exact sub_eq_zero.2 hpq

end alg

/-! ### Evaluating polynomials in function algebras -/

lemma aeval_fun_apply {σ : Type*} (G : σ → ℝ → ℝ) (g : MvPolynomial σ ℝ) (t : ℝ) :
    (MvPolynomial.aeval G g) t = MvPolynomial.eval (fun i => G i t) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

lemma coe_aeval_subalgebra {σ : Type*} (B : Subalgebra ℝ (ℝ → ℝ)) (y : σ → B)
    (g : MvPolynomial σ ℝ) :
    ((MvPolynomial.aeval y g : B) : ℝ → ℝ) = MvPolynomial.aeval (fun i => (y i : ℝ → ℝ)) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

lemma aeval_algHom' {σ A B : Type*} [CommRing A] [CommRing B] [Algebra ℝ A] [Algebra ℝ B]
    (φ : A →ₐ[ℝ] B) (y : σ → A) (g : MvPolynomial σ ℝ) :
    MvPolynomial.aeval (fun i => φ (y i)) g = φ (MvPolynomial.aeval y g) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-! ### F3 -/

/-- A rational function of a derivative-closed finite set inside a Hardy field is DA. -/
theorem isDA_of_inRat {L : Subring (ℝ → ℝ)} (hL : IsHardy L) {S : Finset (ℝ → ℝ)}
    (hSL : ∀ s ∈ S, s ∈ L) (hSd : ∀ s ∈ S, InRat ↑S (deriv s)) {f : ℝ → ℝ}
    (hf : InRat ↑S f) : IsDANearTop f := by
  have hSL' : (↑S : Set (ℝ → ℝ)) ⊆ L := fun s hs => hSL s hs
  have hSd' : ∀ s ∈ (↑S : Set (ℝ → ℝ)), InRat ↑S (deriv s) := fun s hs => hSd s hs
  have := isAlgebraic_germDom hL hSL'
  have hF : ∀ i : ℕ, InRat ↑S (iteratedDeriv i f) := by
    intro i
    induction i with
    | zero => rw [iteratedDeriv_zero]; exact hf
    | succ i ih => rw [iteratedDeriv_succ]; exact InRat.deriv' hL hSL' hSd' ih
  have hFB : ∀ i : ℕ, iteratedDeriv i f ∈ ratAlg L hL ↑S :=
    fun i => (mem_ratAlg hL).2 ⟨(hF i).mem hL hSL', hF i⟩
  let y : Fin (S.card + 1) → ratAlg L hL ↑S := fun i => ⟨iteratedDeriv i f, hFB i⟩
  let x : Fin (S.card + 1) → GermDom L hL ↑S := fun i => mkG hL (y i)
  have hnot : ¬ AlgebraicIndependent ℝ x := by
    intro hx
    have h1 := hx.cardinalMk_le_trdeg
    have h2 : Algebra.trdeg ℝ (GermDom L hL ↑S) ≤ #(genSet hL hSL') :=
      Algebra.IsAlgebraic.trdeg_le_cardinalMk ℝ (genSet hL hSL')
    have h3 : #(genSet hL hSL') ≤ #(↑S : Set (ℝ → ℝ)) := Cardinal.mk_range_le
    have h4 : #(↑S : Set (ℝ → ℝ)) = S.card := Cardinal.mk_coe_finset
    rw [Cardinal.mk_fin] at h1
    have h5 := h1.trans (h2.trans (h3.trans h4.le))
    norm_cast at h5
    omega
  obtain ⟨P, hP0, hPx⟩ : ∃ P : MvPolynomial (Fin (S.card + 1)) ℝ, P ≠ 0 ∧
      MvPolynomial.aeval x P = 0 := by
    by_contra h
    push_neg at h
    exact hnot (algebraicIndependent_iff.2 fun p hp => by_contra fun hp0 => h p hp0 hp)
  have hk : Function.Injective fun i : Fin (S.card + 1) => (some (i : ℕ) : Option ℕ) :=
    fun i j hij => Fin.ext (Option.some.inj hij)
  refine ⟨MvPolynomial.rename (fun i : Fin (S.card + 1) => (some (i : ℕ) : Option ℕ)) P,
    (map_ne_zero_iff _ (MvPolynomial.rename_injective _ hk)).2 hP0, ?_⟩
  have hI : MvPolynomial.aeval y P ∈ ezIdeal (ratAlg L hL ↑S) := by
    rw [← mkG_eq_zero hL, ← aeval_algHom']
    exact hPx
  filter_upwards [mem_ezIdeal.1 hI] with t ht
  rw [coe_aeval_subalgebra, aeval_fun_apply] at ht
  rw [MvPolynomial.eval_rename]
  exact ht

/-- **F3 holds.** Every LE formula defined on a half-line is differentially algebraic. -/
theorem F3_holds : F3 := by
  intro e he
  obtain ⟨c, hc⟩ := he
  obtain ⟨L, S, hL, -, hSL, hSd, hf⟩ := exists_tower e constField isHardy_constField
    (by filter_upwards [eventually_ge_atTop c] with x hx using hc x hx)
  exact isDA_of_inRat hL hSL hSd hf

end HarmonicLE

#print axioms HarmonicLE.F3_holds
