/-
  Proposition C.1 (unary ℝ_exp-definable germs are DA) and the strong branch lemma.

  Informal statement (paper, Appendix C, `prop:rexp-da`). Every unary function definable in ℝ_exp,
  with parameters, is differentially algebraic as a germ at +∞.

  The paper's proof has five steps. Steps 1–4 use model theory and o-minimal geometry
  (Wilkie's model completeness of ℝ_exp, definable choice, the choice of a witness curve with
  maximal prime ideal, the constant-rank and nearest-point arguments). Their output is a
  *nonsingular witness*: definable functions γ₀ = f, γ₁, …, γ_N and N exp-polynomials
  G_i(x, w) = g_i(x, eˣ, w, e^w) with G_i(x, γ(x)) = 0 and det (∂G_i/∂w_j)(x, γ(x)) ≠ 0 for large x.
  Mathlib has no o-minimality and no Wilkie theorem, so this output is a named hypothesis,
  as Gabrielov was in TheoremC.lean and (O1), (O2) are in TheoremD.lean:
    (W) `RexpFacts Def`: the functions of the class `Def` (in the paper: the unary ℝ_exp-definable
        ones) lie in one Hardy field L with x and eˣ (o-minimality), each has a nonsingular witness
        in L (Steps 1–4), and `Def` is closed under f ↦ f(· + a) + c.
    (T) `TameH Def`: for f in `Def`, the set {t : f t = ψ(t+1) − ψ(1)} is bounded above or contains
        a ray (o-minimality of ℝ_{𝒢,exp}, van den Dries–Speissegger 2000). Only the strong branch
        lemma uses it.

  Proved here (no other hypotheses):
    `isDA_of_witness`   Step 5: implicit differentiation (Cramer's rule) puts every γ_j′ in the
                        field ℝ(x, eˣ, γ_j, e^{γ_j}), which has finite transcendence degree, so
                        every γ_j is DA (through `isDA_of_inRat` of DA.lean).
    `rexp_isDA`         Proposition C.1, given (W).
    `strong_branch`     the strong branch lemma: given (W) and (T), a function of `Def` agrees with
                        H_n for only finitely many n. Uses Hölder's theorem (`F4b_holds`).
-/
import DA
import Holder

namespace HarmonicLE

namespace RexpDA

open Filter Topology Set MvPolynomial

set_option maxHeartbeats 1000000

/-! ### 1. Chain rule for a polynomial along a curve -/

lemma hasDerivAt_eval {ι : Type*} [Fintype ι] [DecidableEq ι] (p : MvPolynomial ι ℝ)
    {φ : ι → ℝ → ℝ} {φ' : ι → ℝ} {x : ℝ} (h : ∀ i, HasDerivAt (φ i) (φ' i) x) :
    HasDerivAt (fun t => eval (fun i => φ i t) p)
      (∑ i, eval (fun i => φ i x) (pderiv i p) * φ' i) x := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
    exact hasDerivAt_const _ _
  | add p q hp hq =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p j hp =>
    have hm := hp.mul (h j)
    have key : ∀ i, eval (fun i => φ i x) (pderiv i (p * X j)) * φ' i =
        eval (fun i => φ i x) (pderiv i p) * φ' i * φ j x +
          (if j = i then eval (fun i => φ i x) p * φ' i else 0) := by
      intro i
      rw [Derivation.leibniz, pderiv_X]
      by_cases hij : j = i
      · subst hij
        simp only [Pi.single_eq_same, smul_eq_mul, mul_one, map_add, map_mul, eval_X, ite_true]
        ring
      · simp only [Pi.single_apply, hij, ite_false, smul_eq_mul, mul_zero, zero_add, map_mul,
          eval_X, add_zero]
        ring
    convert hm using 1
    · funext t
      simp
    · rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib, Finset.sum_ite_eq,
        if_pos (Finset.mem_univ _), Finset.sum_mul]

/-! ### 2. Exp-polynomials along a curve -/

/-- Variables: `inl false` is x, `inl true` is eˣ, `inr (j, false)` is w_j, `inr (j, true)` is e^{w_j}. -/
abbrev Var (n : ℕ) := Bool ⊕ (Fin n × Bool)

variable {n : ℕ}

/-- The point (x, eˣ, γ(x), e^{γ(x)}). -/
noncomputable def pt (γ : Fin n → ℝ → ℝ) (x : ℝ) : Var n → ℝ
  | .inl false => x
  | .inl true => Real.exp x
  | .inr (j, false) => γ j x
  | .inr (j, true) => Real.exp (γ j x)

/-- The coordinate functions x, eˣ, γ_j, e^{γ_j}. -/
noncomputable def coord (γ : Fin n → ℝ → ℝ) (σ : Var n) : ℝ → ℝ := fun x => pt γ x σ

/-- The w-Jacobian of G_i(x, w) = g_i(x, eˣ, w, e^w) along the curve: ∂_{w_j}g_i + ∂_{e^{w_j}}g_i·e^{w_j}. -/
noncomputable def jac (g : Fin n → MvPolynomial (Var n) ℝ) (γ : Fin n → ℝ → ℝ) (x : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => eval (pt γ x) (pderiv (.inr (j, false)) (g i)) +
    eval (pt γ x) (pderiv (.inr (j, true)) (g i)) * Real.exp (γ j x)

/-- The x-derivative of G_i along the curve: ∂_x g_i + ∂_{eˣ} g_i·eˣ. -/
noncomputable def jx (g : Fin n → MvPolynomial (Var n) ℝ) (γ : Fin n → ℝ → ℝ) (x : ℝ) : Fin n → ℝ :=
  fun i => eval (pt γ x) (pderiv (.inl false) (g i)) +
    eval (pt γ x) (pderiv (.inl true) (g i)) * Real.exp x

/-- The derivatives of the coordinates, given derivatives γ′ of the γ_j. -/
noncomputable def coord' (γ : Fin n → ℝ → ℝ) (γ' : Fin n → ℝ) (x : ℝ) : Var n → ℝ
  | .inl false => 1
  | .inl true => Real.exp x
  | .inr (j, false) => γ' j
  | .inr (j, true) => Real.exp (γ j x) * γ' j

lemma hasDerivAt_coord {γ : Fin n → ℝ → ℝ} {γ' : Fin n → ℝ} {x : ℝ}
    (h : ∀ j, HasDerivAt (γ j) (γ' j) x) (σ : Var n) :
    HasDerivAt (coord γ σ) (coord' γ γ' x σ) x := by
  rcases σ with (_ | _) | ⟨j, _ | _⟩
  · exact hasDerivAt_id x
  · exact Real.hasDerivAt_exp x
  · exact h j
  · exact (h j).exp

/-- Differentiating G_i(x, γ(x)): the derivative is jx_i + Σ_j jac_{ij} γ_j′. -/
lemma hasDerivAt_G (g : MvPolynomial (Var n) ℝ) {γ : Fin n → ℝ → ℝ} {γ' : Fin n → ℝ} {x : ℝ}
    (h : ∀ j, HasDerivAt (γ j) (γ' j) x) :
    HasDerivAt (fun t => eval (pt γ t) g)
      ((eval (pt γ x) (pderiv (.inl false) g) + eval (pt γ x) (pderiv (.inl true) g) * Real.exp x) +
        ∑ j, (eval (pt γ x) (pderiv (.inr (j, false)) g) +
          eval (pt γ x) (pderiv (.inr (j, true)) g) * Real.exp (γ j x)) * γ' j) x := by
  have hd := hasDerivAt_eval g (φ := coord γ) (hasDerivAt_coord h)
  have he : (fun t => eval (fun i => coord γ i t) g) = fun t => eval (pt γ t) g := rfl
  rw [he] at hd
  convert hd using 1
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [coord, coord']
  have : (fun i => pt γ x i) = pt γ x := rfl
  simp only [this]
  rw [add_comm (eval (pt γ x) (pderiv (Sum.inl true) g) * Real.exp x)]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- Implicit differentiation, solved by Cramer's rule: if A v = −b and det A ≠ 0, then
    v_j = det (A with column j replaced by −b) / det A. -/
lemma cramer_solve (A : Matrix (Fin n) (Fin n) ℝ) (b v : Fin n → ℝ) (hv : A.mulVec v = -b)
    (hA : A.det ≠ 0) (j : Fin n) : v j = (A.updateCol j (-b)).det / A.det := by
  have h1 : Matrix.cramer A (A.mulVec v) = A.det • v := by
    rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have h2 := congrFun h1 j
  rw [hv, Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] at h2
  field_simp
  linarith

/-! ### 3. Rational functions of the coordinates -/

namespace InRat'

variable {S : Set (ℝ → ℝ)}

lemma sum {ι : Type*} (s : Finset ι) {u : ι → ℝ → ℝ} (h : ∀ i ∈ s, InRat S (u i)) :
    InRat S (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact InRat.congr (InRat.const 0) (Eventually.of_forall fun x => by simp)
  | insert a s ha ih =>
    refine InRat.congr (InRat.add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) (Eventually.of_forall fun x => ?_)
    simp [Finset.sum_insert ha]

lemma prod {ι : Type*} (s : Finset ι) {u : ι → ℝ → ℝ} (h : ∀ i ∈ s, InRat S (u i)) :
    InRat S (fun x => ∏ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact InRat.congr (InRat.const 1) (Eventually.of_forall fun x => by simp)
  | insert a s ha ih =>
    refine InRat.congr (InRat.mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) (Eventually.of_forall fun x => ?_)
    simp [Finset.prod_insert ha]

lemma det {M : ℝ → Matrix (Fin n) (Fin n) ℝ} (h : ∀ i j, InRat S (fun x => M x i j)) :
    InRat S (fun x => (M x).det) := by
  refine InRat.congr (sum Finset.univ fun σ _ =>
    InRat.mul (InRat.const ((Equiv.Perm.sign σ : ℤ) : ℝ))
      (prod Finset.univ fun i _ => h (σ i) i)) (Eventually.of_forall fun x => ?_)
  simp only [Matrix.det_apply', Pi.mul_apply]

lemma eval_pt {γ : Fin n → ℝ → ℝ} (hS : ∀ σ, coord γ σ ∈ S) (p : MvPolynomial (Var n) ℝ) :
    InRat S (fun x => eval (pt γ x) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact InRat.congr (InRat.const a) (Eventually.of_forall fun x => by simp)
  | add p q hp hq =>
    exact InRat.congr (InRat.add hp hq) (Eventually.of_forall fun x => by simp)
  | mul_X p σ hp =>
    exact InRat.congr (InRat.mul hp (InRat.gen (hS σ)))
      (Eventually.of_forall fun x => by simp [coord])

end InRat'

/-! ### 4. Step 5: a nonsingular witness gives an ADE -/

/-- **Step 5.** Let γ₀, …, γ_{n−1} lie in a Hardy field L together with x, eˣ and the e^{γ_j}, and let
    g₀, …, g_{n−1} be real polynomials in (x, eˣ, w, e^w) with g_i(x, eˣ, γ(x), e^{γ(x)}) = 0 and
    det (∂G_i/∂w_j) ≠ 0 along the curve for large x. Then every γ_j is DA near +∞. -/
theorem isDA_of_witness {L : Subring (ℝ → ℝ)} (hL : IsHardy L) (hx : (fun x : ℝ => x) ∈ L)
    (hexp : Real.exp ∈ L) (γ : Fin n → ℝ → ℝ) (hγ : ∀ j, γ j ∈ L)
    (heγ : ∀ j, (fun x => Real.exp (γ j x)) ∈ L) (g : Fin n → MvPolynomial (Var n) ℝ)
    (hzero : ∀ i, ∀ᶠ x in atTop, eval (pt γ x) (g i) = 0)
    (hdet : ∀ᶠ x in atTop, (jac g γ x).det ≠ 0) (j₀ : Fin n) : IsDANearTop (γ j₀) := by
  classical
  let S : Finset (ℝ → ℝ) := Finset.univ.image (coord γ)
  have hcS : ∀ σ, coord γ σ ∈ (↑S : Set (ℝ → ℝ)) := fun σ =>
    Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ σ))
  have hcL : ∀ σ, coord γ σ ∈ L := by
    rintro ((_ | _) | ⟨j, _ | _⟩)
    · exact hx
    · exact hexp
    · exact hγ j
    · exact heγ j
  -- eventually every γ_j is differentiable
  have hdiff : ∀ᶠ x in atTop, ∀ j, HasDerivAt (γ j) (deriv (γ j) x) x :=
    eventually_all.2 fun j => hL.hasDeriv (hγ j)
  -- eventually jac · γ′ = −jx
  have hlin : ∀ᶠ x in atTop, (jac g γ x).mulVec (fun j => deriv (γ j) x) = -jx g γ x := by
    have hz : ∀ᶠ x in atTop, ∀ i, deriv (fun t => eval (pt γ t) (g i)) x = 0 := by
      refine eventually_all.2 fun i => ?_
      have h0 : (fun t => eval (pt γ t) (g i)) =ᶠ[atTop] fun _ => (0 : ℝ) := hzero i
      filter_upwards [deriv_eventuallyEq h0] with x hx'
      rw [hx', deriv_const_fun]
    filter_upwards [hz, hdiff] with x hz hd
    funext i
    have hD := (hasDerivAt_G (g i) hd).deriv
    rw [hz i] at hD
    simp only [Matrix.mulVec, dotProduct, jac, jx, Pi.neg_apply]
    linarith
  -- so γ_j′ is a rational function of the coordinates
  have hentry : ∀ i j, InRat ↑S (fun x => jac g γ x i j) := fun i j =>
    InRat.add (InRat'.eval_pt hcS _) (InRat.mul (InRat'.eval_pt hcS _) (InRat.gen (hcS (.inr (j, true)))))
  have hjx : ∀ i, InRat ↑S (fun x => -jx g γ x i) := fun i =>
    InRat.neg (InRat.add (InRat'.eval_pt hcS _)
      (InRat.mul (InRat'.eval_pt hcS _) (InRat.gen (hcS (.inl true)))))
  have hγ' : ∀ j, InRat ↑S (deriv (γ j)) := by
    intro j
    have hnum : InRat ↑S (fun x => ((jac g γ x).updateCol j (-jx g γ x)).det) := by
      refine InRat'.det fun a b => ?_
      by_cases hb : b = j
      · subst hb
        refine InRat.congr (hjx a) (Eventually.of_forall fun x => ?_)
        simp [Matrix.updateCol_self]
      · refine InRat.congr (hentry a b) (Eventually.of_forall fun x => ?_)
        simp [Matrix.updateCol_ne hb]
    refine InRat.congr (InRat.mul hnum (InRat.inv (InRat'.det hentry))) ?_
    filter_upwards [hlin, hdet] with x hl hd
    rw [cramer_solve _ _ _ hl hd j]
    simp [div_eq_mul_inv]
  -- the derivative of every coordinate is rational in the coordinates
  have hd : ∀ s ∈ S, InRat ↑S (deriv s) := by
    intro s hs
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hs
    rcases σ with (_ | _) | ⟨j, _ | _⟩
    · refine InRat.congr (InRat.const 1) (Eventually.of_forall fun x => ?_)
      show (1 : ℝ) = deriv (fun x : ℝ => x) x
      rw [deriv_id'']
    · refine InRat.congr (InRat.gen (hcS (.inl true))) (Eventually.of_forall fun x => ?_)
      show Real.exp x = deriv (fun x => Real.exp x) x
      rw [Real.deriv_exp]
    · exact hγ' j
    · refine InRat.congr (InRat.mul (InRat.gen (hcS (.inr (j, true)))) (hγ' j)) ?_
      filter_upwards [hdiff] with x hdx
      show Real.exp (γ j x) * deriv (γ j) x = deriv (fun x => Real.exp (γ j x)) x
      rw [((hdx j).exp).deriv]
  exact isDA_of_inRat hL (fun s hs => by
      obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hs
      exact hcL σ) hd (InRat.gen (hcS (.inr (j₀, false))))

/-! ### 5. Proposition C.1 and the strong branch lemma, from named hypotheses -/

/-- A *nonsingular witness* for f in L: the output of Steps 1–4 of the paper's proof. -/
def HasNonsingularWitness (L : Subring (ℝ → ℝ)) (f : ℝ → ℝ) : Prop :=
  ∃ (m : ℕ) (γ : Fin (m + 1) → ℝ → ℝ) (g : Fin (m + 1) → MvPolynomial (Var (m + 1)) ℝ),
    (∀ j, γ j ∈ L) ∧ (∀ j, (fun x => Real.exp (γ j x)) ∈ L) ∧
    (∀ i, ∀ᶠ x in atTop, eval (pt γ x) (g i) = 0) ∧
    (∀ᶠ x in atTop, (jac g γ x).det ≠ 0) ∧ (∀ᶠ x in atTop, γ 0 x = f x)

/-- **(W)**, for a class `Def` of unary functions (in the paper: those definable in ℝ_exp with
    parameters). Their germs form a Hardy field L containing x and eˣ (o-minimality of ℝ_exp);
    each has a nonsingular witness in L (Steps 1–4: Wilkie's model completeness, definable choice,
    and the curve-choice, constant-rank and nearest-point arguments); and the class is closed
    under f ↦ f(· + a) + c. -/
structure RexpFacts (Def : (ℝ → ℝ) → Prop) : Prop where
  hardy : ∃ L : Subring (ℝ → ℝ), IsHardy L ∧ (fun x : ℝ => x) ∈ L ∧ Real.exp ∈ L ∧
    ∀ f, Def f → HasNonsingularWitness L f
  shift : ∀ f (a c : ℝ), Def f → Def (fun t => f (t + a) + c)

/-- **Proposition C.1**, given (W): every function of the class is DA near +∞. -/
theorem rexp_isDA {Def : (ℝ → ℝ) → Prop} (hW : RexpFacts Def) {f : ℝ → ℝ} (hf : Def f) :
    IsDANearTop f := by
  obtain ⟨L, hL, hx, hexp, hwit⟩ := hW.hardy
  obtain ⟨m, γ, g, hγ, heγ, hz, hdet, h0⟩ := hwit f hf
  obtain ⟨b, hb⟩ := eventually_atTop.1 h0
  exact (isDA_of_witness hL hx hexp γ hγ heγ g hz hdet 0).congr hb

/-- ψ(x+1) − ψ(1), the real interpolation of H_n. -/
noncomputable def Hreal (x : ℝ) : ℝ := psi (x + 1) - psi 1

lemma Hreal_nat (k : ℕ) : Hreal k = (harmonic k : ℝ) := by
  induction k with
  | zero => simp [Hreal]
  | succ k ih =>
    have h := psi_add_one (x := (k : ℝ) + 1) (by positivity)
    simp only [Hreal] at ih ⊢
    rw [harmonic_succ]
    push_cast
    rw [h]
    linarith

/-- **(T)**, o-minimality of ℝ_{𝒢,exp}: for f in the class, {t : f t = ψ(t+1) − ψ(1)} is bounded
    above or contains a ray. -/
def TameH (Def : (ℝ → ℝ) → Prop) : Prop :=
  ∀ f, Def f → BddAbove {t : ℝ | f t = Hreal t} ∨ ∃ a, Ioi a ⊆ {t : ℝ | f t = Hreal t}

/-- **Strong branch lemma**, given (W) and (T): a function of the class equals H_n for only
    finitely many n. -/
theorem strong_branch {Def : (ℝ → ℝ) → Prop} (hW : RexpFacts Def) (hT : TameH Def)
    {E : ℝ → ℝ} (hE : Def E) : {k : ℕ | E k = (harmonic k : ℝ)}.Finite := by
  rcases hT E hE with ⟨B, hB⟩ | ⟨a, ha⟩
  · refine (Set.finite_Iic ⌈B⌉₊).subset fun k hk => ?_
    have hk' : (k : ℝ) ∈ {t : ℝ | E t = Hreal t} := by
      show E k = Hreal k
      rw [Hreal_nat]; exact hk
    have := hB hk'
    exact Set.mem_Iic.2 (Nat.cast_le.1 (this.trans (Nat.le_ceil B)))
  · exfalso
    have hD := rexp_isDA hW (hW.shift E (-1) (psi 1) hE)
    refine F4b_holds (hD.congr (b := a + 2) fun x hx => ?_)
    have h := ha (show x - 1 ∈ Ioi a from by simp only [mem_Ioi]; linarith)
    simp only [mem_ofPred_eq, Hreal] at h
    simp only [← sub_eq_add_neg, h, sub_add_cancel]

end RexpDA

end HarmonicLE

#print axioms HarmonicLE.RexpDA.isDA_of_witness
#print axioms HarmonicLE.RexpDA.rexp_isDA
#print axioms HarmonicLE.RexpDA.strong_branch
