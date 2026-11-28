/-
  Phase 5 of the Lean plan: hypothesis F1 of `Skeleton.lean`,

      every LE formula defined on a half-line is eventually = 0, > 0 or < 0.

  Route (Hardy, Bourbaki, Rosenlicht), kept as elementary as possible:
    * `Trich f`    : f is eventually = 0, eventually > 0 or eventually < 0.
    * Slope lemma  : if G has derivative G' near +∞ and `Trich G'`, then `Trich G`
                     (G' > 0 ⇒ G strictly increasing ⇒ at most one sign change; G' = 0 ⇒ G constant).
    * `IsHardy K`  : K is a subring of ℝ → ℝ containing the constants, closed under pointwise
                     inverse, eventual equality and `deriv`, whose elements are eventually
                     differentiable and satisfy `Trich`. (A Hardy field, written with functions
                     instead of germs.)
    * Extension    : if y′ = a·y + b near +∞ with a, b ∈ K, and for every n there is a positive w
                     with w′ = −n·a·w (w = 1 when a = 0, w = y⁻ⁿ when b = 0), then every polynomial
                     p(y) with coefficients in K satisfies `Trich`, by induction on the degree:
                     after dividing by the top coefficient, (p(y)·w)′ = w·r(y) with deg r < deg p.
                     Hence K(y) = {p(y)/q(y)} is again Hardy.
    * Induction over formulas: x and log u use y′ ∈ K; exp u and u^(1/m) use y′/y ∈ K;
                     +, ·, −, 1/u stay inside the field. Starting from the constants gives F1.
-/
import Skeleton
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Polynomial.Derivative

namespace HarmonicLE

open Filter Topology Set Polynomial

/-! ### Eventual sign -/

/-- `f` is eventually zero, eventually positive or eventually negative. -/
def Trich (f : ℝ → ℝ) : Prop :=
  (∀ᶠ x in atTop, f x = 0) ∨ (∀ᶠ x in atTop, 0 < f x) ∨ (∀ᶠ x in atTop, f x < 0)

namespace Trich

lemma congr {f g : ℝ → ℝ} (hf : Trich f) (h : f =ᶠ[atTop] g) : Trich g := by
  rcases hf with hf | hf | hf
  · left; filter_upwards [hf, h] with x h1 h2; rw [← h2]; exact h1
  · right; left; filter_upwards [hf, h] with x h1 h2; rw [← h2]; exact h1
  · right; right; filter_upwards [hf, h] with x h1 h2; rw [← h2]; exact h1

lemma const (c : ℝ) : Trich fun _ => c := by
  rcases lt_trichotomy c 0 with h | h | h
  · right; right; exact Eventually.of_forall fun _ => h
  · left; exact Eventually.of_forall fun _ => h
  · right; left; exact Eventually.of_forall fun _ => h

lemma of_pos {f : ℝ → ℝ} (h : ∀ᶠ x in atTop, 0 < f x) : Trich f := Or.inr (Or.inl h)

lemma neg {f : ℝ → ℝ} (hf : Trich fun x => -f x) : Trich f := by
  rcases hf with hf | hf | hf
  · left; filter_upwards [hf] with x h; linarith
  · right; right; filter_upwards [hf] with x h; linarith
  · right; left; filter_upwards [hf] with x h; linarith

lemma mul {f g : ℝ → ℝ} (hf : Trich f) (hg : Trich g) : Trich fun x => f x * g x := by
  rcases hf with hf | hf | hf
  · left; filter_upwards [hf] with x h; simp [h]
  all_goals rcases hg with hg | hg | hg
  · left; filter_upwards [hg] with x h; simp [h]
  · right; left; filter_upwards [hf, hg] with x h1 h2; exact mul_pos h1 h2
  · right; right; filter_upwards [hf, hg] with x h1 h2; exact mul_neg_of_pos_of_neg h1 h2
  · left; filter_upwards [hg] with x h; simp [h]
  · right; right; filter_upwards [hf, hg] with x h1 h2; exact mul_neg_of_neg_of_pos h1 h2
  · right; left; filter_upwards [hf, hg] with x h1 h2; exact mul_pos_of_neg_of_neg h1 h2

lemma inv {f : ℝ → ℝ} (hf : Trich f) : Trich fun x => (f x)⁻¹ := by
  rcases hf with hf | hf | hf
  · left; filter_upwards [hf] with x h; simp [h]
  · right; left; filter_upwards [hf] with x h; exact inv_pos.2 h
  · right; right; filter_upwards [hf] with x h
    have h' : f x * (f x)⁻¹ = 1 := mul_inv_cancel₀ h.ne
    nlinarith

lemma div {f g : ℝ → ℝ} (hf : Trich f) (hg : Trich g) : Trich fun x => f x / g x :=
  (hf.mul hg.inv).congr (Eventually.of_forall fun x => (div_eq_mul_inv (f x) (g x)).symm)

/-- Slope lemma, positive case. -/
lemma of_hasDerivAt_pos {G G' : ℝ → ℝ} (hd : ∀ᶠ x in atTop, HasDerivAt G (G' x) x)
    (hp : ∀ᶠ x in atTop, 0 < G' x) : Trich G := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 (hd.and hp)
  have hmono : StrictMonoOn G (Ici b) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici b)
    · intro x hx; exact (hb x hx).1.continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx' : b ≤ x := le_of_lt hx
      rw [(hb x hx').1.deriv]; exact (hb x hx').2
  by_cases h : ∃ x₀, b ≤ x₀ ∧ 0 < G x₀
  · obtain ⟨x₀, hx₀, hpos⟩ := h
    right; left
    filter_upwards [eventually_ge_atTop x₀] with x hx
    rcases eq_or_lt_of_le hx with h | h
    · rw [← h]; exact hpos
    · exact hpos.trans (hmono (show x₀ ∈ Ici b from hx₀) (show x ∈ Ici b from le_trans hx₀ hx) h)
  · push Not at h
    right; right
    filter_upwards [eventually_ge_atTop b] with x hx
    have h1 : G x < G (x + 1) :=
      hmono (show x ∈ Ici b from hx) (show x + 1 ∈ Ici b by simp only [mem_Ici]; linarith)
        (by linarith)
    exact lt_of_lt_of_le h1 (h (x + 1) (by linarith))

/-- Slope lemma, zero case. -/
lemma of_hasDerivAt_zero {G G' : ℝ → ℝ} (hd : ∀ᶠ x in atTop, HasDerivAt G (G' x) x)
    (hz : ∀ᶠ x in atTop, G' x = 0) : Trich G := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 (hd.and hz)
  have hconst : ∀ x ≥ b, G x = G b := by
    intro x hx
    refine constant_of_has_deriv_right_zero (f := G) (a := b) (b := x)
      (fun t ht => (hb t ht.1).1.continuousAt.continuousWithinAt) (fun t ht => ?_) x ⟨hx, le_rfl⟩
    have h1 := (hb t ht.1).1
    rw [(hb t ht.1).2] at h1
    exact h1.hasDerivWithinAt
  refine (Trich.const (G b)).congr ?_
  filter_upwards [eventually_ge_atTop b] with x hx using (hconst x hx).symm

/-- **Slope lemma.** If G′ has an eventual sign, so does G. -/
lemma of_hasDerivAt {G G' : ℝ → ℝ} (hd : ∀ᶠ x in atTop, HasDerivAt G (G' x) x) (h : Trich G') :
    Trich G := by
  rcases h with h | h | h
  · exact of_hasDerivAt_zero hd h
  · exact of_hasDerivAt_pos hd h
  · apply Trich.neg
    exact of_hasDerivAt_pos (G' := fun x => -G' x) (hd.mono fun x hx => hx.fun_neg)
      (h.mono fun x hx => by linarith)

end Trich

/-! ### Eventual equality near +∞ -/

lemma eventually_nhds_of_atTop {f g : ℝ → ℝ} (h : f =ᶠ[atTop] g) :
    ∀ᶠ x in atTop, f =ᶠ[𝓝 x] g := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 h
  filter_upwards [eventually_gt_atTop b] with x hx
  filter_upwards [Ioi_mem_nhds hx] with t ht using hb t (le_of_lt ht)

lemma deriv_eventuallyEq {f g : ℝ → ℝ} (h : f =ᶠ[atTop] g) : deriv f =ᶠ[atTop] deriv g :=
  (eventually_nhds_of_atTop h).mono fun _ hx => hx.deriv_eq

/-! ### Hardy fields (as subrings of functions) -/

/-- A Hardy field containing ℝ, written with functions instead of germs. -/
structure IsHardy (K : Subring (ℝ → ℝ)) : Prop where
  const_mem : ∀ c : ℝ, (fun _ => c) ∈ K
  inv_mem : ∀ {f}, f ∈ K → f⁻¹ ∈ K
  congr : ∀ {f g}, f ∈ K → f =ᶠ[atTop] g → g ∈ K
  hasDeriv : ∀ {f}, f ∈ K → ∀ᶠ x in atTop, HasDerivAt f (deriv f x) x
  deriv_mem : ∀ {f}, f ∈ K → deriv f ∈ K
  trich : ∀ {f}, f ∈ K → Trich f

/-! #### The constants -/

/-- Functions that are eventually constant. -/
def constField : Subring (ℝ → ℝ) where
  carrier := {f | ∃ c : ℝ, f =ᶠ[atTop] fun _ => c}
  zero_mem' := ⟨0, Eventually.of_forall fun _ => rfl⟩
  one_mem' := ⟨1, Eventually.of_forall fun _ => rfl⟩
  add_mem' := by
    rintro f g ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c + d, by filter_upwards [hc, hd] with x h1 h2; simp [h1, h2]⟩
  mul_mem' := by
    rintro f g ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c * d, by filter_upwards [hc, hd] with x h1 h2; simp [h1, h2]⟩
  neg_mem' := by
    rintro f ⟨c, hc⟩
    exact ⟨-c, by filter_upwards [hc] with x h; simp [h]⟩

lemma mem_constField {f : ℝ → ℝ} : f ∈ constField ↔ ∃ c : ℝ, f =ᶠ[atTop] fun _ => c := Iff.rfl

theorem isHardy_constField : IsHardy constField where
  const_mem c := mem_constField.2 ⟨c, EventuallyEq.rfl⟩
  inv_mem := by
    intro f hf
    obtain ⟨c, hc⟩ := mem_constField.1 hf
    exact mem_constField.2 ⟨c⁻¹, by filter_upwards [hc] with x h; simp [h]⟩
  congr := by
    intro f g hf hfg
    obtain ⟨c, hc⟩ := mem_constField.1 hf
    exact mem_constField.2 ⟨c, hfg.symm.trans hc⟩
  hasDeriv := by
    intro f hf
    obtain ⟨c, hc⟩ := mem_constField.1 hf
    filter_upwards [eventually_nhds_of_atTop hc] with x hx
    have h := (hasDerivAt_const x c).congr_of_eventuallyEq hx
    rw [h.deriv]; exact h
  deriv_mem := by
    intro f hf
    obtain ⟨c, hc⟩ := mem_constField.1 hf
    refine mem_constField.2 ⟨0, ?_⟩
    filter_upwards [eventually_nhds_of_atTop hc] with x hx
    exact ((hasDerivAt_const x c).congr_of_eventuallyEq hx).deriv
  trich := by
    intro f hf
    obtain ⟨c, hc⟩ := mem_constField.1 hf
    exact (Trich.const c).congr hc.symm

/-! #### Polynomials over K evaluated at a function y -/

/-- p(y) for a polynomial p with coefficients in K. -/
noncomputable def ev (K : Subring (ℝ → ℝ)) (y : ℝ → ℝ) (p : Polynomial K) : ℝ → ℝ :=
  p.eval₂ K.subtype y

section ev

variable {K : Subring (ℝ → ℝ)} {y : ℝ → ℝ}

@[simp] lemma ev_add (p q : Polynomial K) (x : ℝ) : ev K y (p + q) x = ev K y p x + ev K y q x := by
  simp [ev]
@[simp] lemma ev_mul (p q : Polynomial K) (x : ℝ) : ev K y (p * q) x = ev K y p x * ev K y q x := by
  simp [ev]
@[simp] lemma ev_neg (p : Polynomial K) (x : ℝ) : ev K y (-p) x = -ev K y p x := by
  simp [ev]
@[simp] lemma ev_sub (p q : Polynomial K) (x : ℝ) : ev K y (p - q) x = ev K y p x - ev K y q x := by
  simp [ev]
@[simp] lemma ev_pow (p : Polynomial K) (n : ℕ) (x : ℝ) : ev K y (p ^ n) x = ev K y p x ^ n := by
  induction n with
  | zero => simp [ev]
  | succ k ih => rw [pow_succ, ev_mul, ih, pow_succ]
@[simp] lemma ev_C (c : K) (x : ℝ) : ev K y (C c) x = (c : ℝ → ℝ) x := by
  simp [ev]
@[simp] lemma ev_X (x : ℝ) : ev K y X x = y x := by
  simp [ev]
@[simp] lemma ev_zero (x : ℝ) : ev K y 0 x = 0 := by
  simp [ev]
@[simp] lemma ev_one (x : ℝ) : ev K y 1 x = 1 := by
  simp [ev]
@[simp] lemma ev_monomial (n : ℕ) (c : K) (x : ℝ) :
    ev K y (monomial n c) x = (c : ℝ → ℝ) x * y x ^ n := by
  simp [ev, eval₂_monomial]
lemma ev_finsetSum {ι : Type*} (s : Finset ι) (f : ι → Polynomial K) (x : ℝ) :
    ev K y (∑ i ∈ s, f i) x = ∑ i ∈ s, ev K y (f i) x := by
  simp [ev, eval₂_finsetSum, Finset.sum_apply]
lemma ev_apply (p : Polynomial K) (x : ℝ) :
    ev K y p x = ∑ n ∈ p.support, (p.coeff n : ℝ → ℝ) x * y x ^ n := by
  simp [ev, eval₂_eq_sum, Polynomial.sum_def, Finset.sum_apply]

end ev

/-! #### Differentiating p(y) -/

section deriv

variable {K : Subring (ℝ → ℝ)} (hK : IsHardy K)
include hK

/-- `deriv` as a map K → K. -/
noncomputable def dK (f : K) : K := ⟨deriv (f : ℝ → ℝ), hK.deriv_mem f.2⟩

@[simp] lemma coe_dK (f : K) : (dK hK f : ℝ → ℝ) = deriv (f : ℝ → ℝ) := rfl

lemma dK_zero : dK hK 0 = 0 := by
  apply Subtype.ext
  funext x
  simp only [coe_dK, ZeroMemClass.coe_zero, Pi.zero_apply]
  exact deriv_const x (0 : ℝ)

/-- Differentiate the coefficients. -/
noncomputable def derivCoeffs (p : Polynomial K) : Polynomial K :=
  ∑ n ∈ p.support, monomial n (dK hK (p.coeff n))

lemma coeff_derivCoeffs (p : Polynomial K) (m : ℕ) :
    (derivCoeffs hK p).coeff m = dK hK (p.coeff m) := by
  classical
  simp only [derivCoeffs, finsetSum_coeff, coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, dK_zero]

/-- If y′ = a·y + b, then (p(y))′ = (Dpoly p)(y). -/
noncomputable def Dpoly (a b : K) (p : Polynomial K) : Polynomial K :=
  derivCoeffs hK p + derivative p * (C a * X + C b)

lemma coeff_Dpoly (a b : K) (p : Polynomial K) (m : ℕ) :
    (Dpoly hK a b p).coeff m =
      dK hK (p.coeff m) + a * (p.coeff m * m) + b * (p.coeff (m + 1) * ((m : K) + 1)) := by
  have h : derivative p * (C a * X + C b) = C a * (derivative p * X) + C b * derivative p := by ring
  rw [Dpoly, coeff_add, coeff_derivCoeffs, h, coeff_add, coeff_C_mul, coeff_C_mul,
    coeff_derivative]
  cases m with
  | zero => simp
  | succ k => rw [coeff_mul_X, coeff_derivative]; push_cast; ring

variable {y : ℝ → ℝ} {a b : K}

lemma hasDerivAt_ev (hy : ∀ᶠ x in atTop, HasDerivAt y ((a : ℝ → ℝ) x * y x + (b : ℝ → ℝ) x) x)
    (p : Polynomial K) :
    ∀ᶠ x in atTop, HasDerivAt (ev K y p) (ev K y (Dpoly hK a b p) x) x := by
  have hc : ∀ᶠ x in atTop, ∀ n ∈ p.support,
      HasDerivAt (p.coeff n : ℝ → ℝ) (deriv (p.coeff n : ℝ → ℝ) x) x :=
    (eventually_all_finset _).2 fun n _ => hK.hasDeriv (p.coeff n).2
  filter_upwards [hc, hy] with x hcx hyx
  have hfun : ev K y p = fun t => ∑ n ∈ p.support, (p.coeff n : ℝ → ℝ) t * y t ^ n :=
    funext (ev_apply p)
  rw [hfun]
  refine (HasDerivAt.fun_sum (u := p.support)
    (A := fun n t => (p.coeff n : ℝ → ℝ) t * y t ^ n)
    (A' := fun n => deriv (p.coeff n : ℝ → ℝ) x * y x ^ n +
      (p.coeff n : ℝ → ℝ) x * ((n : ℝ) * y x ^ (n - 1) * ((a : ℝ → ℝ) x * y x + (b : ℝ → ℝ) x)))
    (fun n hn => (hcx n hn).fun_mul (hyx.fun_pow n))).congr_deriv ?_
  rw [Dpoly, derivCoeffs, derivative_apply, Polynomial.sum_def]
  simp only [ev_add, ev_mul, ev_finsetSum, ev_monomial, ev_C, ev_X, ev_pow, coe_dK,
    Subring.coe_mul, Subring.coe_natCast, Pi.mul_apply, Pi.natCast_apply]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

/-- **Key lemma.** Every polynomial in y with coefficients in K has an eventual sign. -/
theorem trich_ev_aux
    (hy : ∀ᶠ x in atTop, HasDerivAt y ((a : ℝ → ℝ) x * y x + (b : ℝ → ℝ) x) x)
    (hw : ∀ n : ℕ, ∃ w : ℝ → ℝ, (∀ᶠ x in atTop, 0 < w x) ∧
      ∀ᶠ x in atTop, HasDerivAt w (-((n : ℝ) * (a : ℝ → ℝ) x * w x)) x) :
    ∀ n : ℕ, ∀ p : Polynomial K, (∀ m, n ≤ m → p.coeff m = 0) → Trich (ev K y p) := by
  intro n
  induction n with
  | zero =>
    intro p hp
    have hp0 : p = 0 := Polynomial.ext_iff.2 fun m => by rw [hp m (Nat.zero_le m), coeff_zero]
    subst hp0
    left; exact Eventually.of_forall fun x => by simp
  | succ n ih =>
    intro p hp
    set c : K := p.coeff n with hc
    have herase : ∀ m, n ≤ m → (p.erase n).coeff m = 0 := by
      intro m hm
      rw [coeff_erase]
      split_ifs with h
      · rfl
      · exact hp m (by omega)
    have hev_erase : ∀ x, ev K y p x = ev K y (p.erase n) x + (c : ℝ → ℝ) x * y x ^ n := by
      intro x
      conv_lhs => rw [← monomial_add_erase p n]
      rw [ev_add, ev_monomial]; ring
    -- The case where the top coefficient is eventually nonzero.
    have main : (∀ᶠ x in atTop, (c : ℝ → ℝ) x ≠ 0) → Trich (ev K y p) := by
      intro hne
      let ci : K := ⟨(c : ℝ → ℝ)⁻¹, hK.inv_mem c.2⟩
      let q : Polynomial K := C ci * p
      have hq : ∀ m, n + 1 ≤ m → q.coeff m = 0 := fun m hm => by
        show (C ci * p).coeff m = 0
        rw [coeff_C_mul, hp m hm, mul_zero]
      have hqn : q.coeff n = ci * c := by
        show (C ci * p).coeff n = ci * c
        rw [coeff_C_mul]
      let E : Polynomial K := Dpoly hK a b q - C ((n : K) * a) * q
      have hEcoeff : ∀ m, E.coeff m = dK hK (q.coeff m) + a * (q.coeff m * m) +
          b * (q.coeff (m + 1) * ((m : K) + 1)) - (n : K) * a * q.coeff m := by
        intro m
        show (Dpoly hK a b q - C ((n : K) * a) * q).coeff m = _
        rw [coeff_sub, coeff_C_mul, coeff_Dpoly]
      let r : Polynomial K := E.erase n
      have hr : ∀ m, n ≤ m → r.coeff m = 0 := by
        intro m hm
        show (E.erase n).coeff m = 0
        rw [coeff_erase]
        split_ifs with h
        · rfl
        · rw [hEcoeff, hq m (by omega), hq (m + 1) (by omega), dK_zero]; ring
      have htop : ∀ᶠ x in atTop, (dK hK (q.coeff n) : ℝ → ℝ) x = 0 := by
        have h1 : ((q.coeff n : K) : ℝ → ℝ) =ᶠ[atTop] fun _ => 1 := by
          filter_upwards [hne] with x hx
          rw [hqn]
          simp [ci, hx]
        filter_upwards [deriv_eventuallyEq h1] with x hx
        rw [coe_dK, hx]
        exact deriv_const x (1 : ℝ)
      have hEn : E.coeff n = dK hK (q.coeff n) := by
        rw [hEcoeff, hq (n + 1) le_rfl]; ring
      have hEr : ∀ᶠ x in atTop, ev K y E x = ev K y r x := by
        filter_upwards [htop] with x hx
        conv_lhs => rw [← monomial_add_erase E n]
        rw [ev_add, ev_monomial, hEn, hx, zero_mul, zero_add]
      have hEval : ∀ x, ev K y E x = ev K y (Dpoly hK a b q) x - n * (a : ℝ → ℝ) x * ev K y q x := by
        intro x
        show ev K y (Dpoly hK a b q - C ((n : K) * a) * q) x = _
        simp only [ev_sub, ev_mul, ev_C, Subring.coe_mul, Subring.coe_natCast, Pi.mul_apply,
          Pi.natCast_apply]
      obtain ⟨w, hwpos, hwd⟩ := hw n
      have hG : ∀ᶠ x in atTop,
          HasDerivAt (fun t => ev K y q t * w t) (w x * ev K y r x) x := by
        filter_upwards [hasDerivAt_ev hK hy q, hwd, hEr] with x h1 h2 h3
        refine (h1.fun_mul h2).congr_deriv ?_
        rw [← h3, hEval]; ring
      have hTr : Trich fun x => w x * ev K y r x := (Trich.of_pos hwpos).mul (ih r hr)
      have hTG : Trich fun t => ev K y q t * w t := Trich.of_hasDerivAt hG hTr
      have hTq : Trich (ev K y q) := by
        refine (hTG.div (Trich.of_pos hwpos)).congr ?_
        filter_upwards [hwpos] with x hx
        field_simp
      refine ((hK.trich c.2).mul hTq).congr ?_
      filter_upwards [hne] with x hx
      have hqx : ev K y q x = ((c : ℝ → ℝ) x)⁻¹ * ev K y p x := by
        show ev K y (C ci * p) x = _
        rw [ev_mul, ev_C]; rfl
      rw [hqx, mul_inv_cancel_left₀ hx]
    rcases hK.trich c.2 with h0 | hpos | hneg
    · refine (ih _ herase).congr ?_
      filter_upwards [h0] with x hx
      rw [hev_erase x, hx]; ring
    · exact main (hpos.mono fun x h => h.ne')
    · exact main (hneg.mono fun x h => h.ne)

theorem trich_ev
    (hy : ∀ᶠ x in atTop, HasDerivAt y ((a : ℝ → ℝ) x * y x + (b : ℝ → ℝ) x) x)
    (hw : ∀ n : ℕ, ∃ w : ℝ → ℝ, (∀ᶠ x in atTop, 0 < w x) ∧
      ∀ᶠ x in atTop, HasDerivAt w (-((n : ℝ) * (a : ℝ → ℝ) x * w x)) x)
    (p : Polynomial K) : Trich (ev K y p) :=
  trich_ev_aux hK hy hw (p.natDegree + 1) p fun _ hm => coeff_eq_zero_of_natDegree_lt (by omega)

end deriv

/-! #### The extension K(y) -/

/-- K(y): quotients p(y)/q(y) with q(y) eventually nonzero, up to eventual equality. -/
def adjoin (K : Subring (ℝ → ℝ)) (y : ℝ → ℝ) : Subring (ℝ → ℝ) where
  carrier := {h | ∃ p q : Polynomial K, (∀ᶠ x in atTop, ev K y q x ≠ 0) ∧
    h =ᶠ[atTop] fun x => ev K y p x / ev K y q x}
  zero_mem' := ⟨0, 1, Eventually.of_forall fun x => by simp,
    Eventually.of_forall fun x => by simp⟩
  one_mem' := ⟨1, 1, Eventually.of_forall fun x => by simp,
    Eventually.of_forall fun x => by simp⟩
  add_mem' := by
    rintro f g ⟨p, q, hq, hf⟩ ⟨r, s, hs, hg⟩
    refine ⟨p * s + r * q, q * s, ?_, ?_⟩
    · filter_upwards [hq, hs] with x h1 h2; simp [h1, h2]
    · filter_upwards [hq, hs, hf, hg] with x h1 h2 h3 h4
      simp only [Pi.add_apply, h3, h4, ev_add, ev_mul]
      field_simp
  mul_mem' := by
    rintro f g ⟨p, q, hq, hf⟩ ⟨r, s, hs, hg⟩
    refine ⟨p * r, q * s, ?_, ?_⟩
    · filter_upwards [hq, hs] with x h1 h2; simp [h1, h2]
    · filter_upwards [hf, hg] with x h3 h4
      simp only [Pi.mul_apply, h3, h4, ev_mul]
      rw [div_mul_div_comm]
  neg_mem' := by
    rintro f ⟨p, q, hq, hf⟩
    refine ⟨-p, q, hq, ?_⟩
    filter_upwards [hf] with x h
    simp only [Pi.neg_apply, h, ev_neg, neg_div]

lemma mem_adjoin {K : Subring (ℝ → ℝ)} {y f : ℝ → ℝ} :
    f ∈ adjoin K y ↔ ∃ p q : Polynomial K, (∀ᶠ x in atTop, ev K y q x ≠ 0) ∧
      f =ᶠ[atTop] fun x => ev K y p x / ev K y q x := Iff.rfl

section adjoin

variable {K : Subring (ℝ → ℝ)} (hK : IsHardy K) {y : ℝ → ℝ} {a b : K}
  (hy : ∀ᶠ x in atTop, HasDerivAt y ((a : ℝ → ℝ) x * y x + (b : ℝ → ℝ) x) x)
  (hw : ∀ n : ℕ, ∃ w : ℝ → ℝ, (∀ᶠ x in atTop, 0 < w x) ∧
      ∀ᶠ x in atTop, HasDerivAt w (-((n : ℝ) * (a : ℝ → ℝ) x * w x)) x)
include hK hy

lemma le_adjoin : K ≤ adjoin K y := by
  intro f hf
  exact mem_adjoin.2 ⟨C ⟨f, hf⟩, 1, Eventually.of_forall fun x => by simp,
    Eventually.of_forall fun x => by simp⟩

lemma self_mem_adjoin : y ∈ adjoin K y :=
  mem_adjoin.2 ⟨X, 1, Eventually.of_forall fun x => by simp, Eventually.of_forall fun x => by simp⟩

lemma hasDerivAt_of_mem_adjoin {f : ℝ → ℝ} (hf : f ∈ adjoin K y) :
    ∃ p q : Polynomial K, (∀ᶠ x in atTop, ev K y q x ≠ 0) ∧
      ∀ᶠ x in atTop, HasDerivAt f (ev K y p x / ev K y q x) x := by
  obtain ⟨p, q, hq, hfpq⟩ := mem_adjoin.1 hf
  refine ⟨Dpoly hK a b p * q - p * Dpoly hK a b q, q ^ 2, ?_, ?_⟩
  · filter_upwards [hq] with x h; simp [h]
  · filter_upwards [hasDerivAt_ev hK hy p, hasDerivAt_ev hK hy q, hq,
      eventually_nhds_of_atTop hfpq] with x h1 h2 h3 h4
    refine ((h1.fun_div h2 h3).congr_of_eventuallyEq h4).congr_deriv ?_
    simp only [ev_sub, ev_mul, ev_pow]

include hw

theorem isHardy_adjoin : IsHardy (adjoin K y) where
  const_mem c := mem_adjoin.2 ⟨C ⟨fun _ => c, hK.const_mem c⟩, 1,
    Eventually.of_forall fun x => by simp, Eventually.of_forall fun x => by simp⟩
  inv_mem := by
    intro f hf
    obtain ⟨p, q, hq, hfpq⟩ := mem_adjoin.1 hf
    rcases trich_ev hK hy hw p with h0 | hpos | hneg
    · refine mem_adjoin.2 ⟨0, 1, Eventually.of_forall fun x => by simp, ?_⟩
      filter_upwards [hfpq, h0] with x h1 h2
      simp [h1, h2]
    · refine mem_adjoin.2 ⟨q, p, hpos.mono fun x h => h.ne', ?_⟩
      filter_upwards [hfpq] with x h1
      simp [h1]
    · refine mem_adjoin.2 ⟨q, p, hneg.mono fun x h => h.ne, ?_⟩
      filter_upwards [hfpq] with x h1
      simp [h1]
  congr := by
    intro f g hf hfg
    obtain ⟨p, q, hq, hfpq⟩ := mem_adjoin.1 hf
    exact mem_adjoin.2 ⟨p, q, hq, hfg.symm.trans hfpq⟩
  hasDeriv := by
    intro f hf
    obtain ⟨p, q, -, hd⟩ := hasDerivAt_of_mem_adjoin hK hy hf
    filter_upwards [hd] with x hx
    rw [hx.deriv]; exact hx
  deriv_mem := by
    intro f hf
    obtain ⟨p, q, hq, hd⟩ := hasDerivAt_of_mem_adjoin hK hy hf
    exact mem_adjoin.2 ⟨p, q, hq, by filter_upwards [hd] with x hx using hx.deriv⟩
  trich := by
    intro f hf
    obtain ⟨p, q, -, hfpq⟩ := mem_adjoin.1 hf
    exact ((trich_ev hK hy hw p).div (trich_ev hK hy hw q)).congr hfpq.symm

end adjoin

/-- **Extension theorem.** -/
theorem exists_adjoin {K : Subring (ℝ → ℝ)} (hK : IsHardy K) {y : ℝ → ℝ} (a b : ℝ → ℝ)
    (ha : a ∈ K) (hb : b ∈ K) (hy : ∀ᶠ x in atTop, HasDerivAt y (a x * y x + b x) x)
    (hw : ∀ n : ℕ, ∃ w : ℝ → ℝ, (∀ᶠ x in atTop, 0 < w x) ∧
      ∀ᶠ x in atTop, HasDerivAt w (-((n : ℝ) * a x * w x)) x) :
    ∃ L : Subring (ℝ → ℝ), IsHardy L ∧ K ≤ L ∧ y ∈ L :=
  ⟨adjoin K y, isHardy_adjoin (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) hK hy hw,
    le_adjoin (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) hK hy,
    self_mem_adjoin (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) hK hy⟩

/-- Adjoin y with y′ ∈ K (used for x and log u). -/
theorem exists_adjoin_deriv {K : Subring (ℝ → ℝ)} (hK : IsHardy K) {y b : ℝ → ℝ} (hb : b ∈ K)
    (hy : ∀ᶠ x in atTop, HasDerivAt y (b x) x) :
    ∃ L : Subring (ℝ → ℝ), IsHardy L ∧ K ≤ L ∧ y ∈ L := by
  refine exists_adjoin hK 0 b (zero_mem K) hb ?_ ?_
  · filter_upwards [hy] with x h; simpa using h
  · intro n
    exact ⟨fun _ => 1, Eventually.of_forall fun _ => one_pos,
      Eventually.of_forall fun x => by simpa using hasDerivAt_const x (1 : ℝ)⟩

/-- Adjoin a positive y with y′/y ∈ K (used for exp u and u^(1/m)). -/
theorem exists_adjoin_logDeriv {K : Subring (ℝ → ℝ)} (hK : IsHardy K) {y a : ℝ → ℝ} (ha : a ∈ K)
    (hpos : ∀ᶠ x in atTop, 0 < y x) (hy : ∀ᶠ x in atTop, HasDerivAt y (a x * y x) x) :
    ∃ L : Subring (ℝ → ℝ), IsHardy L ∧ K ≤ L ∧ y ∈ L := by
  refine exists_adjoin hK a 0 ha (zero_mem K) ?_ ?_
  · filter_upwards [hy] with x h; simpa using h
  · intro n
    refine ⟨fun x => (y x ^ n)⁻¹, ?_, ?_⟩
    · filter_upwards [hpos] with x h; exact inv_pos.2 (pow_pos h n)
    · filter_upwards [hy, hpos] with x h1 h2
      refine ((h1.fun_pow n).fun_inv (pow_ne_zero n h2.ne')).congr_deriv ?_
      have h2' : y x ≠ 0 := h2.ne'
      cases n with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        field_simp
        ring

/-- Real m-th roots of a positive element. -/
theorem exists_rpow {K : Subring (ℝ → ℝ)} (hK : IsHardy K) {u : ℝ → ℝ} (hu : u ∈ K)
    (hpos : ∀ᶠ x in atTop, 0 < u x) (m : ℕ) :
    ∃ L : Subring (ℝ → ℝ), IsHardy L ∧ K ≤ L ∧ (fun x => u x ^ ((m : ℝ)⁻¹)) ∈ L := by
  refine exists_adjoin_logDeriv hK (a := deriv u * u⁻¹ * fun _ => (m : ℝ)⁻¹)
    (mul_mem (mul_mem (hK.deriv_mem hu) (hK.inv_mem hu)) (hK.const_mem _)) ?_ ?_
  · filter_upwards [hpos] with x h; exact Real.rpow_pos_of_pos h _
  · filter_upwards [hK.hasDeriv hu, hpos] with x hx h
    refine (hx.rpow_const (p := (m : ℝ)⁻¹) (Or.inl h.ne')).congr_deriv ?_
    rw [Real.rpow_sub_one h.ne', div_eq_mul_inv]
    simp only [Pi.mul_apply, Pi.inv_apply]
    ring

/-! ### Formulas: definedness of subformulas -/

namespace Formula

lemma eval_mul_of {a b : Formula} {x u v : ℝ} (ha : a.eval x = some u) (hb : b.eval x = some v) :
    (mul a b).eval x = some (u * v) := by
  simp [eval, ha, hb]

lemma add_some {a b : Formula} {x : ℝ} (h : ((add a b).eval x).isSome) :
    (a.eval x).isSome ∧ (b.eval x).isSome ∧ (add a b).toFun x = a.toFun x + b.toFun x := by
  cases ha : a.eval x with
  | none => simp [eval, ha] at h
  | some u =>
    cases hb : b.eval x with
    | none => simp [eval, ha, hb] at h
    | some v =>
      refine ⟨rfl, rfl, ?_⟩
      rw [toFun_of_eval (eval_add_of ha hb), toFun_of_eval ha, toFun_of_eval hb]

lemma mul_some {a b : Formula} {x : ℝ} (h : ((mul a b).eval x).isSome) :
    (a.eval x).isSome ∧ (b.eval x).isSome ∧ (mul a b).toFun x = a.toFun x * b.toFun x := by
  cases ha : a.eval x with
  | none => simp [eval, ha] at h
  | some u =>
    cases hb : b.eval x with
    | none => simp [eval, ha, hb] at h
    | some v =>
      refine ⟨rfl, rfl, ?_⟩
      rw [toFun_of_eval (eval_mul_of ha hb), toFun_of_eval ha, toFun_of_eval hb]

lemma neg_some {a : Formula} {x : ℝ} (h : ((neg a).eval x).isSome) :
    (a.eval x).isSome ∧ (neg a).toFun x = -a.toFun x := by
  cases ha : a.eval x with
  | none => simp [eval, ha] at h
  | some u =>
    refine ⟨rfl, ?_⟩
    rw [toFun_of_eval (eval_neg_of ha), toFun_of_eval ha]

lemma inv_some {a : Formula} {x : ℝ} (h : ((inv a).eval x).isSome) :
    (a.eval x).isSome ∧ (inv a).toFun x = (a.toFun x)⁻¹ := by
  cases ha : a.eval x with
  | none => simp [eval, ha] at h
  | some u =>
    by_cases hu : u = 0
    · simp [eval, ha, hu] at h
    · refine ⟨rfl, ?_⟩
      rw [toFun_of_eval (eval_inv_of ha hu), toFun_of_eval ha]

lemma exp_some {a : Formula} {x : ℝ} (h : ((exp a).eval x).isSome) :
    (a.eval x).isSome ∧ (exp a).toFun x = Real.exp (a.toFun x) := by
  cases ha : a.eval x with
  | none => simp [eval, ha] at h
  | some u =>
    refine ⟨rfl, ?_⟩
    have he : (exp a).eval x = some (Real.exp u) := by simp [eval, ha]
    rw [toFun_of_eval he, toFun_of_eval ha]

lemma log_some {a : Formula} {x : ℝ} (h : ((log a).eval x).isSome) :
    (a.eval x).isSome ∧ 0 < a.toFun x ∧ (log a).toFun x = Real.log (a.toFun x) := by
  cases ha : a.eval x with
  | none => simp [eval, ha] at h
  | some u =>
    by_cases hu : 0 < u
    · refine ⟨rfl, by rw [toFun_of_eval ha]; exact hu, ?_⟩
      rw [toFun_of_eval (eval_log_of ha hu), toFun_of_eval ha]
    · simp [eval, ha, hu] at h

lemma root_some {m : ℕ} {a : Formula} {x : ℝ} (h : ((root m a).eval x).isSome) :
    (a.eval x).isSome ∧ realRoot m (a.toFun x) = some ((root m a).toFun x) := by
  cases ha : a.eval x with
  | none => simp [eval, ha] at h
  | some u =>
    refine ⟨rfl, ?_⟩
    have he : (root m a).eval x = realRoot m u := by simp [eval, ha]
    rw [toFun_of_eval ha, ← he]
    exact eval_of_isSome h

lemma realRoot_ne_zero {m : ℕ} {u v : ℝ} (h : realRoot m u = some v) : m ≠ 0 := by
  intro hm
  unfold realRoot at h
  rw [if_pos hm] at h
  simp at h

lemma realRoot_of_pos {m : ℕ} {u v : ℝ} (h : realRoot m u = some v) (hu : 0 < u) :
    v = u ^ ((m : ℝ)⁻¹) := by
  have hm := realRoot_ne_zero h
  unfold realRoot at h
  rw [if_neg hm, if_pos hu.le] at h
  exact (Option.some.inj h).symm

lemma realRoot_of_neg {m : ℕ} {u v : ℝ} (h : realRoot m u = some v) (hu : u < 0) :
    v = -((-u) ^ ((m : ℝ)⁻¹)) := by
  have hm := realRoot_ne_zero h
  unfold realRoot at h
  rw [if_neg hm, if_neg (not_le.2 hu)] at h
  split_ifs at h with hodd
  exact (Option.some.inj h).symm

lemma realRoot_of_zero {m : ℕ} {v : ℝ} (h : realRoot m 0 = some v) : v = 0 := by
  have hm := realRoot_ne_zero h
  unfold realRoot at h
  rw [if_neg hm, if_pos le_rfl] at h
  rw [← Option.some.inj h]
  exact Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.2 hm))

end Formula

open Formula

/-! ### Every LE formula lives in a Hardy field -/

theorem exists_hardy_of (e : Formula) : ∀ K : Subring (ℝ → ℝ), IsHardy K →
    (∀ᶠ x in atTop, (e.eval x).isSome) → ∃ L : Subring (ℝ → ℝ), IsHardy L ∧ K ≤ L ∧ e.toFun ∈ L := by
  induction e with
  | var =>
    intro K hK _
    obtain ⟨L, hL, hKL, hy⟩ := exists_adjoin_deriv hK (y := fun x => x) (b := fun _ => 1)
      (hK.const_mem 1) (Eventually.of_forall fun x => hasDerivAt_id' x)
    exact ⟨L, hL, hKL, hL.congr hy (Eventually.of_forall fun x => rfl)⟩
  | const c =>
    intro K hK _
    exact ⟨K, hK, le_rfl, hK.congr (hK.const_mem c) (Eventually.of_forall fun x => rfl)⟩
  | add a b iha ihb =>
    intro K hK hs
    have hv := hs.mono fun x hx => add_some hx
    obtain ⟨L₁, hL₁, hKL₁, ha⟩ := iha K hK (hv.mono fun x h => h.1)
    obtain ⟨L₂, hL₂, hL₁₂, hb⟩ := ihb L₁ hL₁ (hv.mono fun x h => h.2.1)
    refine ⟨L₂, hL₂, hKL₁.trans hL₁₂, hL₂.congr (add_mem (hL₁₂ ha) hb) ?_⟩
    filter_upwards [hv] with x h
    exact h.2.2.symm
  | mul a b iha ihb =>
    intro K hK hs
    have hv := hs.mono fun x hx => mul_some hx
    obtain ⟨L₁, hL₁, hKL₁, ha⟩ := iha K hK (hv.mono fun x h => h.1)
    obtain ⟨L₂, hL₂, hL₁₂, hb⟩ := ihb L₁ hL₁ (hv.mono fun x h => h.2.1)
    refine ⟨L₂, hL₂, hKL₁.trans hL₁₂, hL₂.congr (mul_mem (hL₁₂ ha) hb) ?_⟩
    filter_upwards [hv] with x h
    exact h.2.2.symm
  | neg a iha =>
    intro K hK hs
    have hv := hs.mono fun x hx => neg_some hx
    obtain ⟨L, hL, hKL, ha⟩ := iha K hK (hv.mono fun x h => h.1)
    refine ⟨L, hL, hKL, hL.congr (neg_mem ha) ?_⟩
    filter_upwards [hv] with x h
    exact h.2.symm
  | inv a iha =>
    intro K hK hs
    have hv := hs.mono fun x hx => inv_some hx
    obtain ⟨L, hL, hKL, ha⟩ := iha K hK (hv.mono fun x h => h.1)
    refine ⟨L, hL, hKL, hL.congr (hL.inv_mem ha) ?_⟩
    filter_upwards [hv] with x h
    exact h.2.symm
  | exp a iha =>
    intro K hK hs
    have hv := hs.mono fun x hx => exp_some hx
    obtain ⟨L₁, hL₁, hKL₁, ha⟩ := iha K hK (hv.mono fun x h => h.1)
    obtain ⟨L₂, hL₂, hL₁₂, hy⟩ := exists_adjoin_logDeriv hL₁ (y := fun x => Real.exp (a.toFun x))
      (hL₁.deriv_mem ha) (Eventually.of_forall fun x => Real.exp_pos _)
      (by
        filter_upwards [hL₁.hasDeriv ha] with x hx
        show HasDerivAt _ (deriv a.toFun x * Real.exp (a.toFun x)) x
        rw [mul_comm]
        exact hx.exp)
    refine ⟨L₂, hL₂, hKL₁.trans hL₁₂, hL₂.congr hy ?_⟩
    filter_upwards [hv] with x h
    exact h.2.symm
  | log a iha =>
    intro K hK hs
    have hv := hs.mono fun x hx => log_some hx
    obtain ⟨L₁, hL₁, hKL₁, ha⟩ := iha K hK (hv.mono fun x h => h.1)
    obtain ⟨L₂, hL₂, hL₁₂, hy⟩ := exists_adjoin_deriv hL₁ (y := fun x => Real.log (a.toFun x))
      (b := deriv a.toFun * a.toFun⁻¹) (mul_mem (hL₁.deriv_mem ha) (hL₁.inv_mem ha))
      (by
        filter_upwards [hL₁.hasDeriv ha, hv] with x hx h
        have h1 := hx.log h.2.1.ne'
        rw [div_eq_mul_inv] at h1
        exact h1)
    refine ⟨L₂, hL₂, hKL₁.trans hL₁₂, hL₂.congr hy ?_⟩
    filter_upwards [hv] with x h
    exact h.2.2.symm
  | root m a iha =>
    intro K hK hs
    have hv := hs.mono fun x hx => root_some hx
    obtain ⟨L₁, hL₁, hKL₁, ha⟩ := iha K hK (hv.mono fun x h => h.1)
    rcases hL₁.trich ha with h0 | hpos | hneg
    · refine ⟨L₁, hL₁, hKL₁, hL₁.congr (zero_mem L₁) ?_⟩
      filter_upwards [hv, h0] with x h1 h2
      have h3 := h1.2
      rw [h2] at h3
      exact (realRoot_of_zero h3).symm
    · obtain ⟨L₂, hL₂, hL₁₂, hy⟩ := exists_rpow hL₁ ha hpos m
      refine ⟨L₂, hL₂, hKL₁.trans hL₁₂, hL₂.congr hy ?_⟩
      filter_upwards [hv, hpos] with x h1 h2
      exact (realRoot_of_pos h1.2 h2).symm
    · obtain ⟨L₂, hL₂, hL₁₂, hy⟩ := exists_rpow hL₁ (neg_mem ha)
        (hneg.mono fun x h => by simp only [Pi.neg_apply]; linarith) m
      refine ⟨L₂, hL₂, hKL₁.trans hL₁₂, hL₂.congr (neg_mem hy) ?_⟩
      filter_upwards [hv, hneg] with x h1 h2
      exact (realRoot_of_neg h1.2 h2).symm

/-- **F1 holds.** -/
theorem F1_holds : F1 := by
  intro e he
  obtain ⟨c, hc⟩ := he
  obtain ⟨L, hL, -, hmem⟩ := exists_hardy_of e constField isHardy_constField
    (by filter_upwards [eventually_ge_atTop c] with x hx using hc x hx)
  exact hL.trich hmem

end HarmonicLE

#print axioms HarmonicLE.F1_holds
