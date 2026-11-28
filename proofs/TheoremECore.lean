import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Int.GCD
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Ring.Int.Parity

/-!
# Theorem E, combinatorial core (Steps 1 to 4 of `nested_logs.md`)

Abstract setting. Points `X` (one real base point `x_j` in each interval `C_j`). For each level `k`
(the `k`-th log, in an order where each log's argument only uses earlier logs) a relation
`R k a b z`: "there is a path from `a` to `b` along which logs `0, …, k-1` return to their real
germs, and log `k` ends shifted by `2πi·z`". The analytic facts used by the paper are exactly:

* constant paths (`refl`), concatenation adds shifts (`trans`), reversal negates them (`symm`);
* **mirror paths negate shifts** (`mirror`): the complex conjugate path has the same real endpoints
  and the opposite shift;
* a path is good up to level `k+1` iff it is good up to level `k` with level-`k` shift `0` (`succ`);
* any two points are joined by some path (`conn`, this uses Step 0: `U \ A` is path-connected).

`PathSystem` states these facts for an explicit type of paths with shift functions, as in the paper,
and `PathSystem.toShiftSystem` turns it into a `ShiftSystem`.

Main results.
* `TheoremE.ShiftSystem.colouring`: a colouring of `X` by `2 ^ k` colours such that equal colours are
  joined by a path good up to level `k` (the 2-torsion count of Step 3).
* `TheoremE.ShiftSystem.theoremE`: if a function `E` (the analytic piece) is constant along paths
  that are good at all `r` levels (Step 4), then among any `2 ^ r + 1` points two have the same `E`.
-/

namespace TheoremE

/-! ## The 2-torsion of `ℤ / Λ` has at most two elements -/

/-- If `2x, 2y ∈ Λ` and `x, y ∉ Λ`, then `x - y ∈ Λ`. (`ℤ / Λ` is cyclic, so its 2-torsion has at
most two elements.) Elementary proof via Bézout: `2·gcd(x, y) ∈ Λ`. -/
lemma two_torsion (Λ : AddSubgroup ℤ) {x y : ℤ} (hx : 2 * x ∈ Λ) (hy : 2 * y ∈ Λ)
    (hx' : x ∉ Λ) (hy' : y ∉ Λ) : x - y ∈ Λ := by
  set g : ℤ := (Int.gcd x y : ℤ)
  have hg : 2 * g ∈ Λ := by
    have h := Int.gcd_eq_gcd_ab x y
    have e : 2 * g = (Int.gcdA x y) • (2 * x) + (Int.gcdB x y) • (2 * y) := by
      simp only [g, smul_eq_mul]; rw [h]; ring
    rw [e]
    exact Λ.add_mem (Λ.zsmul_mem hx _) (Λ.zsmul_mem hy _)
  obtain ⟨u, hu⟩ : g ∣ x := Int.gcd_dvd_left x y
  obtain ⟨v, hv⟩ : g ∣ y := Int.gcd_dvd_right x y
  have mul_mem : ∀ t : ℤ, 2 * g * t ∈ Λ := fun t => by
    have := Λ.zsmul_mem hg t
    rwa [smul_eq_mul, mul_comm] at this
  rcases Int.even_or_odd u with ⟨s, hs⟩ | ⟨s, hs⟩
  · exact absurd (by rw [hu, hs, show g * (s + s) = 2 * g * s by ring]; exact mul_mem s) hx'
  rcases Int.even_or_odd v with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact absurd (by rw [hv, ht, show g * (t + t) = 2 * g * t by ring]; exact mul_mem t) hy'
  rw [hu, hv, hs, ht, show g * (2 * s + 1) - g * (2 * t + 1) = 2 * g * (s - t) by ring]
  exact mul_mem _

/-! ## Abstract shift systems -/

/-- The relational form of the path data. `R k a b z`: a path from `a` to `b`, good below level `k`,
with level-`k` shift `z`. -/
structure ShiftSystem (X : Type*) where
  R : ℕ → X → X → ℤ → Prop
  refl : ∀ k a, R k a a 0
  trans : ∀ {k a b c z w}, R k a b z → R k b c w → R k a c (z + w)
  symm : ∀ {k a b z}, R k a b z → R k b a (-z)
  mirror : ∀ {k a b z}, R k a b z → R k a b (-z)
  succ : ∀ {k a b}, (∃ z, R (k + 1) a b z) ↔ R k a b 0
  conn : ∀ a b, ∃ z, R 0 a b z

namespace ShiftSystem
variable {X : Type*} (S : ShiftSystem X)

/-- The loop shifts at `a` on level `k`: the subgroup `Λ` of Step 3. -/
def loops (k : ℕ) (a : X) : AddSubgroup ℤ where
  carrier := {z | S.R k a a z}
  zero_mem' := S.refl k a
  add_mem' := fun h1 h2 => S.trans h1 h2
  neg_mem' := fun h => S.symm h

/-- Step 3. A colouring by `2 ^ k` colours such that equal colours are joined by a path that is good
below level `k`. -/
theorem colouring : ∀ k : ℕ, ∃ f : X → Fin (2 ^ k), ∀ a b, f a = f b → ∃ z, S.R k a b z
  | 0 => ⟨fun _ => 0, fun a b _ => S.conn a b⟩
  | k + 1 => by
    classical
    obtain ⟨f, hf⟩ := colouring k
    -- a base point in each colour class
    have hex : ∀ b : X, ∃ a, f a = f b := fun b => ⟨b, rfl⟩
    let base : X → X := fun b => Classical.choose (hex b)
    have hbase : ∀ b, f (base b) = f b := fun b => Classical.choose_spec (hex b)
    have hbase' : ∀ b b', f b = f b' → base b = base b' := by
      intro b b' h
      simp only [base]
      congr 1
      rw [h]
    -- a path from the base point to `b`, and its level-`k` shift
    have hz : ∀ b, ∃ z, S.R k (base b) b z := fun b => hf _ _ (hbase b)
    let z : X → ℤ := fun b => Classical.choose (hz b)
    have hzR : ∀ b, S.R k (base b) b (z b) := fun b => Classical.choose_spec (hz b)
    -- the bit: is the shift in `Λ`?
    let bit : X → ℕ := fun b => if z b ∈ S.loops k (base b) then 0 else 1
    have hbit : ∀ b, bit b < 2 := fun b => by simp only [bit]; split_ifs <;> omega
    refine ⟨fun b => ⟨2 * (f b).val + bit b, by
      have := (f b).isLt; have := hbit b; rw [pow_succ]; omega⟩, ?_⟩
    intro b b' hbb'
    simp only [Fin.mk.injEq] at hbb'
    have hb1 := hbit b
    have hb2 := hbit b'
    have hfeq : f b = f b' := Fin.ext (by omega)
    have hbiteq : bit b = bit b' := by omega
    have hab : base b = base b' := hbase' b b' hfeq
    -- twice every shift is a loop shift: go out along γ and back along the mirror of γ
    have two : ∀ c, 2 * z c ∈ S.loops k (base c) := fun c => by
      have h := S.trans (hzR c) (S.symm (S.mirror (hzR c)))
      change S.R k (base c) (base c) (2 * z c)
      rwa [neg_neg, ← two_mul] at h
    have hdiff : z b - z b' ∈ S.loops k (base b) := by
      have two' := two b'
      rw [← hab] at two'
      by_cases h1 : z b ∈ S.loops k (base b)
      · have h2 : z b' ∈ S.loops k (base b) := by
          by_contra h2
          have : bit b' = 1 := by simp only [bit]; rw [← hab]; simp [h2]
          have : bit b = 0 := by simp [bit, h1]
          omega
        exact (S.loops k (base b)).sub_mem h1 h2
      · have h2 : z b' ∉ S.loops k (base b) := by
          intro h2
          have : bit b' = 0 := by simp only [bit]; rw [← hab]; simp [h2]
          have : bit b = 1 := by simp [bit, h1]
          omega
        exact two_torsion _ (two b) two' h1 h2
    -- the path `γ_b⁻¹ · η · γ_b'` has level-`k` shift `0`
    have h3 := S.trans (S.trans (S.symm (hzR b)) hdiff) (hab ▸ hzR b')
    have e : -z b + (z b - z b') + z b' = 0 := by ring
    rw [e] at h3
    exact S.succ.2 h3

/-- **Theorem E (abstract form).** If `E` is constant along paths that are good at all `r` levels,
then among any `2 ^ r + 1` points two have the same value of `E`. -/
theorem theoremE {Y : Type*} (r : ℕ) (E : X → Y) (hE : ∀ a b z, S.R r a b z → E a = E b)
    (x : Fin (2 ^ r + 1) → X) : ∃ i j, i ≠ j ∧ E (x i) = E (x j) := by
  obtain ⟨f, hf⟩ := S.colouring r
  obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt (f ∘ x) (by simp)
  obtain ⟨z, hz⟩ := hf _ _ h
  exact ⟨i, j, hij, hE _ _ _ hz⟩

/-- Pieces version: if the pieces `E (x j)` are pairwise different, there are at most `2 ^ r`
points. -/
theorem card_le {Y : Type*} (r : ℕ) (E : X → Y) (hE : ∀ a b z, S.R r a b z → E a = E b)
    (m : ℕ) (x : Fin m → X) (hx : Function.Injective (E ∘ x)) : m ≤ 2 ^ r := by
  by_contra h
  push Not at h
  obtain ⟨i, j, hij, hE'⟩ :=
    S.theoremE r E hE (fun i => x (Fin.castLE (by omega) i))
  exact hij (Fin.castLE_injective _ (hx hE'))

end ShiftSystem

/-! ## Explicit paths, as in the paper -/

/-- Paths with endpoints, constant paths, concatenation, reversal, the mirror image, and the shift
`n k p` of the `k`-th log (meaningful when `p` is good below level `k`). The fields are the
analytic facts of Steps 0 and 2 of `nested_logs.md`. -/
structure PathSystem (X : Type*) where
  P : Type*
  src : P → X
  tgt : P → X
  n : ℕ → P → ℤ
  refl : X → P
  comp : P → P → P
  inv : P → P
  bar : P → P
  src_refl : ∀ a, src (refl a) = a
  tgt_refl : ∀ a, tgt (refl a) = a
  n_refl : ∀ k a, n k (refl a) = 0
  src_comp : ∀ p q, tgt p = src q → src (comp p q) = src p
  tgt_comp : ∀ p q, tgt p = src q → tgt (comp p q) = tgt q
  /-- Step 2: shifts add, for paths along which the earlier logs return. -/
  n_comp : ∀ k p q, tgt p = src q → (∀ j < k, n j p = 0) → (∀ j < k, n j q = 0) →
    n k (comp p q) = n k p + n k q
  src_inv : ∀ p, src (inv p) = tgt p
  tgt_inv : ∀ p, tgt (inv p) = src p
  n_inv : ∀ k p, (∀ j < k, n j p = 0) → n k (inv p) = -n k p
  src_bar : ∀ p, src (bar p) = src p
  tgt_bar : ∀ p, tgt (bar p) = tgt p
  /-- Step 2, mirror paths: complex conjugation flips the shift. -/
  n_bar : ∀ k p, (∀ j < k, n j p = 0) → n k (bar p) = -n k p
  /-- Step 0: `U \ A` is path-connected. -/
  conn : ∀ a b, ∃ p, src p = a ∧ tgt p = b

namespace PathSystem
variable {X : Type*} (S : PathSystem X)

/-- Good below level `k`: logs `0, …, k-1` return to their real germs. -/
def Good (k : ℕ) (p : S.P) : Prop := ∀ j < k, S.n j p = 0

lemma good_mono {k l : ℕ} (h : l ≤ k) {p : S.P} (hp : S.Good k p) : S.Good l p :=
  fun j hj => hp j (by omega)

lemma good_comp {k : ℕ} {p q : S.P} (hpq : S.tgt p = S.src q) (hp : S.Good k p)
    (hq : S.Good k q) : S.Good k (S.comp p q) := fun j hj => by
  rw [S.n_comp j p q hpq (S.good_mono hj.le hp) (S.good_mono hj.le hq), hp j hj, hq j hj, add_zero]

lemma good_inv {k : ℕ} {p : S.P} (hp : S.Good k p) : S.Good k (S.inv p) := fun j hj => by
  rw [S.n_inv j p (S.good_mono hj.le hp), hp j hj, neg_zero]

lemma good_bar {k : ℕ} {p : S.P} (hp : S.Good k p) : S.Good k (S.bar p) := fun j hj => by
  rw [S.n_bar j p (S.good_mono hj.le hp), hp j hj, neg_zero]

/-- The relational form: a path from `a` to `b`, good below level `k`, with level-`k` shift `z`. -/
def Rel (k : ℕ) (a b : X) (z : ℤ) : Prop :=
  ∃ p, S.src p = a ∧ S.tgt p = b ∧ S.Good k p ∧ S.n k p = z

/-- Every path system gives a shift system. -/
def toShiftSystem : ShiftSystem X where
  R := S.Rel
  refl k a := ⟨S.refl a, S.src_refl a, S.tgt_refl a, fun j _ => S.n_refl j a, S.n_refl k a⟩
  trans := by
    rintro k a b c z w ⟨p, hp1, hp2, hp3, rfl⟩ ⟨q, hq1, hq2, hq3, rfl⟩
    have hpq : S.tgt p = S.src q := hp2.trans hq1.symm
    exact ⟨S.comp p q, (S.src_comp p q hpq).trans hp1, (S.tgt_comp p q hpq).trans hq2,
      S.good_comp hpq hp3 hq3, S.n_comp k p q hpq hp3 hq3⟩
  symm := by
    rintro k a b z ⟨p, hp1, hp2, hp3, rfl⟩
    exact ⟨S.inv p, (S.src_inv p).trans hp2, (S.tgt_inv p).trans hp1, S.good_inv hp3,
      S.n_inv k p hp3⟩
  mirror := by
    rintro k a b z ⟨p, hp1, hp2, hp3, rfl⟩
    exact ⟨S.bar p, (S.src_bar p).trans hp1, (S.tgt_bar p).trans hp2, S.good_bar hp3,
      S.n_bar k p hp3⟩
  succ := by
    intro k a b
    constructor
    · rintro ⟨z, p, hp1, hp2, hp3, -⟩
      exact ⟨p, hp1, hp2, S.good_mono (Nat.le_succ k) hp3, hp3 k (Nat.lt_succ_self k)⟩
    · rintro ⟨p, hp1, hp2, hp3, hp4⟩
      refine ⟨S.n (k + 1) p, p, hp1, hp2, fun j hj => ?_, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      · exact hp3 j h
      · exact hp4
  conn a b := by
    obtain ⟨p, hp1, hp2⟩ := S.conn a b
    exact ⟨S.n 0 p, p, hp1, hp2, fun j hj => absurd hj (Nat.not_lt_zero j), rfl⟩

/-- **Theorem E, path form.** Suppose (Step 4) `E` takes the same value at the two ends of every path
along which all `r` logs return to their real germs. Then any family of points with pairwise
different values of `E` has at most `2 ^ r` members. -/
theorem theoremE {Y : Type*} (r : ℕ) (E : X → Y)
    (hE : ∀ p, S.Good r p → E (S.src p) = E (S.tgt p))
    (m : ℕ) (x : Fin m → X) (hx : Function.Injective (E ∘ x)) : m ≤ 2 ^ r :=
  S.toShiftSystem.card_le r E (by
    rintro a b z ⟨p, rfl, rfl, hp, -⟩
    exact hE p hp) m x hx

end PathSystem

end TheoremE
