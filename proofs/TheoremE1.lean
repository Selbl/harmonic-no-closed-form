import TheoremC
import TheoremECore

/-!
# Theorem E at log depth 1: at most `2 ^ r` pieces

Same setting as `TheoremC.theoremC` (`T = A/B` with the real logs of `g_1, …, g_r` plugged in, `g_i`
factored on the window with zeros at `q 1 < … < q m`), but the bound is `2 ^ r` (number of logs)
instead of `2 ^ s` (number of zero types), as Theorem E of `nested_logs.md` predicts.

New ingredients over Theorem C: crossings to the left (`step_left`, by reflecting the window),
loops around each zero (`loop`), and the 2-torsion count of `TheoremECore` applied to the lattice
of order vectors.
-/

open Complex Set Filter Topology
open scoped Real

namespace TheoremE1
open TheoremC

variable {r : ℕ}

/-! ## Crossing one zero to the right or to the left -/

section Steps
variable (Ψ : ℂ × (Fin r → ℂ) → ℂ) (hΨ : AnalyticOnNhd ℂ Ψ univ)
    (q : ℕ → ℝ) (hq : StrictMono q) (m : ℕ) (o : ℕ → Fin r → ℕ)
    (H : Fin r → ℂ → ℂ) (hH : ∀ i, AnalyticOnNhd ℂ (H i) univ) (h : Fin r → ℝ → ℝ)
    (hHh : ∀ i, ∀ x ∈ Ioo (q 0) (q (m + 1)), H i x = h i x)
    (hpos : ∀ i, ∀ x ∈ Ioo (q 0) (q (m + 1)), 0 < h i x)
    (g : Fin r → ℝ → ℝ)
    (hg : ∀ i, ∀ x ∈ Ioo (q 0) (q (m + 1)), (∀ k ∈ Finset.Icc 1 m, x ≠ q k) →
      g i x = (∏ k ∈ Finset.Icc 1 m, (x - q k) ^ o k i) * h i x)
include hΨ hq hH hHh hpos hg

lemma step_right (j : ℕ) (hj : j < m) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (σ : Fin r → ℤ)
    (h0 : Good Ψ g (Ioo (q j) (q (j + 1))) σ) :
    Good Ψ g (Ioo (q (j + 1)) (q (j + 1 + 1))) (fun i => σ i - (o (j + 1) i : ℤ) * ε) := by
  have := walk Ψ hΨ q hq m o H hH h hHh hpos g hg (fun _ => ε) (fun _ => hε) j σ h0 (j + 1)
    (by omega) (by omega)
  simpa [Nat.Ico_succ_singleton] using this

lemma step_left (j : ℕ) (hj : j < m) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (τ : Fin r → ℤ)
    (h1 : Good Ψ g (Ioo (q (j + 1)) (q (j + 1 + 1))) τ) :
    Good Ψ g (Ioo (q j) (q (j + 1))) (fun i => τ i - (o (j + 1) i : ℤ) * ε) := by
  -- the reflected window
  let q' : ℕ → ℝ := fun k => if k ≤ m + 1 then -q (m + 1 - k) else -q 0 + ((k : ℝ) - (m + 1))
  have hq'v : ∀ k, k ≤ m + 1 → q' k = -q (m + 1 - k) := fun k hk => ite_eq_left_iff.mpr (fun h => absurd hk h)
  have hq' : StrictMono q' := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    rcases Nat.lt_or_ge k (m + 1) with hk | hk
    · rw [hq'v k hk.le, hq'v (k + 1) hk]
      exact neg_lt_neg (hq (by omega))
    · rcases Nat.eq_or_lt_of_le hk with hk | hk
      · subst hk
        simp only [q', le_refl, if_true, Nat.sub_self,
          show ¬ (m + 1 + 1 ≤ m + 1) by omega, if_false]
        push_cast; linarith
      · simp only [q', show ¬ (k ≤ m + 1) by omega, show ¬ (k + 1 ≤ m + 1) by omega, if_false]
        push_cast; linarith
  let o' : ℕ → Fin r → ℕ := fun k => o (m + 1 - k)
  let H' : Fin r → ℂ → ℂ := fun i z => H i (-z)
  let h' : Fin r → ℝ → ℝ := fun i x => h i (-x)
  let g' : Fin r → ℝ → ℝ := fun i x => (∏ k ∈ Finset.Icc 1 m, (x - q' k) ^ o' k i) * h' i x
  let Ψ' : ℂ × (Fin r → ℂ) → ℂ := fun w => Ψ (-w.1, w.2)
  have hΨ' : AnalyticOnNhd ℂ Ψ' univ := by
    intro w _
    exact (hΨ _ trivial).comp (analyticAt_fst.neg.prod analyticAt_snd)
  have hH' : ∀ i, AnalyticOnNhd ℂ (H' i) univ := fun i z _ =>
    (hH i (-z) trivial).comp analyticAt_id.neg
  have hq'0 : q' 0 = -q (m + 1) := by rw [hq'v 0 (by omega), Nat.sub_zero]
  have hq'm : q' (m + 1) = -q 0 := by rw [hq'v (m + 1) le_rfl, Nat.sub_self]
  have hneg_win : ∀ x ∈ Ioo (q' 0) (q' (m + 1)), -x ∈ Ioo (q 0) (q (m + 1)) := by
    intro x hx
    rw [hq'0, hq'm] at hx
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hHh' : ∀ i, ∀ x ∈ Ioo (q' 0) (q' (m + 1)), H' i x = h' i x := by
    intro i x hx
    have := hHh i (-x) (hneg_win x hx)
    simp only [H', h']
    push_cast at this ⊢
    exact this
  have hpos' : ∀ i, ∀ x ∈ Ioo (q' 0) (q' (m + 1)), 0 < h' i x := fun i x hx =>
    hpos i (-x) (hneg_win x hx)
  have hg' : ∀ i, ∀ x ∈ Ioo (q' 0) (q' (m + 1)), (∀ k ∈ Finset.Icc 1 m, x ≠ q' k) →
      g' i x = (∏ k ∈ Finset.Icc 1 m, (x - q' k) ^ o' k i) * h' i x := fun _ _ _ _ => rfl
  -- the reflected `g'` has the same real log as `g` at the mirror point
  have hlog : ∀ i, ∀ y ∈ Ioo (q 0) (q (m + 1)), (∀ k ∈ Finset.Icc 1 m, y ≠ q k) →
      Real.log (g' i (-y)) = Real.log (g i y) := by
    intro i y hy hyq
    have hprod : ∏ k ∈ Finset.Icc 1 m, (-y - q' k) ^ o' k i =
        ∏ k ∈ Finset.Icc 1 m, (-(y - q k)) ^ o k i := by
      refine Finset.prod_nbij' (fun k => m + 1 - k) (fun k => m + 1 - k) ?_ ?_ ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_Icc] at ha ⊢; omega
      · intro a ha; rw [Finset.mem_Icc] at ha ⊢; omega
      · intro a ha; rw [Finset.mem_Icc] at ha; omega
      · intro a ha; rw [Finset.mem_Icc] at ha; omega
      · intro a ha
        rw [Finset.mem_Icc] at ha
        simp only [o']
        rw [hq'v a (by omega)]
        congr 1; ring
    rw [← Real.log_abs, ← Real.log_abs (g i y), hg i y hy hyq]
    simp only [g', h', neg_neg]
    rw [hprod, abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
    congr 2
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [abs_pow, abs_pow, abs_neg]
  -- transfer `Good` across the reflection
  have hm1 : m + 1 - (m - 1 - j) = j + 1 + 1 := by omega
  have hm2 : m + 1 - (m - 1 - j + 1) = j + 1 := by omega
  have hm3 : m + 1 - (m - 1 - j + 1 + 1) = j := by omega
  have hwin : ∀ y, ∀ k, k ≤ m → y ∈ Ioo (q k) (q (k + 1)) → y ∈ Ioo (q 0) (q (m + 1)) :=
    fun y k hk hy => ⟨lt_of_le_of_lt (hq.monotone (Nat.zero_le _)) hy.1,
      lt_of_lt_of_le hy.2 (hq.monotone (by omega))⟩
  have hstart : Good Ψ' g' (Ioo (q' (m - 1 - j)) (q' (m - 1 - j + 1))) τ := by
    intro x hx
    obtain ⟨y, rfl⟩ : ∃ y, x = -y := ⟨-x, by ring⟩
    rw [hq'v _ (by omega), hq'v _ (by omega), hm1, hm2] at hx
    have hy : y ∈ Ioo (q (j + 1)) (q (j + 1 + 1)) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hyq : ∀ k ∈ Finset.Icc 1 m, y ≠ q k := fun k _ => ne_of_piece hq hy k
    have := h1 y hy
    simp only [Ψ', hlog _ y (hwin _ _ (by omega) hy) hyq]
    push_cast
    simpa using this
  have hw := walk Ψ' hΨ' q' hq' m o' H' hH' h' hHh' hpos' g' hg' (fun _ => ε) (fun _ => hε)
    (m - 1 - j) τ hstart (m - 1 - j + 1) (by omega) (by omega)
  simp only [Nat.Ico_succ_singleton, Finset.sum_singleton, o', hm2] at hw
  intro y hy
  have hyq : ∀ k ∈ Finset.Icc 1 m, y ≠ q k := fun k _ => ne_of_piece hq hy k
  have hx : -y ∈ Ioo (q' (m - 1 - j + 1)) (q' (m - 1 - j + 1 + 1)) := by
    rw [hq'v _ (by omega), hq'v _ (by omega), hm2, hm3]
    exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have := hw (-y) hx
  simp only [Ψ', hlog _ y (hwin _ _ (by omega) hy) hyq] at this
  push_cast at this ⊢
  simpa using this

/-- One crossing to the right with sign `+1`, reversed by a crossing to the left with sign `-1`. -/
lemma step_iff (j : ℕ) (hj : j < m) (σ : Fin r → ℤ) :
    Good Ψ g (Ioo (q j) (q (j + 1))) σ ↔
      Good Ψ g (Ioo (q (j + 1)) (q (j + 1 + 1))) (fun i => σ i - (o (j + 1) i : ℤ)) := by
  constructor
  · intro h0
    simpa using step_right Ψ hΨ q hq m o H hH h hHh hpos g hg j hj 1 (Or.inl rfl) σ h0
  · intro h1
    have := step_left Ψ hΨ q hq m o H hH h hHh hpos g hg j hj (-1) (Or.inr rfl) _ h1
    simpa using this

/-- A loop around the zero `q (j+1)`: over it to the right and back under it adds twice its order. -/
lemma loop_iff (j : ℕ) (hj : j < m) (σ : Fin r → ℤ) :
    Good Ψ g (Ioo (q j) (q (j + 1))) σ ↔
      Good Ψ g (Ioo (q j) (q (j + 1))) (fun i => σ i + (o (j + 1) i : ℤ) + o (j + 1) i) := by
  constructor
  · intro h0
    have h1 := step_right Ψ hΨ q hq m o H hH h hHh hpos g hg j hj (-1) (Or.inr rfl) σ h0
    have h2 := step_left Ψ hΨ q hq m o H hH h hHh hpos g hg j hj (-1) (Or.inr rfl) _ h1
    convert h2 using 2 with i; ring
  · intro h0
    have h1 := step_right Ψ hΨ q hq m o H hH h hHh hpos g hg j hj 1 (Or.inl rfl) _ h0
    have h2 := step_left Ψ hΨ q hq m o H hH h hHh hpos g hg j hj 1 (Or.inl rfl) _ h1
    convert h2 using 2 with i; ring

end Steps

/-! ## The lattice of order vectors and the 2-torsion count -/

section Lattice
variable (o : ℕ → Fin r → ℕ) (m : ℕ)

/-- The order vector of the zero `q p`, as an integer vector. -/
def ov (p : ℕ) : Fin r → ℤ := fun i => (o p i : ℤ)

/-- Prefix sums: the shift picked up crossing `q 1, …, q j` above. -/
def P (j : ℕ) : Fin r → ℤ := ∑ n ∈ Finset.range j, ov o (n + 1)

/-- The lattice spanned by the order vectors of `q 1, …, q m`. -/
def L : AddSubgroup (Fin r → ℤ) :=
  AddSubgroup.closure {v | ∃ p ∈ Finset.Icc 1 m, v = ov o p}

/-- The doubled lattice `2L`. -/
def L2 : AddSubgroup (Fin r → ℤ) where
  carrier := {w | ∃ l ∈ L o m, w = l + l}
  zero_mem' := ⟨0, (L o m).zero_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, (L o m).add_mem ha hb, by abel⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨-a, (L o m).neg_mem ha, by abel⟩

lemma P_mem {j : ℕ} (hj : j ≤ m) : P o j ∈ L o m :=
  AddSubgroup.sum_mem _ fun n hn => AddSubgroup.subset_closure
    ⟨n + 1, Finset.mem_Icc.2 ⟨by omega, by rw [Finset.mem_range] at hn; omega⟩, rfl⟩

/-- Coordinate `k` of a vector, `0` past the last coordinate. -/
def crd (k : ℕ) (v : Fin r → ℤ) : ℤ := if hk : k < r then v ⟨k, hk⟩ else 0

/-- The depth-1 shift system: level `k` is the `k`-th log; a "path" from `a` to `b` is any shift
vector congruent to `P a - P b` modulo `2L`. -/
def sys : TheoremE.ShiftSystem (Fin (m + 1)) where
  R k a b z := ∃ v : Fin r → ℤ, v + P o b - P o a ∈ L2 o m ∧ (∀ i : Fin r, i.val < k → v i = 0) ∧
    crd k v = z
  refl k a := ⟨0, by simpa using (L2 o m).zero_mem, fun _ _ => rfl, by simp [crd]⟩
  trans := by
    rintro k a b c z w ⟨v, hv1, hv2, rfl⟩ ⟨u, hu1, hu2, rfl⟩
    refine ⟨v + u, ?_, fun i hi => by simp [hv2 i hi, hu2 i hi], ?_⟩
    · have := (L2 o m).add_mem hv1 hu1
      convert this using 1; abel
    · simp only [crd]; split_ifs <;> simp
  symm := by
    rintro k a b z ⟨v, hv1, hv2, rfl⟩
    refine ⟨-v, ?_, fun i hi => by simp [hv2 i hi], ?_⟩
    · have := (L2 o m).neg_mem hv1
      convert this using 1; abel
    · simp only [crd]; split_ifs <;> simp
  mirror := by
    rintro k a b z ⟨v, hv1, hv2, rfl⟩
    refine ⟨-v, ?_, fun i hi => by simp [hv2 i hi], ?_⟩
    · have hd : P o b - P o a ∈ L o m :=
        (L o m).sub_mem (P_mem o m (by omega)) (P_mem o m (by omega))
      have h2 : (P o b - P o a) + (P o b - P o a) ∈ L2 o m := ⟨_, hd, rfl⟩
      have := (L2 o m).add_mem ((L2 o m).neg_mem hv1) h2
      convert this using 1; abel
    · simp only [crd]; split_ifs <;> simp
  succ := by
    intro k a b
    constructor
    · rintro ⟨z, v, hv1, hv2, -⟩
      refine ⟨v, hv1, fun i hi => hv2 i (by omega), ?_⟩
      simp only [crd]
      split_ifs with hk
      · exact hv2 _ (by simp)
      · rfl
    · rintro ⟨v, hv1, hv2, hv3⟩
      refine ⟨crd (k + 1) v, v, hv1, fun i hi => ?_, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · exact hv2 i h
      · simp only [crd, show k < r by omega, dite_true] at hv3
        rw [← hv3]; congr 1; ext; simp [h]
  conn a b := ⟨_, P o a - P o b, by simpa using (L2 o m).zero_mem, fun i hi => absurd hi (by omega),
    rfl⟩

/-- **The 2-torsion count at depth 1.** Among `m + 1 > 2 ^ r` prefix sums two are congruent
modulo `2L`. -/
lemma pigeon (hm : 2 ^ r ≤ m) :
    ∃ a b, a < b ∧ b ≤ m ∧ ∃ l ∈ L o m, P o b - P o a = l + l := by
  obtain ⟨f, hf⟩ := (sys o m).colouring r
  obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp; omega)
  obtain ⟨z, v, hv1, hv2, -⟩ := hf i j hfij
  have hv : v = 0 := funext fun i' => hv2 i' i'.isLt
  rw [hv, zero_add] at hv1
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · obtain ⟨l, hl, hl'⟩ := hv1
    exact ⟨i, j, h, by omega, l, hl, hl'⟩
  · obtain ⟨l, hl, hl'⟩ := (L2 o m).neg_mem hv1
    exact ⟨j, i, h, by omega, l, hl, by rw [← hl']; abel⟩

end Lattice

/-! ## Theorem E at depth 1 -/

/-- **Theorem E, depth 1.** If `T = A/B` (real logs of `g_1, …, g_r` plugged in) agrees with an
entire `E j` on each of the `m + 1` pieces and `2 ^ r ≤ m`, two different pieces carry the same
function. No assumption on the orders of the zeros. -/
theorem theoremE1 (A B : ℂ × (Fin r → ℂ) → ℂ)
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
    (hm : 2 ^ r ≤ m) :
    ∃ a b, a < b ∧ b ≤ m ∧ ∀ x ∈ Ioo (q b) (q (b + 1)), E a x = E b x := by
  obtain ⟨a, b, hab, hbm, l, hl, hPl⟩ := pigeon o m hm
  let Ψ : ℂ × (Fin r → ℂ) → ℂ := fun w => A w - E a w.1 * B w
  have hΨ : AnalyticOnNhd ℂ Ψ univ := by
    intro w _
    exact (hA w trivial).sub (((hE a w.1 trivial).comp analyticAt_fst).mul (hB w trivial))
  let G : ℕ → (Fin r → ℤ) → Prop := fun j σ => Good Ψ g (Ioo (q j) (q (j + 1))) σ
  -- transport to the first piece
  have transport : ∀ j ≤ m, ∀ σ, G 0 σ ↔ G j (σ - P o j) := by
    intro j hj
    induction j with
    | zero => intro σ; simp [P]
    | succ j ih =>
      intro σ
      have hG : G = fun j σ => Good Ψ g (Ioo (q j) (q (j + 1))) σ := rfl
      rw [hG] at ih ⊢; beta_reduce at ih ⊢
      rw [ih (by omega) σ, step_iff Ψ hΨ q hq m o H hH h hHh hpos g hg j (by omega)]
      have e : (fun i => (σ - P o j) i - (o (j + 1) i : ℤ)) = σ - P o (j + 1) := by
        funext i; simp [P, Finset.sum_range_succ, ov]; ring
      rw [e]
  -- loops: adding twice an order vector
  have loop0 : ∀ p ∈ Finset.Icc 1 m, ∀ σ, G 0 σ ↔ G 0 (σ + ov o p + ov o p) := by
    intro p hp σ
    rw [Finset.mem_Icc] at hp
    obtain ⟨j, rfl⟩ : ∃ j, p = j + 1 := ⟨p - 1, by omega⟩
    have hG : G = fun j σ => Good Ψ g (Ioo (q j) (q (j + 1))) σ := rfl
    rw [hG] at transport ⊢; beta_reduce at transport ⊢
    rw [transport j (by omega) σ, transport j (by omega) (σ + ov o (j + 1) + ov o (j + 1)),
      loop_iff Ψ hΨ q hq m o H hH h hHh hpos g hg j (by omega)]
    have e : (fun i => (σ - P o j) i + (o (j + 1) i : ℤ) + o (j + 1) i) =
        σ + ov o (j + 1) + ov o (j + 1) - P o j := by
      funext i; simp [ov]; ring
    rw [e]
  -- the whole lattice
  have lat : ∀ l ∈ L o m, ∀ σ, G 0 σ ↔ G 0 (σ + l + l) := by
    intro l hl
    induction hl using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨p, hp, rfl⟩ := hx
      exact loop0 p hp
    | zero => intro σ; simp
    | add x y _ _ hx hy =>
      intro σ
      rw [hx σ, hy (σ + x + x)]
      have e : σ + x + x + y + y = σ + (x + y) + (x + y) := by abel
      rw [e]
    | neg x _ hx =>
      intro σ
      rw [hx (σ + -x + -x)]
      have e : σ + -x + -x + x + x = σ := by abel
      rw [e]
  -- from piece `a` to piece `b`
  have hstart : G a 0 := by
    intro x hx
    simp only [Ψ, Pi.zero_apply, Int.cast_zero, mul_zero, add_zero]
    rw [(hpiece a (by omega) x hx).2]; ring
  have hend : G b 0 := by
    have h1 := (transport a (by omega) (P o a)).2 (by simpa using hstart)
    have h2 := (lat l hl _).1 h1
    have e : P o a + l + l = P o b := by rw [add_assoc, ← hPl]; abel
    rw [e] at h2
    simpa using (transport b hbm (P o b)).1 h2
  refine ⟨a, b, hab, hbm, fun x hx => ?_⟩
  have h1 := hend x hx
  simp only [Ψ, Pi.zero_apply, Int.cast_zero, mul_zero, add_zero] at h1
  obtain ⟨hB0, hAE⟩ := hpiece b hbm x hx
  rw [hAE] at h1
  have : (E b x - E a x) * B ((x : ℂ), fun i => (Real.log (g i x) : ℂ)) = 0 := by
    rw [← h1]; ring
  rcases mul_eq_zero.1 this with h2 | h2
  · exact (sub_eq_zero.1 h2).symm
  · exact absurd h2 hB0

/-- **Corollary (no long sawtooth, bound `2 ^ r`).** Same hypotheses as `TheoremC.no_sawtooth`; the
formula follows the sawtooth `x - round x` through at most `2 ^ r` teeth, `r` the number of logs,
whatever the orders of the zeros. -/
theorem no_sawtooth_E1 {r : ℕ} (A B : ℂ × (Fin r → ℂ) → ℂ)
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
    m < 2 ^ r := by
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
  obtain ⟨a, b, hab, hbm, hEq⟩ := theoremE1 A B hA hB E hE q hq m o H hH h
    (by rw [hq0, hqm]; exact hHh) (by rw [hq0, hqm]; exact hpos) g
    (by rw [hq0, hqm]; exact hg) hpiece hcon
  have hmid : q b + 1 / 2 ∈ Ioo (q b) (q (b + 1)) := by
    simp only [q]; push_cast; constructor <;> linarith
  have := hEq _ hmid
  simp only [E] at this
  have : ((N + a : ℤ) : ℂ) = ((N + b : ℤ) : ℂ) := by linear_combination -this
  have : (N + a : ℤ) = N + b := by exact_mod_cast this
  omega

end TheoremE1
