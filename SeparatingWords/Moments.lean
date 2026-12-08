module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section

/-! A Chebyshev amplifier with a natural-number degree budget. -/

namespace SeparatingWords

open Polynomial Polynomial.Chebyshev Finset

private theorem cheb_growth (d : ℝ) (hd : 0 ≤ d) (m : ℕ) :
    1 + (m : ℝ) ^ 2 * d ≤ (T ℝ m).eval (1 + d) ∧
      (2 * (m : ℝ) + 1) * d ≤ (T ℝ (m + 1 : ℤ)).eval (1 + d) - (T ℝ m).eval (1 + d) := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    have recur := congrArg (Polynomial.eval (1 + d)) (T_add_two ℝ (m : ℤ))
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at recur
    have pos : 1 ≤ (T ℝ ((m : ℤ) + 1)).eval (1 + d) := by
      nlinarith [mul_nonneg (sq_nonneg (m : ℝ)) hd,
        mul_nonneg (show 0 ≤ 2 * (m : ℝ) + 1 by positivity) hd, ih.1, ih.2]
    constructor
    · nlinarith [ih.1, ih.2]
    · rw [show (m : ℤ) + 1 + 1 = m + 2 by ring, recur]
      nlinarith [mul_nonneg hd (sub_nonneg.mpr pos), ih.2]

private theorem cheb_unit (m : ℕ) (x : ℝ) (hx : -1 ≤ x) (hx' : x ≤ 1) : |(T ℝ m).eval x| ≤ 1 := by
  conv_lhs => rw [← Real.cos_arccos hx hx', T_real_cos]
  exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

private noncomputable def amplifier (n H a m : ℕ) : ℝ[X] :=
  (T ℝ m).comp (C (1 + (H : ℝ) / n + 2 * (a : ℝ) / n) - C (2 / (n : ℝ)) * X)

private theorem amplifier_eval (n H a m : ℕ) (t : ℝ) :
    (amplifier n H a m).eval t = (T ℝ m).eval (1 + (H : ℝ) / n - 2 * (t - a) / n) := by
  simp [amplifier, eval_comp]
  ring_nf

private theorem amplifier_degree (n H a m : ℕ) : (amplifier n H a m).natDegree ≤ m := by
  apply natDegree_comp_le.trans
  rw [natDegree_T]
  simp only [Int.natAbs_natCast]
  conv_rhs => rw [← Nat.mul_one m]
  apply Nat.mul_le_mul_left
  apply natDegree_sub_le_of_le (m := 1) (n := 1)
  · simp
  · exact (natDegree_mul_le.trans (by simp))

/-- If all signed moments through the degree of a polynomial vanish, the
polynomial also has zero signed sum. -/
theorem moment_of_polynomial (S : Finset ℕ) (w : ℕ → ℤ) (P : ℝ[X])
    (h : ∑ t ∈ S, (w t : ℝ) * P.eval (t : ℝ) ≠ 0) :
    ∃ j ≤ P.natDegree, ∑ t ∈ S, w t * (t : ℤ) ^ j ≠ 0 := by
  by_contra! hz
  apply h
  simp_rw [eval_eq_sum_range, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j hj
  have hh : ∑ t ∈ S, (w t : ℝ) * (t : ℝ) ^ j = 0 := by
    exact_mod_cast hz j (by simpa using mem_range.mp hj)
  calc
    _ = P.coeff j * ∑ t ∈ S, (w t : ℝ) * (t : ℝ) ^ j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro _ _
      ring
    _ = 0 := by rw [hh, mul_zero]

/-- At the least support point `a`, allow one exceptional point `u` inside
the first gap. The hypotheses on `m,b` give degree O(sqrt(n/H) log n). -/
theorem isolated_moment (S : Finset ℕ) (w : ℕ → ℤ) {n H a u m b : ℕ} (hn : 0 < n) (ha : a ∈ S)
    (hau : a < u) (hu : u ≤ n + 1) (bounds : ∀ t ∈ S, a ≤ t ∧ t ≤ n)
    (gap : ∀ t ∈ S, t ≠ a → t = u ∨ a + H ≤ t) (signs : ∀ t ∈ S, |w t| = 1) (degree : n ≤ m ^ 2 * H)
    (amplitude : (n + 1) ^ 2 < 2 ^ b) : ∃ j ≤ m * b + 1, ∑ t ∈ S, w t * (t : ℤ) ^ j ≠ 0 := by
  let A := amplifier n H a m
  let P : ℝ[X] := (C (u : ℝ) - X) * A ^ b
  have pos : (0 : ℝ) < n := by exact_mod_cast hn
  have at_a : 2 ≤ A.eval (a : ℝ) := by
    change 2 ≤ (amplifier n H a m).eval _
    rw [amplifier_eval]
    simp only [sub_self, mul_zero, zero_div, sub_zero]
    have low := (cheb_growth ((H : ℝ) / n) (by positivity) m).1
    have hdeg : (n : ℝ) ≤ (m : ℝ) ^ 2 * H := by exact_mod_cast degree
    have hdiv : 1 ≤ (m : ℝ) ^ 2 * (H / n) := by
      rw [← mul_div_assoc, le_div_iff₀ pos]
      simpa using hdeg
    linarith
  have elsewhere (t : ℕ) (ht : t ∈ S.erase a) : |P.eval (t : ℝ)| ≤ n + 1 := by
    obtain ⟨hne, ht⟩ := mem_erase.mp ht
    have ht' := bounds t ht
    have hu' : (u : ℝ) ≤ n + 1 := by exact_mod_cast hu
    have ht'' : (t : ℝ) ≤ n := by exact_mod_cast ht'.2
    have size : |(u : ℝ) - t| ≤ n + 1 :=
      abs_le.mpr
        (by constructor <;> linarith [Nat.cast_nonneg (α := ℝ) u, Nat.cast_nonneg (α := ℝ) t])
    simp only [P, eval_mul, eval_sub, eval_C, eval_X, eval_pow, abs_mul, abs_pow]
    rcases gap t ht hne with rfl | far
    · simp; positivity
    · have hfar : (a : ℝ) + H ≤ t := by exact_mod_cast far
      have hh : |A.eval (t : ℝ)| ≤ 1 := by
        rw [show A = amplifier n H a m from rfl, amplifier_eval]
        apply cheb_unit <;> field_simp [pos.ne'] <;>
          nlinarith [Nat.cast_nonneg (α := ℝ) H, Nat.cast_nonneg (α := ℝ) a]
      exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hh)).trans size
  have Pdeg : P.natDegree ≤ m * b + 1 := by
    calc
      _ ≤ (C (u : ℝ) - X).natDegree + (A ^ b).natDegree := natDegree_mul_le
      _ ≤ 1 + b * m :=
        Nat.add_le_add (natDegree_sub_le_of_le (m := 1) (n := 1) (by simp) (by simp))
          ((natDegree_pow_le.trans (Nat.mul_le_mul_left b (amplifier_degree ..))))
      _ = _ := by ring
  have absw t (ht : t ∈ S) : |(w t : ℝ)| = 1 := by exact_mod_cast signs t ht
  have peak : (2 : ℝ) ^ b ≤ |(w a : ℝ) * P.eval (a : ℝ)| := by
    simp only [P, eval_mul, eval_sub, eval_C, eval_X, eval_pow, abs_mul, absw a ha, one_mul,
      abs_pow]
    have hau' : (a : ℝ) + 1 ≤ u := by exact_mod_cast hau
    have h : 1 ≤ |(u : ℝ) - a| := by
      rw [abs_of_nonneg (by linarith)]; linarith
    calc
      _ ≤ |A.eval (a : ℝ)| ^ b := by
        gcongr; exact at_a.trans (le_abs_self _)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) h
  have outside : |∑ t ∈ S.erase a, (w t : ℝ) * P.eval (t : ℝ)| ≤ (n + 1) ^ 2 := by
    calc
      _ ≤ ∑ t ∈ S.erase a, |(w t : ℝ) * P.eval (t : ℝ)| := abs_sum_le_sum_abs ..
      _ ≤ ∑ _t ∈ S.erase a, ((n : ℝ) + 1) := by
        apply sum_le_sum
        intro t ht
        simpa [abs_mul, absw t (mem_of_mem_erase ht)] using elsewhere t ht
      _ ≤ _ := by
        have sub : S.erase a ⊆ range (n + 1) := fun t ht =>
          mem_range.mpr
            (by
              have := (bounds t (mem_of_mem_erase ht)).2; omega)
        have sz : ((S.erase a).card : ℝ) ≤ n + 1 := by
          exact_mod_cast (card_le_card sub).trans_eq (card_range _)
        simp only [sum_const, nsmul_eq_mul, sq]
        gcongr
  have nz : ∑ t ∈ S, (w t : ℝ) * P.eval (t : ℝ) ≠ 0 := by
    intro hz
    have e := sum_erase_add _ (fun t => (w t : ℝ) * P.eval (t : ℝ)) ha
    rw [hz] at e
    have ee : ∑ t ∈ S.erase a, (w t : ℝ) * P.eval (t : ℝ) = -((w a : ℝ) * P.eval (a : ℝ)) := by
      linarith
    rw [ee, abs_neg] at outside
    have strict : ((n : ℝ) + 1) ^ 2 < 2 ^ b := by exact_mod_cast amplitude
    linarith
  obtain ⟨j, hj, hz⟩ := moment_of_polynomial S w P nz
  exact ⟨j, hj.trans Pdeg, hz⟩

def Separated (H : ℕ) (S : Finset ℕ) :=
  ∀ a ∈ S, ∀ b ∈ S, a < b → a + H ≤ b

/-- Two distinct separated start sets have different integral power sums
of degree at most m*b+1. Common starts cancel before locating the first gap. -/
theorem separated_moment (A B : Finset ℕ) {n H m b : ℕ} (hn : 0 < n) (bounds : ∀ t ∈ A ∪ B, t ≤ n)
    (diff : A ≠ B) (sa : Separated H A) (sb : Separated H B) (degree : n ≤ m ^ 2 * H)
    (amplitude : (n + 1) ^ 2 < 2 ^ b) :
    ∃ j ≤ m * b + 1, ∑ t ∈ A, (t : ℤ) ^ j ≠ ∑ t ∈ B, (t : ℤ) ^ j := by
  classical
  let S := (A \ B) ∪ (B \ A)
  have incl : S ⊆ A ∪ B := by
    intro t; simp [S]; tauto
  have hnS : S.Nonempty := by
    by_contra! h
    apply diff
    ext t
    have hh : t ∉ S := by simp [h]
    simp [S] at hh
    tauto
  let a := S.min' hnS
  have ha : a ∈ S := min'_mem S _
  let near := S.filter fun t => a < t ∧ t < a + H
  have uniqueNear (i j : ℕ) (hi : i ∈ near) (hj : j ∈ near) (hlt : i < j) : False := by
    obtain ⟨iS, ai, di⟩ := mem_filter.mp hi
    obtain ⟨jS, aj, dj⟩ := mem_filter.mp hj
    have aAB := incl ha
    have iAB := incl iS
    have jAB := incl jS
    simp only [mem_union] at aAB iAB jAB
    rcases aAB with aA | aB <;> rcases iAB with iA | iB <;> rcases jAB with jA | jB <;>
      first
      | have := sa _ aA _ iA ai; omega
      | have := sb _ aB _ iB ai; omega
      | have := sa _ aA _ jA aj; omega
      | have := sb _ aB _ jB aj; omega
      | have := sa _ iA _ jA hlt; omega
      | have := sb _ iB _ jB hlt; omega
  have exc : ∃ u, a < u ∧ u ≤ n + 1 ∧ ∀ t ∈ near, t = u := by
    by_cases h : near.Nonempty
    · obtain ⟨u, hu⟩ := h
      have hh := mem_filter.mp hu
      refine
        ⟨u, hh.2.1, by
          have := bounds u (incl hh.1); omega, fun t ht => ?_⟩
      rcases lt_trichotomy t u with h | h | h
      · exact (uniqueNear t u ht hu h).elim
      · exact h
      · exact (uniqueNear u t hu ht h).elim
    · exact
        ⟨a + 1, by omega, by
          have := bounds a (incl ha); omega, fun t ht => (h ⟨t, ht⟩).elim⟩
  obtain ⟨u, hau, hu, only⟩ := exc
  let w (t : ℕ) : ℤ := if t ∈ A then 1 else -1
  obtain ⟨j, hj, hz⟩ :=
    isolated_moment S w hn ha hau hu (fun t ht => ⟨min'_le _ _ ht, bounds t (incl ht)⟩)
      (fun t ht hne => by
        by_cases far : a + H ≤ t
        · exact Or.inr far
        · exact
            Or.inl
              (only t
                (mem_filter.mpr
                  ⟨ht, by
                    have := min'_le S t ht; change a ≤ t at this; omega⟩)))
      (fun t _ => by
        simp [w]; split <;> norm_num)
      degree amplitude
  refine ⟨j, hj, fun eq => hz ?_⟩
  have dis : Disjoint (A \ B) (B \ A) :=
    disjoint_left.mpr (fun t ht ht' => (mem_sdiff.mp ht).2 (mem_sdiff.mp ht').1)
  have eA := sum_sdiff (s₁ := A ∩ B) (s₂ := A) (f := fun t : ℕ => (t : ℤ) ^ j) inter_subset_left
  have eB := sum_sdiff (s₁ := A ∩ B) (s₂ := B) (f := fun t : ℕ => (t : ℤ) ^ j) inter_subset_right
  have ea : A \ (A ∩ B) = A \ B := by
    ext; simp
  have eb : B \ (A ∩ B) = B \ A := by
    ext; simp
  rw [ea] at eA
  rw [eb] at eB
  have one : ∑ t ∈ A \ B, w t * (t : ℤ) ^ j = ∑ t ∈ A \ B, (t : ℤ) ^ j := by
    apply sum_congr rfl
    intro t ht
    simp [w, (mem_sdiff.mp ht).1]
  have neg : ∑ t ∈ B \ A, w t * (t : ℤ) ^ j = -∑ t ∈ B \ A, (t : ℤ) ^ j := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro t ht
    simp [w, (mem_sdiff.mp ht).2]
  rw [show S = _ from rfl, sum_union dis, one, neg]
  omega

open Finset

/-- Uniform size bound for the integer encoding the moment discrepancy. -/
theorem moment_size (A B : Finset ℕ) (n j : ℕ) (hAB : ∀ i ∈ A ∪ B, i ≤ n) :
    ((∑ i ∈ A, (i : ℤ) ^ j) - ∑ i ∈ B, (i : ℤ) ^ j).natAbs ≤ (n + 1) ^ (j + 1) := by
  let z := (∑ i ∈ A, (i : ℤ) ^ j) - ∑ i ∈ B, (i : ℤ) ^ j
  have boundSum (S : Finset ℕ) (sub : S ⊆ A ∪ B) : ∑ i ∈ S, i ^ j ≤ (n + 1) ^ (j + 1) := by
    have subset : S ⊆ range (n + 1) := fun i hi =>
      mem_range.mpr
        (by
          have := hAB i (sub hi); omega)
    have card := (card_le_card subset).trans_eq (card_range _)
    calc
      _ ≤ ∑ _i ∈ S, (n + 1) ^ j :=
        sum_le_sum
          (fun i hi =>
            Nat.pow_le_pow_left
              (by
                have := hAB i (sub hi); omega)
              _)
      _ ≤ _ := by
        simp [pow_succ]; nlinarith [Nat.mul_le_mul_right ((n + 1) ^ j) card]
  show z.natAbs ≤ (n + 1) ^ (j + 1)
  have amax := boundSum A subset_union_left
  have bmax := boundSum B subset_union_right
  have e : z = ((∑ i ∈ A, i ^ j : ℕ) : ℤ) - ((∑ i ∈ B, i ^ j : ℕ) : ℤ) := by
    push_cast; rfl
  rw [e]
  omega

theorem phase_of_moment (A B : Finset ℕ) (j p : ℕ) [NeZero p]
    (avoidZ : ¬(p : ℤ) ∣ (∑ i ∈ A, (i : ℤ) ^ j) - ∑ i ∈ B, (i : ℤ) ^ j) :
    ∃ r : ZMod p,
      (A.filter (fun i : ℕ => (i : ZMod p) = r)).card ≠
        (B.filter (fun i : ℕ => (i : ZMod p) = r)).card := by
  by_contra! same
  apply avoidZ
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  apply sub_eq_zero.mpr
  have group (S : Finset ℕ) :
    ∑ i ∈ S, (i : ZMod p) ^ j =
      ∑ r : ZMod p, ((S.filter (fun i : ℕ => (i : ZMod p) = r)).card : ZMod p) * r ^ j := by
    rw [← sum_fiberwise S (fun i => (i : ZMod p))]
    apply sum_congr rfl
    intro r _
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
  simp only [group, same]

end SeparatingWords
