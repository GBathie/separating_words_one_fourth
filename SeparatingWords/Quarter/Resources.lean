module

public import SeparatingWords.Resources
public import SeparatingWords.Survivors

@[expose] public section

/-! Balance the two marker lengths at the fourth root of the input length and bound the product of reader and scanner states. -/

namespace SeparatingWords.Quarter

open Real

noncomputable def radius (n : ℕ) :=
  ⌈(n : ℝ) ^ (1 / 4 : ℝ)⌉₊

theorem radius_degree (n : ℕ) : n ≤ (radius n) ^ 2 * (radius n * radius n) := by
  have eq : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = n := by
    simpa [one_div] using
      Real.rpow_inv_natCast_pow (Nat.cast_nonneg (α := ℝ) n) (by decide : (4 : ℕ) ≠ 0)
  have h :=
    pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) _)
      (Nat.le_ceil ((n : ℝ) ^ (1 / 4 : ℝ))) 4
  rw [eq] at h
  have le : n ≤ radius n ^ 4 := by exact_mod_cast h
  convert le using 1; ring

theorem radius_le (n : ℕ) (hn : 0 < n) : (radius n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
  have h := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) (1 / 4 : ℝ))
  have one := Real.one_le_rpow (by exact_mod_cast hn : (1 : ℝ) ≤ n) (by norm_num : (0 : ℝ) ≤ 1 / 4)
  dsimp [radius]; linarith

theorem logBudget_all (n : ℕ) :
    (logBudget n : ℝ) ≤ (1 / Real.log 2) * Real.log (2 * (n : ℝ) + 2) := by
  have le : (2 : ℝ) ^ ((n + 1).log2) ≤ (n : ℝ) + 1 := by
    exact_mod_cast Nat.log2_self_le (by omega : n + 1 ≠ 0)
  have l := Real.log_le_log (by positivity) le
  rw [Real.log_pow] at l
  rw [show 2 * (n : ℝ) + 2 = 2 * (n + 1) by ring, Real.log_mul (by norm_num) (by positivity)]
  dsimp [logBudget]
  push_cast
  rw [one_div_mul_eq_div, le_div_iff₀ (by positivity : 0 < Real.log 2)]
  linarith

def coefficient (B : ℕ) :=
  (80 * B ^ 3 + 88) * 266 * (32 * B) * (6 * B)

theorem resource {B n N s q p m D L P a b F : ℕ} (big : 1 ≤ B) (positive : 1 ≤ s) (hN : N ≤ n + 1)
    (threshold : poolThreshold ≤ B) (qsize : (q : ℝ) ≤ B * (1 + Real.log (n + 1)))
    (msize : m ≤ 2 * s) (mp : 0 < m) (mN : m ≤ N)
    (psize :
      (p : ℝ) ≤
        B *
          (1 + q + ((s : ℝ) * (2 * logBudget n) + 3 + 8 * m * (1 + Real.log m)) * Real.log (n + 1)))
    (Psize : (P : ℝ) ≤ B * (1 + Real.log (N + 1))) (aSize : 2 ^ a ≤ 2 * N ^ 2)
    (bSize : 2 ^ b ≤ 2 * N ^ 2) (fsize : F ≤ 2 + 2 * a + b) (dsize : D ≤ F * (3 * (m.log2 + 1) + 1))
    (len : L ≤ F * (2 * ((2 * N).log2 + 1) * (3 * (m.log2 + 1) + 1))) :
    (q * p + (2 * s - 1) * D) * ((L + 1) * (16 * (poolThreshold + logBudget n)) * (2 * P)) ≤
      coefficient B * s * (logBudget n) ^ 8 := by
  let l := logBudget n
  have lp : 1 ≤ l := by simp [l, logBudget]
  obtain ⟨loga, logb, _⟩ := log_envelope n hN
  change _ ≤ (l : ℝ) at loga
  change _ ≤ 2 * (l : ℝ) at logb
  have lr : (1 : ℝ) ≤ l := by exact_mod_cast lp
  have sr : (1 : ℝ) ≤ s := by exact_mod_cast positive
  have br : (1 : ℝ) ≤ B := by exact_mod_cast big
  have qNat : q ≤ 2 * B * l := by
    apply (Nat.cast_le (α := ℝ)).mp; push_cast
    nlinarith only [qsize,
      mul_le_mul_of_nonneg_left (show 1 + Real.log (n + 1) ≤ 2 * l by linarith)
        (Nat.cast_nonneg (α := ℝ) B)]
  have PNat : P ≤ 3 * B * l := by
    apply (Nat.cast_le (α := ℝ)).mp; push_cast
    nlinarith only [Psize,
      mul_le_mul_of_nonneg_left (show 1 + Real.log (N + 1) ≤ 3 * l by linarith)
        (Nat.cast_nonneg (α := ℝ) B)]
  have mlog :=
    (Real.log_le_log (by exact_mod_cast mp : (0 : ℝ) < m)
          (show (m : ℝ) ≤ n + 1 by exact_mod_cast mN.trans hN)).trans
      loga
  have sl : (1 : ℝ) ≤ (s : ℝ) * l := one_le_mul_of_one_le_of_one_le sr lr
  have l2 : (l : ℝ) ≤ (l : ℝ) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left lr (Nat.cast_nonneg (α := ℝ) l)]
  have sl2 : (l : ℝ) ≤ (s : ℝ) * l ^ 2 := l2.trans (le_mul_of_one_le_left (by positivity) sr)
  have base : (1 : ℝ) ≤ (B : ℝ) * ((s : ℝ) * l ^ 2) :=
    one_le_mul_of_one_le_of_one_le br (lr.trans sl2)
  have coeff : 8 * (m : ℝ) * (1 + Real.log m) ≤ 8 * (2 * (s : ℝ)) * (2 * l) := by
    gcongr
    · exact_mod_cast msize
    · linarith
  have coeff' : (s : ℝ) * (2 * l) + 3 + 8 * m * (1 + Real.log m) ≤ 37 * ((s : ℝ) * l) := by
    nlinarith only [coeff, sl]
  have mult :
    ((s : ℝ) * (2 * l) + 3 + 8 * m * (1 + Real.log m)) * Real.log (n + 1) ≤
      37 * ((s : ℝ) * l) * l := by
    gcongr
    exact Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have qR : (q : ℝ) ≤ 2 * B * l := by exact_mod_cast qNat
  have qc : (q : ℝ) ≤ 2 * B * ((s : ℝ) * l ^ 2) := qR.trans (by gcongr)
  have stretch := le_mul_of_one_le_left (show 0 ≤ (s : ℝ) * l ^ 2 by positivity) br
  have inner :
    1 + (q : ℝ) + ((s : ℝ) * (2 * l) + 3 + 8 * m * (1 + Real.log m)) * Real.log (n + 1) ≤
      40 * B * ((s : ℝ) * l ^ 2) := by
    nlinarith only [base, qc, mult, stretch]
  have pNat : p ≤ 40 * B ^ 2 * s * l ^ 2 := by
    apply (Nat.cast_le (α := ℝ)).mp; push_cast
    nlinarith only [psize, mul_le_mul_of_nonneg_left inner (Nat.cast_nonneg (α := ℝ) B)]
  obtain ⟨ba, bb, bc⟩ := count_budget hN aSize bSize
  change a ≤ 3 * l at ba
  change b ≤ 3 * l at bb
  change _ ≤ 3 * l at bc
  have mlog2 : m.log2 < l :=
    (Nat.log2_lt mp.ne').mpr
      (lt_of_le_of_lt (mN.trans hN)
        ((Nat.log2_lt (by omega : n + 1 ≠ 0)).mp (by simp [l, logBudget])))
  have f : F ≤ 11 * l := by omega
  have depth : 3 * (m.log2 + 1) + 1 ≤ 4 * l := by omega
  have d : D ≤ 44 * l ^ 2 := dsize.trans (by nlinarith only [Nat.mul_le_mul f depth])
  have u : L ≤ 264 * l ^ 3 :=
    len.trans
      (by nlinarith only [Nat.mul_le_mul f (Nat.mul_le_mul (Nat.mul_le_mul_left 2 bc) depth)])
  have length_ : L + 1 ≤ 266 * l ^ 3 := by
    have := Nat.one_le_pow 3 l lp; omega
  have tn : 16 * (poolThreshold + l) ≤ 32 * B * l := by
    nlinarith only [Nat.mul_le_mul_left B lp, Nat.mul_le_mul_right l big, threshold]
  have reader : q * p + (2 * s - 1) * D ≤ (80 * B ^ 3 + 88) * s * l ^ 3 := by
    have ll : l ^ 2 ≤ l ^ 3 := Nat.pow_le_pow_right lp (by decide)
    have mk := Nat.mul_le_mul (Nat.sub_le (2 * s) 1) (d.trans (Nat.mul_le_mul_left 44 ll))
    nlinarith only [Nat.mul_le_mul qNat pNat, mk]
  calc
    _ ≤ ((80 * B ^ 3 + 88) * s * l ^ 3) * ((266 * l ^ 3) * (32 * B * l) * (2 * (3 * B * l))) := by
      gcongr
    _ = _ := by
      unfold coefficient; change _ = _ * s * l ^ 8; ring

end SeparatingWords.Quarter
