module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic

@[expose] public section

/-! Logarithmic budgets for the gap primes and the number of selected tests. -/

namespace SeparatingWords

open Real

def logBudget (n : ℕ) :=
  (n + 1).log2 + 1

/-- The amplification exponent makes the distinguished moment dominate the tail. -/
theorem amplification_bound (n : ℕ) : (n + 1) ^ 2 < 2 ^ (2 * logBudget n) := by
  have lt : n + 1 < 2 ^ logBudget n := (Nat.log2_lt (by omega : n + 1 ≠ 0)).mp (by simp [logBudget])
  rw [Nat.mul_comm 2, pow_mul]
  exact Nat.pow_lt_pow_left lt (by decide)

theorem logBudget_le (n : ℕ) (hn : 2 ≤ n) : (logBudget n : ℝ) ≤ (3 / Real.log 2) * Real.log n := by
  have p := Nat.log2_self_le (by omega : n + 1 ≠ 0)
  have le : (2 : ℝ) ^ ((n + 1).log2) ≤ (n : ℝ) + 1 := by exact_mod_cast p
  have logle := Real.log_le_log (by positivity) le
  rw [Real.log_pow] at logle
  have ln2 : 0 < Real.log 2 := by positivity
  have lnn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have nreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have upper :=
    Real.log_le_log (show (0 : ℝ) < n + 1 by positivity)
      (show (n : ℝ) + 1 ≤ 2 * n by linarith only [nreal])
  rw [Real.log_mul (by norm_num) (by positivity)] at upper
  dsimp [logBudget]
  push_cast
  rw [div_mul_eq_mul_div, le_div_iff₀ ln2]
  linarith

theorem log_envelope (n : ℕ) {N : ℕ} (hN : N ≤ n + 1) :
    Real.log ((n : ℝ) + 1) ≤ logBudget n ∧
      Real.log ((N : ℝ) + 1) ≤ 2 * logBudget n ∧ Real.log n ≤ Real.log 2 * logBudget n := by
  let l := logBudget n
  have nl : n + 1 < 2 ^ l := (Nat.log2_lt (by omega : n + 1 ≠ 0)).mp (by simp [l, logBudget])
  have le : (n : ℝ) + 1 ≤ (2 : ℝ) ^ l := by exact_mod_cast nl.le
  have lo := Real.log_le_log (show (0 : ℝ) < n + 1 by positivity) le
  rw [Real.log_pow] at lo
  have lpos : 1 ≤ l := by simp [l, logBudget]
  have log2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have lnn : Real.log ((n : ℝ) + 1) ≤ l := by
    nlinarith [mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg (α := ℝ) l)]
  refine ⟨lnn, ?_, ?_⟩
  · have e :=
      Real.log_le_log (show (0 : ℝ) < N + 1 by positivity)
        (show (N : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1)
          by
          have h : (N : ℝ) ≤ n + 1 := by exact_mod_cast hN
          linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [Real.log_mul (by norm_num) (by positivity)] at e
    change _ ≤ 2 * (l : ℝ)
    linarith [show (1 : ℝ) ≤ l by exact_mod_cast lpos]
  · change _ ≤ Real.log 2 * l
    by_cases zero : n = 0
    · simp [zero]; positivity
    · have h := Real.log_le_log (show (0 : ℝ) < n by positivity) (show (n : ℝ) ≤ n + 1 by linarith)
      linarith

theorem count_budget {n N a b : ℕ} (hN : N ≤ n + 1) (aSize : 2 ^ a ≤ 2 * N ^ 2)
    (bSize : 2 ^ b ≤ 2 * N ^ 2) :
    a ≤ 3 * logBudget n ∧ b ≤ 3 * logBudget n ∧ (2 * N).log2 + 1 ≤ 3 * logBudget n := by
  let l := logBudget n
  have lpos : 1 ≤ l := by simp [l, logBudget]
  have nl : N ≤ 2 ^ l :=
    hN.trans ((Nat.log2_lt (by omega : n + 1 ≠ 0)).mp (by simp [l, logBudget])).le
  have cap : 2 * N ^ 2 ≤ 2 ^ (1 + 2 * l) := by
    calc
      _ ≤ 2 * (2 ^ l) ^ 2 := by gcongr
      _ = _ := by
        rw [pow_add, ← pow_mul, Nat.mul_comm l 2]; simp
  have bound (z : ℕ) (hz : 2 ^ z ≤ 2 * N ^ 2) : z ≤ 3 * l := by
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hz.trans cap)
    omega
  refine ⟨bound _ aSize, bound _ bSize, ?_⟩
  by_cases zero : N = 0
  · simp [zero]; omega
  · have ge : 2 * N ≤ 2 ^ (1 + l) := by simpa [pow_add] using Nat.mul_le_mul_left 2 nl
    have h :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        ((Nat.log2_self_le (by positivity : 2 * N ≠ 0)).trans ge)
    change _ ≤ 3 * l
    omega

end SeparatingWords
