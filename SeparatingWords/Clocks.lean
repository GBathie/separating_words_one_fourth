module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Tactic

@[expose] public section

namespace SeparatingWords

open Finset Real Nat
open scoped BigOperators

/-- A finite interval with log prime product exceeding log D contains a
prime avoiding D. The lower cutoff can exclude both the marker and q₀. -/
theorem prime_avoiding (D b K : ℕ) (pos : 0 < D)
    (budget : Real.log D + Real.log (primorial b) < Chebyshev.theta K) :
    ∃ p, Nat.Prime p ∧ b < p ∧ p ≤ K ∧ ¬p ∣ D := by
  by_contra! h
  have div : primorial K ∣ D * primorial b := by
    rw [primorial_eq_prod_primesLE]
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (Nat.mem_primesLE.mp hp).2.prime
    · intro p hp
      obtain ⟨le, prime⟩ := Nat.mem_primesLE.mp hp
      by_cases small : p ≤ b
      · exact dvd_mul_of_dvd_right (prime.dvd_primorial_iff.mpr small) _
      · exact dvd_mul_of_dvd_left (h p prime (by omega) le) _
  have le := Nat.le_of_dvd (Nat.mul_pos pos (primorial_pos b)) div
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at budget
  have le' :=
    Real.log_le_log (show (0 : ℝ) < primorial K by exact_mod_cast primorial_pos K)
      (show (primorial K : ℝ) ≤ (D : ℝ) * primorial b by exact_mod_cast le)
  rw [Real.log_mul (by positivity) (by exact_mod_cast primorial_ne_zero b)] at le'
  linarith

/-- An arithmetic criterion for at most half the pool to pass a changed gap.
It uses only a lower bound on the pool size and the smallest allowed prime. -/
theorem few_prime_divisors (Q : Finset ℕ) (T D : ℕ) (hD : 0 < D) (hT : 1 < T)
    (prime : ∀ q ∈ Q, Nat.Prime q) (large : ∀ q ∈ Q, T ≤ q)
    (pool : 2 * Real.log D ≤ Q.card * Real.log T) : 2 * (Q.filter (· ∣ D)).card ≤ Q.card := by
  let B := Q.filter (· ∣ D)
  have div : ∏ q ∈ B, q ∣ D :=
    Finset.prod_primes_dvd D (fun q hq => (prime q (mem_filter.mp hq).1).prime)
      (fun q hq => (mem_filter.mp hq).2)
  have low : T ^ B.card ≤ D :=
    calc
      _ = ∏ _q ∈ B, T := by simp
      _ ≤ ∏ q ∈ B, q := Finset.prod_le_prod (fun q hq => large q (mem_filter.mp hq).1)
      _ ≤ D := Nat.le_of_dvd hD div
  have logs :=
    Real.log_le_log (show (0 : ℝ) < (T : ℝ) ^ B.card by positivity)
      (show (T : ℝ) ^ B.card ≤ D by exact_mod_cast low)
  rw [Real.log_pow] at logs
  have pos := Real.log_pos (show (1 : ℝ) < T by exact_mod_cast hT)
  change 2 * B.card ≤ Q.card
  suffices hh : 2 * (B.card : ℝ) ≤ Q.card by exact_mod_cast hh
  apply le_of_mul_le_mul_right _ pos
  linarith

open Filter

/-- A fixed linear lower bound on Chebyshev's theta, sufficient for both
prime choices. Mathlib supplies the elementary Chebyshev estimates. -/
theorem eventual_theta : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Real.log 2 / 2 * n ≤ Chebyshev.theta n := by
  apply eventually_atTop.mp
  have pos : 0 < Real.log 2 / 2 := by positivity
  have est :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (Chebyshev.isLittleO_psi_sub_theta_id.bound pos)
  filter_upwards [est, eventually_ge_atTop (7 : ℕ)] with n h hn
  change ‖Chebyshev.psi n - Chebyshev.theta n‖ ≤ Real.log 2 / 2 * ‖(n : ℝ)‖ at h
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
  have := Chebyshev.psi_ge_of_seven_le hn
  linarith [le_abs_self (Chebyshev.psi n - Chebyshev.theta n)]

theorem bounded_prime_avoiding :
    ∃ C : ℝ,
      0 < C ∧
        ∀ D b : ℕ,
          0 < D → ∃ p : ℕ, Nat.Prime p ∧ b < p ∧ ¬p ∣ D ∧ (p : ℝ) ≤ C * (1 + b + Real.log D) := by
  obtain ⟨N, lower⟩ := eventual_theta
  let c := (4 : ℝ) / Real.log 2
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < c := by
    dsimp [c]; positivity
  refine ⟨N + 1 + c * (1 + Real.log 4), by positivity, fun D b hD => ?_⟩
  let z := 1 + Real.log D + Real.log 4 * b
  let K := N + ⌈c * z⌉₊
  have zpos : 0 < z := by
    dsimp [z]; positivity
  have lb := lower K (Nat.le_add_right ..)
  have clo : c * z ≤ (K : ℝ) := by
    dsimp [K]; push_cast; linarith [Nat.le_ceil (c * z), Nat.cast_nonneg (α := ℝ) N]
  have ce : (Real.log 2 / 2) * c = 2 := by
    dsimp [c]; field_simp; ring
  have logb := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) b)
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at logb
  have budget : Real.log D + Real.log (primorial b) < Chebyshev.theta K := by
    have hh := mul_le_mul_of_nonneg_left clo pos.le
    dsimp [z] at *
    nlinarith [mul_le_mul_of_nonneg_left clo (show 0 ≤ Real.log 2 / 2 by positivity),
      mul_assoc (Real.log 2 / 2) c (1 + Real.log D + Real.log 4 * b) |>.symm.trans (by rw [ce])]
  obtain ⟨p, hp, hb, hK, hd⟩ := prime_avoiding D b K hD budget
  refine ⟨p, hp, hb, hd, ?_⟩
  have klt := Nat.ceil_lt_add_one (mul_pos hc zpos).le
  have pK : (p : ℝ) ≤ N + (⌈c * z⌉₊ : ℝ) := by exact_mod_cast hK
  have nonneg := Real.log_natCast_nonneg D
  have zle : z ≤ (1 + Real.log 4) * (1 + b + Real.log D) := by
    dsimp [z];
    nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 4),
      mul_nonneg (Real.log_natCast_nonneg 4) nonneg, Nat.cast_nonneg (α := ℝ) b]
  nlinarith [mul_le_mul_of_nonneg_left zle hc.le,
    mul_nonneg (show 0 ≤ (N : ℝ) + 1 by positivity) (show 0 ≤ (b : ℝ) + Real.log D by positivity)]

/-- A single pool in (T,16T] works for all gap differences up to n. -/
theorem prime_pool :
    ∃ N : ℕ,
      ∀ T n : ℕ,
        N ≤ T →
          Real.log n ≤ Real.log 2 * T →
          ∃ Q : Finset ℕ,
            Q.Nonempty ∧
              (∀ q ∈ Q, Nat.Prime q ∧ T < q ∧ q ≤ 16 * T) ∧
              ∀ D : ℕ, 0 < D → D ≤ n → 2 * (Q.filter (· ∣ D)).card ≤ Q.card := by
  obtain ⟨N, lower⟩ := eventual_theta
  refine ⟨max N 16, fun T n hT hn => ?_⟩
  let K := 16 * T
  let Q := Nat.primesLE K \ Nat.primesLE T
  have h16 : 16 ≤ T := (le_max_right ..).trans hT
  have hTK : T ≤ K := by
    dsimp [K]; omega
  have sub := Nat.primesLE_mono hTK
  have props q (hq : q ∈ Q) : Nat.Prime q ∧ T < q ∧ q ≤ K := by
    obtain ⟨hq, he⟩ := mem_sdiff.mp hq
    obtain ⟨hk, pr⟩ := Nat.mem_primesLE.mp hq
    exact
      ⟨pr, by
        by_contra! h; exact he (Nat.mem_primesLE.mpr ⟨h, pr⟩), hk⟩
  have sum := sum_sdiff (f := fun q : ℕ => Real.log q) sub
  rw [← Chebyshev.theta_eq_sum_primesLE_log, ← Chebyshev.theta_eq_sum_primesLE_log] at sum
  have high := lower K (((le_max_left ..).trans hT).trans hTK)
  have low := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) T)
  have l4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have logK : Real.log K ≤ 2 * Real.log T := by
    change Real.log ((16 * T : ℕ) : ℝ) ≤ _
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 16)
        (show (16 : ℝ) ≤ T by exact_mod_cast h16)]
  have sumle : ∑ q ∈ Q, Real.log q ≤ Q.card * (2 * Real.log T) := by
    calc
      _ ≤ ∑ _q ∈ Q, 2 * Real.log T :=
        sum_le_sum
          (fun q hq =>
            (Real.log_le_log (by exact_mod_cast (props q hq).1.pos)
                  (by exact_mod_cast (props q hq).2.2)).trans
              logK)
      _ = _ := by simp
  change ∑ q ∈ Q, Real.log q + _ = _ at sum
  rw [l4] at low
  change Real.log 2 / 2 * ((16 * T : ℕ) : ℝ) ≤ _ at high
  push_cast at high
  have key : 3 * (Real.log 2 * T) ≤ Q.card * Real.log T := by linarith
  have hnQ : Q.Nonempty := by
    by_contra! empty
    rw [empty, card_empty, Nat.cast_zero, zero_mul] at key
    have pos : 0 < Real.log 2 * T := by positivity
    linarith
  refine
    ⟨Q, hnQ, props, fun D hD hnD =>
      few_prime_divisors Q T D hD (by omega) (fun q hq => (props q hq).1)
        (fun q hq => (props q hq).2.1.le) ?_⟩
  have le := Real.log_le_log (by exact_mod_cast hD) (show (D : ℝ) ≤ n by exact_mod_cast hnD)
  calc
    2 * Real.log D ≤ 2 * (Real.log 2 * T) := by linarith only [le.trans hn]
    _ ≤ 3 * (Real.log 2 * T) := by
      gcongr; norm_num
    _ ≤ _ := key

end SeparatingWords
