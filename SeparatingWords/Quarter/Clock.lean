module

public import Mathlib.NumberTheory.Harmonic.Bounds
public import SeparatingWords.Clocks

@[expose] public section

namespace SeparatingWords.Quarter

open Finset Real

/-- Count a collision by its left index and its positive displacement minus one. -/
def collisions (t : ℕ → ℕ) (p a l : ℕ) : Finset (ℕ × ℕ) :=
  (Ico a (a + l) ×ˢ range l).filter fun z =>
    z.1 + (z.2 + 1) < a + l ∧ p ∣ t (z.1 + (z.2 + 1)) - t z.1

/-- One prime controls collisions simultaneously in every nonempty index interval. -/
theorem harmonic_clock :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℕ → ℕ) (m n cutoff Z : ℕ),
      (∀ i j, i < j → j < m → t i < t j) → (∀ j < m, t j ≤ n) → 0 < Z →
      ∃ p : ℕ, Nat.Prime p ∧ cutoff < p ∧ ¬ p ∣ Z ∧
        (∀ a l, 0 < l → a+l ≤ m → 8*(collisions t p a l).card < l) ∧
        (p:ℝ) ≤ C*(1+cutoff+log Z+8*m*(1+log m)*log (n+1)) := by
  classical
  obtain ⟨C,hC,avoid⟩ := bounded_prime_avoiding
  refine ⟨C,hC,fun t m n cutoff Z mono bound zpos => ?_⟩
  let pairs := (range m ×ˢ range m).filter (fun z => z.1+(z.2+1)<m)
  let delta (z : ℕ × ℕ) := t (z.1+(z.2+1)) - t z.1
  let w (z : ℕ × ℕ) := ((z.2:ℝ)+1)⁻¹
  let hits (p : ℕ) := pairs.filter (fun z => p ∣ delta z)
  let charge (p : ℕ) := ∑ z ∈ hits p, w z
  let bad := (Nat.primesLE n).filter (fun p => 1 ≤ 8*charge p)
  let prodBad := ∏ p ∈ bad, p
  have posW z : 0 ≤ w z := by dsimp [w]; positivity
  have limits z (hz : z ∈ pairs) : 0 < delta z ∧ delta z ≤ n := by
    have hj := (mem_filter.mp hz).2
    exact ⟨Nat.sub_pos_of_lt (mono _ _ (by omega) hj), (Nat.sub_le ..).trans (bound _ hj)⟩
  have prime p (hp : p ∈ bad) := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have positive : 0 < prodBad := prod_pos (fun p hp => (prime p hp).pos)
  have weightSum : ∑ z ∈ pairs, w z ≤ (m:ℝ)*(1+log m) := by
    calc
      _ ≤ ∑ z ∈ range m ×ˢ range m, w z :=
        sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun z _ _ => posW z)
      _ = (m:ℝ)*(harmonic m:ℝ) := by
        simp [sum_product, w, harmonic, Rat.cast_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log m) (by positivity)
  have divsum z (hz : z ∈ pairs) :
      ∑ p ∈ bad.filter (fun p => p ∣ delta z), log p ≤ log (n+1) := by
    let B := bad.filter (fun p => p ∣ delta z)
    have hprod := Finset.prod_primes_dvd (delta z) (s:=B)
      (fun p hp => (prime p (mem_filter.mp hp).1).prime) (fun p hp => (mem_filter.mp hp).2)
    have hpos : 0 < ∏ p ∈ B, p := prod_pos (fun p hp => (prime p (mem_filter.mp hp).1).pos)
    have hle : (∏ p ∈ B, p) ≤ n := (Nat.le_of_dvd (limits z hz).1 hprod).trans (limits z hz).2
    have hr : ((∏ p ∈ B, p : ℕ):ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (show (∏ p ∈ B, p) ≤ n+1 by omega)
    have h := log_le_log (by exact_mod_cast hpos) hr
    push_cast at h
    rwa [log_prod (fun p hp => by exact_mod_cast (prime p (mem_filter.mp hp).1).ne_zero)] at h
  have mass : ∑ p ∈ bad, charge p * log p ≤ (m:ℝ)*(1+log m)*log (n+1) := by
    calc
      _ = ∑ z ∈ pairs, w z * (∑ p ∈ bad.filter (fun p => p ∣ delta z), log p) := by
        unfold charge hits
        simp_rw [sum_mul, sum_filter, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro z _
        apply sum_congr rfl
        intro p _
        split_ifs <;> simp
      _ ≤ ∑ z ∈ pairs, w z * log (n+1) := sum_le_sum (fun z hz =>
        mul_le_mul_of_nonneg_left (divsum z hz) (posW z))
      _ ≤ _ := by
        rw [← sum_mul]; exact mul_le_mul_of_nonneg_right weightSum (log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n]))
  have logBad : log prodBad ≤ 8*((m:ℝ)*(1+log m)*log (n+1)) := by
    have h : log prodBad = ∑ p ∈ bad, log p := by
      dsimp [prodBad]
      push_cast
      exact log_prod (fun p hp => by exact_mod_cast (prime p hp).ne_zero)
    rw [h]
    apply le_trans _ (mul_le_mul_of_nonneg_left mass (by norm_num : (0:ℝ)≤8))
    rw [mul_sum]
    exact sum_le_sum fun p hp => by
      have := mul_le_mul_of_nonneg_right (mem_filter.mp hp).2 (log_natCast_nonneg p)
      linarith only [this]
  obtain ⟨p,hp,cut,good,size⟩ := avoid (Z*prodBad) cutoff (Nat.mul_pos zpos positive)
  have small : 8*charge p < 1 := by
    by_contra! h
    have ne : (hits p).Nonempty := by
      by_contra! e
      simp [charge,e] at h
      linarith
    obtain ⟨z,hz⟩ := ne
    obtain ⟨mem,dvd⟩ := mem_filter.mp hz
    have pn := (Nat.le_of_dvd (limits z mem).1 dvd).trans (limits z mem).2
    have pb : p ∈ bad := mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨pn,hp⟩,h⟩
    exact good (dvd_mul_of_dvd_right (dvd_prod_of_mem _ pb) _)
  refine ⟨p,hp,cut,fun dvd => good (dvd_mul_of_dvd_left dvd _),?_,size.trans ?_⟩
  · intro a l hl room
    let S := collisions t p a l
    have sub : S ⊆ hits p := by
      intro z hz
      obtain ⟨hz,lt,dvd⟩ := mem_filter.mp hz
      obtain ⟨hi,hj⟩ := mem_product.mp hz
      have := (mem_Ico.mp hi).2
      have := mem_range.mp hj
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),
        mem_range.mpr (by omega)⟩,by omega⟩,dvd⟩
    have sum : ∑ _z ∈ S, (l:ℝ)⁻¹ ≤ charge p :=
      (sum_le_sum (fun z (hz : z ∈ S) => by
        have h := mem_range.mp (mem_product.mp (mem_filter.mp hz).1).2
        change (l:ℝ)⁻¹ ≤ ((z.2:ℝ)+1)⁻¹
        exact inv_anti₀ (by positivity) (by exact_mod_cast (show z.2+1 ≤ l from h))
        )).trans (sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => posW z))
    simp only [sum_const,nsmul_eq_mul] at sum
    rw [← div_eq_mul_inv,div_le_iff₀ (by exact_mod_cast hl : (0:ℝ)<l)] at sum
    have h8 := mul_lt_mul_of_pos_right small (show 0<(l:ℝ) by exact_mod_cast hl)
    exact_mod_cast (show 8*(S.card:ℝ)<l by linarith only [sum,h8])
  · apply mul_le_mul_of_nonneg_left _ hC.le
    push_cast
    rw [log_mul (by exact_mod_cast zpos.ne') (by exact_mod_cast positive.ne')]
    linarith only [logBad]

end SeparatingWords.Quarter
