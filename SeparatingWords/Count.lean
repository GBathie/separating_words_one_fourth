module

public import SeparatingWords.Bounds
public import SeparatingWords.Clocks
public import SeparatingWords.Occurrence

@[expose] public section

namespace SeparatingWords

open Finset

theorem ends_append {α : Type*} [DecidableEq α] (w x : List α) (c : α) :
    ends w (x ++ [c]) = if w <:+ x ++ [c] then insert (x.length + 1) (ends w x) else ends w x := by
  let : Inhabited α := ⟨c⟩
  ext t
  by_cases eq : t = x.length + 1
  · subst t
    have old : x.length + 1 ∉ ends w x := fun h => by
      have := (end_iff.mp h).1; omega
    have len : x.length + 1 = (x ++ [c]).length := by simp
    rw [end_iff, and_iff_right len.le]
    have take : (x ++ [c]).take (x.length + 1) = x ++ [c] := by rw [len, List.take_length]
    rw [take]
    by_cases hit : w <:+ x ++ [c] <;> simp [hit, old]
  · by_cases le : t ≤ x.length
    · simp [end_iff, List.take_append_of_le_length le, le, eq, show t ≤ x.length + 1 by omega,
        apply_ite (fun s : Finset ℕ => t ∈ s)]
    · have lt : x.length + 1 < t := by omega
      simp [end_iff, le, eq, show ¬t ≤ x.length + 1 by omega, apply_ite (fun s : Finset ℕ => t ∈ s)]

/-- Ordinary marker counts modulo a prime. This is the branch in which the
first two report lists have unequal cardinalities. -/
theorem marker_count_separator :
    ∃ C : ℝ,
      0 < C ∧
        ∀ (w x y : List Bool) (n : ℕ),
          w ≠ [] →
            x.length ≤ n →
            y.length ≤ n →
            (ends w x).card ≠ (ends w y).card →
            SeparatesWithin x y ((1 + w.length) * C * (1 + Real.log (n + 1))) := by
  classical
  obtain ⟨C, hC, avoid⟩ := bounded_prime_avoiding
  refine ⟨C, hC, fun w x y n hw xlen ylen diff => ?_⟩
  let z : ℤ := ((ends w x).card : ℤ) - (ends w y).card
  have nz : z ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast diff)
  obtain ⟨P, prime, _, good, size⟩ := avoid z.natAbs 0 (Int.natAbs_pos.mpr nz)
  have : NeZero P := ⟨prime.ne_zero⟩
  let R (u : List Bool) := ((ends w u).card : ZMod P)
  have regdiff : R x ≠ R y := by
    intro eq
    have zero : (z : ZMod P) = 0 := by simpa [z, R, sub_eq_zero] using eq
    exact
      good
        (by simpa using Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zero))
  let step (s : ZMod P) (_ : Bool) (e : Option (ZMod 1)) := s + if e.isSome then 1 else 0
  have upd (u : List Bool) (c : Bool) : R (u ++ [c]) = step (R u) c (report w univ (u ++ [c])) := by
    dsimp [R, step, report]
    rw [ends_append]
    have new_ : u.length + 1 ∉ ends w u := fun h => by
      have := (end_iff.mp h).1; omega
    by_cases hit : w <:+ u ++ [c] <;>
      simp [hit, new_, Subsingleton.elim (u.length : ZMod 1) default]
    intro impossible
    exact (impossible (Subsingleton.elim ..)).elim
  obtain ⟨d, hx, hy⟩ := dfa_of_registers w hw univ R step upd x y regdiff
  apply (separates_of_dfa d (iff_of_true hx hy)).mono
  have card (u : List Bool) (hu : u.length ≤ n) : (ends w u).card ≤ n + 1 := by
    calc
      _ ≤ (range (u.length + 1)).card := card_filter_le ..
      _ ≤ _ := by
        simp; omega
  have dsmall : z.natAbs ≤ n + 1 := by
    dsimp [z]; have := card x xlen; have := card y ylen; omega
  have logle :=
    Real.log_le_log (show (0 : ℝ) < z.natAbs by exact_mod_cast Int.natAbs_pos.mpr nz)
      (show (z.natAbs : ℝ) ≤ n + 1 by exact_mod_cast dsmall)
  have sz : (P : ℝ) ≤ C * (1 + Real.log (n + 1)) := by
    simp only [Nat.cast_zero, add_zero] at size
    exact size.trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)
  rw [Fintype.card_prod, reader_card, ZMod.card]
  simp only [card_univ, ZMod.card, mul_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [mul_assoc]
  gcongr
  exact_mod_cast Nat.sub_le w.length 1

end SeparatingWords
