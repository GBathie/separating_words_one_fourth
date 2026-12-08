module

public import Mathlib.Tactic

@[expose] public section

namespace SeparatingWords.Quarter

namespace ClockRegister

/-- Only the first m cells of a common T-cell register are rotated. -/
def code {T m : ℕ} (hm : 0 < m) (le : m ≤ T) (t : ℤ) : Fin T :=
  ⟨(t % m).toNat, by
    have pos : (0 : ℤ) < m := by exact_mod_cast hm
    have := Int.emod_lt_of_pos t pos
    have := Int.emod_nonneg t pos.ne'
    omega⟩

theorem code_val {T m : ℕ} (hm : 0 < m) (le : m ≤ T) (t : ℤ) :
    ((code hm le t).val : ℤ) = t % m := by
  apply Int.toNat_of_nonneg
  exact Int.emod_nonneg _ (by exact_mod_cast hm.ne')

def shift {T m : ℕ} (hm : 0 < m) (le : m ≤ T) (k : ℤ) (a : Fin T) : Fin T :=
  if a.val < m then code hm le (a.val + k) else a

theorem shift_code {T m : ℕ} (hm : 0 < m) (le : m ≤ T) (k t : ℤ) :
    shift hm le k (code hm le t) = code hm le (t + k) := by
  have eq := code_val hm le t
  have pos : (0 : ℤ) < m := by exact_mod_cast hm
  have lt : (code hm le t).val < m := by
    have := Int.emod_lt_of_pos t pos; omega
  rw [shift, ite_eq_left lt, eq]
  apply Fin.ext
  simp [code, Int.emod_add_emod]

theorem shift_zero {T m : ℕ} (hm : 0 < m) (le : m ≤ T) (a : Fin T) : shift hm le 0 a = a := by
  by_cases lt : a.val < m
  · apply Fin.ext
    simp [shift, lt, code,
      Int.emod_eq_of_lt (by positivity) (show (a.val : ℤ) < m by exact_mod_cast lt)]
  · simp [shift, lt]

theorem shift_add {T m : ℕ} (hm : 0 < m) (le : m ≤ T) (k l : ℤ) (a : Fin T) :
    shift hm le l (shift hm le k a) = shift hm le (k + l) a := by
  by_cases lt : a.val < m
  · rw [show shift hm le k a = code hm le (a.val + k) by simp [shift, lt], shift_code]
    simp [shift, lt, add_assoc]
  · simp [shift, lt]

end ClockRegister

end SeparatingWords.Quarter
