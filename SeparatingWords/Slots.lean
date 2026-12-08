module

public import SeparatingWords.TimedIntervals

@[expose] public section

namespace SeparatingWords

variable {α : Type*} [DecidableEq α]

def rank (D : Finset α) (w : List α) (j : ℕ) :=
  (project D (w.take j)).length

private theorem rank_step (D : Finset α) (a : α) (w : List α) (j : ℕ) :
    rank D (a :: w) (j + 1) = rank D w j + if a ∈ D then 1 else 0 := by
  by_cases h : a ∈ D <;> simp [rank, project, h]

theorem rank_kept (D : Finset α) (w : List α) (j : ℕ) (hj : j < w.length) (keep : w[j] ∈ D) :
    ∃ h : rank D w j < (project D w).length, (project D w)[rank D w j] = w[j] := by
  induction w generalizing j with
  | nil => simp at hj
  | cons a w ih =>
    cases j with
    | zero => simp [rank, project, show a ∈ D from keep]
    | succ j =>
      have lt : j < w.length := by simpa using hj
      obtain ⟨le, eq⟩ := ih j lt keep
      by_cases h : a ∈ D <;> simp [rank_step, project, h] at le eq ⊢ <;> exact ⟨le, eq⟩

theorem rank_strict (D : Finset α) (w : List α) {j k : ℕ} (hj : j < w.length) (keep : w[j] ∈ D)
    (lt : j < k) : rank D w j < rank D w k := by
  induction w generalizing j k with
  | nil => simp at hj
  | cons a w ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    rw [rank_step]
    cases j with
    | zero => simp [rank, project, show a ∈ D from keep]
    | succ j =>
      rw [rank_step]
      have h := ih (j := j) (k := k) (by simpa using hj) keep (by omega)
      omega

theorem rank_onto (D : Finset α) (w : List α) (k : ℕ) (hk : k < (project D w).length) :
    ∃ j, ∃ hj : j < w.length, w[j] ∈ D ∧ rank D w j = k := by
  induction w generalizing k with
  | nil => simp [project] at hk
  | cons a w ih =>
    by_cases h : a ∈ D
    · cases k with
      | zero => exact ⟨0, by simp, h, by simp [rank, project]⟩
      | succ k =>
        obtain ⟨j, hj, kept, eq⟩ := ih k (by simpa [project, h] using hk)
        exact ⟨j + 1, by simpa using hj, kept, by simp [rank_step, h, eq]⟩
    · obtain ⟨j, hj, kept, eq⟩ := ih k (by simpa [project, h] using hk)
      exact ⟨j + 1, by simpa using hj, kept, by simp [rank_step, h, eq]⟩

end SeparatingWords
