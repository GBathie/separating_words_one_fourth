module

public import SeparatingWords.Markers
public import SeparatingWords.Moments

@[expose] public section

namespace SeparatingWords

open Finset
variable {α : Type*} [Inhabited α] [DecidableEq α]

def letterAt (x : List α) (j : ℕ) : α :=
  x[j]?.getD default

omit [DecidableEq α] in
theorem letterAt_eq {x : List α} {i : ℕ} (h : i < x.length) : letterAt x i = x[i] := by
  simp [letterAt, h]

/-- End times are one-based. Time zero is reserved for the sentinel. -/
def ends (w x : List α) : Finset ℕ :=
  (range (x.length + 1)).filter fun t => w <:+ x.take t

omit [Inhabited α] in
theorem end_iff {w x : List α} {t : ℕ} : t ∈ ends w x ↔ t ≤ x.length ∧ w <:+ x.take t := by
  simp [ends]

omit [DecidableEq α] in
theorem suffix_iff_letters {w x : List α} {t : ℕ} (ht : t ≤ x.length) (hw : w.length ≤ t) :
    w <:+ x.take t ↔ OccursAt (letterAt x) (letterAt w) w.length (t - w.length) := by
  rw [List.suffix_iff_eq_drop]
  have len : (x.take t).length = t := by simp [ht]
  rw [len]
  constructor
  · intro eqn i hi
    have right : t - w.length + i < t := by omega
    have left := congrArg (fun l : List α => letterAt l i) eqn
    rw [letterAt_eq hi] at left
    have inRange : i < ((x.take t).drop (t - w.length)).length := by
      simp [len]; omega
    rw [letterAt_eq inRange, List.getElem_drop, List.getElem_take] at left
    rw [letterAt_eq (by omega), letterAt_eq hi]
    exact left.symm
  · intro found
    apply List.ext_getElem
    · simp [len]; omega
    · intro i hi _
      rw [List.getElem_drop, List.getElem_take]
      have h := found i hi
      rw [letterAt_eq (by omega), letterAt_eq hi] at h
      exact h.symm

theorem ends_separated {w x : List α} (k : ℕ)
    (periods : ∀ p < k, ¬PeriodOn (letterAt w) w.length p) : Separated k (ends w x) := by
  intro a ha b hb ab
  obtain ⟨ta, sa⟩ := end_iff.mp ha
  obtain ⟨tb, sb⟩ := end_iff.mp hb
  have la := sa.length_le
  have lb := sb.length_le
  simp [ta, tb] at la lb
  have d :=
    occurrences_separated periods ((suffix_iff_letters ta la).mp sa)
      ((suffix_iff_letters tb lb).mp sb) (by omega)
  omega

theorem first_unequal (x y : List α) (size : x.length = y.length) (ne : x ≠ y) :
    ∃ i < x.length, letterAt x i ≠ letterAt y i ∧ ∀ j < i, letterAt x j = letterAt y j := by
  classical
  have ex : ∃ i, i < x.length ∧ letterAt x i ≠ letterAt y i := by
    by_contra! h
    apply ne
    apply List.ext_getElem size
    intro i hi hi'
    simpa [letterAt_eq hi, letterAt_eq hi'] using h i hi
  refine ⟨Nat.find ex, (Nat.find_spec ex).1, (Nat.find_spec ex).2, fun j hj => ?_⟩
  by_contra he
  exact Nat.find_min ex hj ⟨hj.trans (Nat.find_spec ex).1, he⟩

private def slice (x : List α) (start m : ℕ) :=
  (x.drop start).take m

omit [Inhabited α] [DecidableEq α] in
private theorem slice_length {x : List α} {s m : ℕ} (room : s + m ≤ x.length) :
    (slice x s m).length = m := by
  simp [slice]; omega

omit [DecidableEq α] in
private theorem slice_letter {x : List α} {s m j : ℕ} (room : s + m ≤ x.length) (hj : j < m) :
    letterAt (slice x s m) j = letterAt x (s + j) := by
  rw [letterAt_eq (by rwa [slice_length room]), letterAt_eq (by omega)]
  simp [slice]

/-- Either there is an early different letter, or a marker with separated
end times and a first discrepant end in the two streams. -/
theorem first_marker (x y : List α) (k : ℕ) (hk : k > 0) (size : x.length = y.length) (ne : x ≠ y) :
    (∃ i, i < 2 * k ∧ i < x.length ∧ letterAt x i ≠ letterAt y i) ∨
      ∃ (w : List α) (t : ℕ),
        w.length = 2 * k ∧
          t ≤ x.length ∧
          Separated k (ends w x) ∧
          Separated k (ends w y) ∧
          (t ∈ ends w x ↔ t ∉ ends w y) ∧ ∀ j < t, (j ∈ ends w x ↔ j ∈ ends w y) := by
  obtain ⟨i, hi, last, common⟩ := first_unequal x y size ne
  by_cases early : i < 2 * k
  · exact Or.inl ⟨_, early, hi, last⟩
  right
  let s := i + 1 - 2 * k
  have hs : s + 2 * k = i + 1 := by
    dsimp [s]; omega
  have rx : s + 2 * k ≤ x.length := by omega
  have ry : s + 2 * k ≤ y.length := by omega
  let X := slice x s (2 * k)
  let Y := slice y s (2 * k)
  have xl : X.length = 2 * k := slice_length rx
  have yl : Y.length = 2 * k := slice_length ry
  have c (j) (hj : j < 2 * k - 1) : letterAt X j = letterAt Y j := by
    rw [slice_letter rx (by omega), slice_letter ry (by omega)]
    exact common _ (by omega)
  have l : letterAt X (2 * k - 1) ≠ letterAt Y (2 * k - 1) := by
    rw [slice_letter rx (by omega), slice_letter ry (by omega), show s + (2 * k - 1) = i by omega]
    exact last
  have membership (w : List α) (hl : w.length = 2 * k) (z : List α) (r : s + 2 * k ≤ z.length) :
    i + 1 ∈ ends w z ↔ w = slice z s (2 * k) := by
    rw [end_iff, and_iff_right (by omega), List.suffix_iff_eq_drop]
    simp only [List.length_take, Nat.min_eq_left (show i + 1 ≤ z.length by omega), hl]
    rw [List.drop_take]
    simp [slice, s, show i + 1 - (i + 1 - 2 * k) = 2 * k by omega]
  have before (w : List α) (j : ℕ) (hj : j < i + 1) : j ∈ ends w x ↔ j ∈ ends w y := by
    have eq : x.take j = y.take j := by
      apply List.ext_getElem
      · simp [size]
      · intro l hl hl'
        rw [List.getElem_take, List.getElem_take]
        simp only [List.length_take] at hl hl'
        simpa [letterAt_eq (x := x) (i := l) (by omega),
          letterAt_eq (x := y) (i := l) (by omega)] using common l (by omega)
    simp [end_iff, eq, size]
  have neq : X ≠ Y := fun e => l (e ▸ rfl)
  rcases high_period_extension hk c l with high | high
  · have h : ∀ p < k, ¬PeriodOn (letterAt X) X.length p := xl ▸ high
    exact
      ⟨X, i + 1, xl, by omega, ends_separated _ h, ends_separated _ h, by
        simp [membership X xl x rx, membership X xl y ry, show slice x s (2 * k) = X from rfl,
          show slice y s (2 * k) = Y from rfl, neq],
        before X⟩
  · have h : ∀ p < k, ¬PeriodOn (letterAt Y) Y.length p := yl ▸ high
    exact
      ⟨Y, i + 1, yl, by omega, ends_separated _ h, ends_separated _ h, by
        simp [membership Y yl x rx, membership Y yl y ry, show slice x s (2 * k) = X from rfl,
          show slice y s (2 * k) = Y from rfl, Ne.symm neq],
        before Y⟩

end SeparatingWords
