module

public import SeparatingWords.Calendar
public import SeparatingWords.Occurrence
public import SeparatingWords.Reader

public section

/-! The binary reader emits an optional marker report at each bit. -/

namespace SeparatingWords

private noncomputable def tapeFrom {M : ℕ} (w : List Bool) (E : Finset (ZMod M))
    (seen : List Bool) : List Bool → List (Option (ZMod M))
  | [] => []
  | c :: cs => report w E (seen ++ [c]) :: tapeFrom w E (seen ++ [c]) cs

noncomputable def tape {M : ℕ} (w : List Bool) (E : Finset (ZMod M)) (x : List Bool) :=
  tapeFrom w E [] x

theorem tape_append {M : ℕ} (w : List Bool) (E : Finset (ZMod M)) (x : List Bool) (c : Bool) :
    tape w E (x ++ [c]) = tape w E x ++ [report w E (x ++ [c])] := by
  have aux (seen v : List Bool) :
    tapeFrom w E seen (v ++ [c]) = tapeFrom w E seen v ++ [report w E (seen ++ v ++ [c])] := by
    induction v generalizing seen with
    | nil => simp [tapeFrom]
    | cons a v ih => simp [tapeFrom, ih, List.append_assoc]
  simpa [tape] using aux [] x

open Finset

theorem tape_length {M : ℕ} (w : List Bool) (E : Finset (ZMod M)) (x : List Bool) :
    (tape w E x).length = x.length := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton x c ih => simp [tape_append, ih]

theorem tape_get {M : ℕ} (w : List Bool) (E : Finset (ZMod M)) (x : List Bool) (j : ℕ)
    (hj : j < x.length) : (tape w E x)[j]'(by rwa [tape_length]) = report w E (x.take (j + 1)) := by
  induction x using List.reverseRecOn generalizing j with
  | nil => simp at hj
  | append_singleton x c ih =>
    simp only [tape_append]
    by_cases earlier : j < x.length
    · rw [List.getElem_append_left (by rwa [tape_length]), ih j earlier,
        List.take_append_of_le_length (by omega : j + 1 ≤ x.length)]
    · have eq : j = x.length := by
        simp at hj; omega
      subst j
      rw [List.getElem_append_right (by rw [tape_length]), List.take_of_length_le (by simp)]
      simp [tape_length]

/-- At each positive raw time the binary reader emits precisely the retained
timestamped descriptor. This statement also fixes the tick convention. -/
theorem tape_emits {q p : ℕ} (coprime : q.Coprime p) (D : Finset (Descriptor q p)) (w x : List Bool)
    (j : ℕ) (hj : j < x.length) :
    ((tape w (calendar coprime D) x)[j]'(by rwa [tape_length])).map (realDescriptor coprime) =
      if j + 1 ∈ ends w x ∧ (tag q (j + 1), ((j + 1 : ℕ) : ZMod p)) ∈ D then
        some (tag q (j + 1), ((j + 1 : ℕ) : ZMod p))
      else none := by
  classical
  rw [tape_get _ _ _ _ hj]
  have lt : j + 1 ≤ x.length := by omega
  unfold report
  simp only [List.length_take, Nat.min_eq_left lt, mem_calendar, end_iff, lt, true_and, tag,
    Nat.succ_ne_zero, ↓reduceIte]
  split <;> simp [realDescriptor]

end SeparatingWords
