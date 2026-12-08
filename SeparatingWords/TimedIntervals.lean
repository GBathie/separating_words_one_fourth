module

public import Mathlib.Data.List.Sort
public import Mathlib.Tactic

@[expose] public section

/-! Timed reports, retention by descriptor, and the gap tests used before and after compression. -/

namespace SeparatingWords

variable {α : Type*} [DecidableEq α]

def project (D : Finset α) (w : List α) :=
  w.filter (· ∈ D)

/-- Every report has one raw timestamp and one descriptor. -/
abbrev Timed (α : Type*) :=
  ℕ × α

def retain (D : Finset α) (s : List (Timed α)) :=
  s.filter (fun t => t.2 ∈ D)

theorem retain_labels (D : Finset α) (s : List (Timed α)) :
    (retain D s).map Prod.snd = project D (s.map Prod.snd) := by
  induction s with
  | nil => rfl
  | cons t s ih => by_cases h : t.2 ∈ D <;> simpa [retain, project, h] using ih

def slotTime (s : List (Timed α)) (j : ℕ) : ℤ :=
  ((s[j]?.map Prod.fst).getD 0 : ℕ)

def localTest (U : List α) (Q : ℕ → ℕ) (v : Fin (U.length - 1) → ℤ) (z : List (Timed α)) : Prop :=
  z.map Prod.snd = U ∧
    ∀ e : Fin (U.length - 1), (slotTime z (e.val + 1) - slotTime z e.val) % Q e.val = v e

def fullTest (V : List α) (q : ℕ → ℕ) (want : ℕ → ℤ) (z : List (Timed α)) : Prop :=
  z.map Prod.snd = V ∧ ∀ j < V.length - 1, (slotTime z (j + 1) - slotTime z j) % q j = want j

end SeparatingWords
