module

public import SeparatingWords.ProfileWords

@[expose] public section

namespace SeparatingWords

open Finset

def realDescriptor {q p : ℕ} (h : q.Coprime p) (e : ZMod (q * p)) : Descriptor q p :=
  let pair := ZMod.chineseRemainder h e
  (some pair.1, pair.2)

theorem realDescriptor_injective {q p : ℕ} (h : q.Coprime p) :
    Function.Injective (realDescriptor h) := by
  intro a b eq
  apply (ZMod.chineseRemainder h).injective
  apply Prod.ext
  · exact Option.some.inj (congrArg Prod.fst eq)
  · exact congrArg (fun z : Descriptor q p => z.2) eq

@[simp]
theorem realDescriptor_time {q p : ℕ} (h : q.Coprime p) (t : ℕ) :
    realDescriptor h t = (some (t : ZMod q), (t : ZMod p)) := by simp [realDescriptor]

noncomputable def calendar {q p : ℕ} (h : q.Coprime p) (D : Finset (Descriptor q p)) :=
  D.preimage (realDescriptor h) (realDescriptor_injective h).injOn

@[simp]
theorem mem_calendar {q p : ℕ} (h : q.Coprime p) (D : Finset (Descriptor q p)) (t : ℕ) :
    (t : ZMod (q * p)) ∈ calendar h D ↔ (some (t : ZMod q), (t : ZMod p)) ∈ D := by simp [calendar]

theorem calendar_card {q p : ℕ} (h : q.Coprime p) (D : Finset (Descriptor q p)) :
    (calendar h D).card ≤ D.card :=
  card_le_card_of_injOn _ (fun _ hx => mem_preimage.mp hx) (realDescriptor_injective h).injOn

end SeparatingWords
