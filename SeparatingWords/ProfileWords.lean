module

public import Mathlib.Data.Fintype.Fin
public import SeparatingWords.Reports

@[expose] public section

namespace SeparatingWords

open Finset

abbrev Descriptor (q p : ℕ) :=
  Option (ZMod q) × ZMod p

def descriptors (q p : ℕ) (time : ℕ → ℕ) (m : ℕ) : List (Descriptor q p) :=
  List.ofFn (fun j : Fin m => (tag q (time j), (time j : ZMod p)))

/-- The selected profile is a literal descriptor word. Equality tests the
original report labels as well as all phases, including the sentinel. -/
theorem descriptor_match (q p m : ℕ) (Q : ℕ → Option (ZMod q)) (v : Fin m → ZMod p) (time : ℕ → ℕ) :
    descriptors q p time m = List.ofFn (fun j : Fin m => (Q j, v j)) ↔
      (∀ j < m, tag q (time j) = Q j) ∧ (fun j : Fin m => (time j : ZMod p)) = v := by
  rw [descriptors, List.ofFn_inj]
  constructor
  · intro e
    exact
      ⟨fun j hj => congrArg Prod.fst (congrFun e ⟨j, hj⟩),
        funext (fun j => congrArg Prod.snd (congrFun e j))⟩
  · rintro ⟨label, phase⟩
    exact funext (fun j => Prod.ext (label j j.isLt) (congrFun phase j))

end SeparatingWords
