module

public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic

@[expose] public section

/-! Complete the legal progress edges for each descriptor to a permutation of stages. -/

namespace SeparatingWords.Quarter

open Finset

/-- Slot numbers start at one. Only the launch and internal edges are prescribed. -/
def Edge {α} (s : ℕ) (slot : ℕ → α) (guard : ℕ → Set α) (c : α) (i j : Fin (s + 1)) : Prop :=
  (j.val = i.val ∧ 0 < i.val ∧ i.val < s ∧ c ∉ guard i.val) ∨
    (j.val = i.val + 1 ∧ i.val < s ∧ c = slot j.val)

/-- Both neighboring slots belong to each internal gap's forbidden set. -/
theorem complete_edges {α} (s : ℕ) (slot : ℕ → α) (guard : ℕ → Set α)
    (sides : ∀ i, 0 < i → i < s → slot i ∈ guard i ∧ slot (i + 1) ∈ guard i) (c : α) :
    ∃ π : Equiv.Perm (Fin (s + 1)), ∀ i j, Edge s slot guard c i j → π i = j := by
  let E := { ij : Fin (s + 1) × Fin (s + 1) // Edge s slot guard c ij.1 ij.2 }
  let src (e : E) := e.val.1
  let dst (e : E) := e.val.2
  have source : Function.Injective src := by
    rintro ⟨⟨i, j⟩, h⟩ ⟨⟨i', k⟩, h'⟩ eq
    change i = i' at eq
    subst i'
    suffices j = k by
      subst k; rfl
    apply Fin.ext
    rcases h with ⟨hj, hp, hl, hc⟩ | ⟨hj, hl, rfl⟩ <;>
      rcases h' with ⟨hk, hp', hl', hc'⟩ | ⟨hk, hl', hc'⟩
    · dsimp at hj hk; omega
    · exact False.elim (hc (hc' ▸ hk ▸ (sides i hp hl).2))
    · exact False.elim (hc' (hj ▸ (sides i hp' hl').2))
    · dsimp at hj hk; omega
  have target : Function.Injective dst := by
    rintro ⟨⟨i, j⟩, h⟩ ⟨⟨k, j'⟩, h'⟩ eq
    change j = j' at eq
    subst j'
    suffices i = k by
      subst k; rfl
    apply Fin.ext
    rcases h with ⟨hj, hp, hl, hc⟩ | ⟨hj, hl, hc⟩ <;>
      rcases h' with ⟨hk, hp', hl', hc'⟩ | ⟨hk, hl', hc'⟩
    · dsimp at hj hk; omega
    · exact
        False.elim
          (hc
            (by
              rw [hc', hj]; exact (sides i hp hl).1))
    · exact
        False.elim
          (hc'
            (by
              rw [hc, hk]; exact (sides k hp' hl').1))
    · dsimp at hj hk; omega
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair src dst source target
  exact ⟨π, fun i j h => hπ ⟨(i, j), h⟩⟩

end SeparatingWords.Quarter
