module

public import Mathlib.Tactic

@[expose] public section

namespace SeparatingWords

open Finset
variable {G : Type*}

/-- Index the piece containing position j by the number of cuts before j.
At two positions in the same piece, the displacement is equal. -/
private theorem displacement_eq (offset : ℕ → G) (cuts : Finset ℕ) {a b : ℕ} (le : a ≤ b)
    (step : ∀ i, i < b → i ∉ cuts → offset i = offset (i + 1))
    (same : (cuts.filter (· < a)).card = (cuts.filter (· < b)).card) : offset a = offset b := by
  have sub : cuts.filter (· < a) ⊆ cuts.filter (· < b) := fun _ h =>
    mem_filter.mpr ⟨(mem_filter.mp h).1, lt_of_lt_of_le (mem_filter.mp h).2 le⟩
  have eq := eq_of_subset_of_card_le sub same.ge
  induction b, le using Nat.le_induction with
  | base => rfl
  | succ b hb
    ih =>
    have no : b ∉ cuts := by
      intro hc
      have hh : b ∈ cuts.filter (· < b + 1) := mem_filter.mpr ⟨hc, by omega⟩
      rw [← eq] at hh
      have := (mem_filter.mp hh).2
      omega
    have e : cuts.filter (· < b + 1) = cuts.filter (· < b) := by
      ext k
      simp only [mem_filter]
      constructor
      · rintro ⟨hk, hlt⟩
        exact
          ⟨hk, by
            have : k ≠ b := fun he => no (he ▸ hk); omega⟩
      · rintro ⟨hk, hlt⟩
        exact ⟨hk, by omega⟩
    exact
      (ih (fun i hi => step i (by omega)) (by rwa [e] at same) (by rwa [e] at sub)
            (by rwa [e] at eq)).trans
        (step b (by omega) no)

/-- Each realized phase can occur at most once per piece. A cut set may
include redundant cuts, such as a changed raw gap that agrees modulo p. -/
theorem phase_multiplicity_on [AddCommGroup G] [DecidableEq G] (ref actual : ℕ → G) (m : ℕ)
    (cuts S : Finset ℕ) (sub : S ⊆ range m) (hRef : Set.InjOn ref (↑S : Set ℕ))
    (step : ∀ i, i + 1 < m → i ∉ cuts → actual (i + 1) - ref (i + 1) = actual i - ref i) (v : G) :
    (S.filter (fun i => actual i = v)).card ≤ cuts.card + 1 := by
  let piece (i : ℕ) := (cuts.filter (· < i)).card
  let hits := S.filter (fun i => actual i = v)
  have inj : Set.InjOn piece (↑hits : Set ℕ) := by
    intro i hi j hj eq
    have im : i < m := mem_range.mp (sub (mem_filter.mp hi).1)
    have jm : j < m := mem_range.mp (sub (mem_filter.mp hj).1)
    have same : actual i - ref i = actual j - ref j := by
      rcases le_total i j with h | h
      · exact displacement_eq _ cuts h (fun k hk hc => (step k (by omega) hc).symm) eq
      · exact (displacement_eq _ cuts h (fun k hk hc => (step k (by omega) hc).symm) eq.symm).symm
    obtain ⟨hi, ei⟩ := mem_filter.mp hi
    obtain ⟨hj, ej⟩ := mem_filter.mp hj
    rw [ei, ej] at same
    exact hRef hi hj (by simpa using same)
  calc
    _ = (hits.image piece).card := (card_image_of_injOn inj).symm
    _ ≤ (range (cuts.card + 1)).card :=
      card_le_card
        (by
          intro k hk
          obtain ⟨i, _, rfl⟩ := mem_image.mp hk
          exact mem_range.mpr (Nat.lt_succ_of_le (card_filter_le ..)))
    _ = _ := card_range _

end SeparatingWords
