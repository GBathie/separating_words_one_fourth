module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

@[expose] public section

/-! Positive Boolean marginals of a signed histogram. A point of the cube
is represented by the finite set of tests it passes. -/
namespace SeparatingWords
open Finset
variable {ι : Type*} [DecidableEq ι]

def mass (S : Finset (Finset ι)) (w : Finset ι → ℤ) (J : Finset ι) : ℤ :=
  ∑ x ∈ S, if J ⊆ x then w x else 0

private theorem mass_split (S : Finset (Finset ι)) (w : Finset ι → ℤ)
    (J : Finset ι) (i : ι) :
    mass S w J =
    mass (S.filter fun x => i ∈ x) w J + mass (S.filter fun x => i ∉ x) w J := by
  simp only [mass, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases h : i ∈ x <;> simp [h]

private theorem mass_insert (S : Finset (Finset ι)) (w : Finset ι → ℤ)
    (J : Finset ι) (i : ι) :
    mass S w (insert i J) = mass (S.filter fun x => i ∈ x) w J := by
  simp only [mass, sum_filter, insert_subset_iff]
  apply sum_congr rfl
  intro x _
  by_cases h : i ∈ x <;> simp [h]

/-- At most log₂ of the support size many positive tests suffice.
The bound is written without rounding as `2 ^ J.card ≤ S.card`. -/
theorem sparse_marginal (S : Finset (Finset ι)) (w : Finset ι → ℤ)
    (hne : S.Nonempty) (hw : ∀ x ∈ S, w x ≠ 0) :
    ∃ J : Finset ι, 2 ^ J.card ≤ S.card ∧ mass S w J ≠ 0 := by
  classical
  by_cases total : mass S w ∅ ≠ 0
  · exact ⟨∅, by simpa using card_pos.mpr hne, total⟩
  have ⟨a, ha⟩ := hne
  have diff : ∃ b ∈ S, b ≠ a := by
    by_contra! h
    have hs : S = {a} := by
      ext x
      simp only [mem_singleton]
      exact ⟨h x, fun e => e ▸ ha⟩
    exact total (by simpa [mass, hs] using hw a ha)
  obtain ⟨b, hb, hab⟩ := diff
  have split : ∃ i, (S.filter fun x => i ∈ x).Nonempty ∧
      (S.filter fun x => i ∉ x).Nonempty := by
    by_contra! bad
    apply hab
    ext i
    constructor
    · intro hi
      by_contra hn
      exact (Finset.nonempty_iff_ne_empty.mp ⟨a, mem_filter.mpr ⟨ha, hn⟩⟩) (bad i ⟨b, mem_filter.mpr ⟨hb, hi⟩⟩)
    · intro hi
      by_contra hn
      exact (Finset.nonempty_iff_ne_empty.mp ⟨b, mem_filter.mpr ⟨hb, hn⟩⟩) (bad i ⟨a, mem_filter.mpr ⟨ha, hi⟩⟩)
  obtain ⟨i, hp, hn⟩ := split
  let P := S.filter fun x => i ∈ x
  let N := S.filter fun x => i ∉ x
  have hs : P.card + N.card = S.card := card_filter_add_card_filter_not _
  have hp' : 0 < P.card := card_pos.mpr hp
  have hn' : 0 < N.card := card_pos.mpr hn
  have small : ∃ J : Finset ι, 2 * 2 ^ J.card ≤ S.card ∧
      (mass P w J ≠ 0 ∨ mass N w J ≠ 0) := by
    by_cases h : P.card ≤ N.card
    · have hlt : P.card < S.card := by omega
      obtain ⟨J, hJ, hmass⟩ := sparse_marginal P w hp
        (fun x hx => hw x (mem_filter.mp hx).1)
      exact ⟨J, by omega, Or.inl hmass⟩
    · have hlt : N.card < S.card := by omega
      obtain ⟨J, hJ, hmass⟩ := sparse_marginal N w hn
        (fun x hx => hw x (mem_filter.mp hx).1)
      exact ⟨J, by omega, Or.inr hmass⟩
  obtain ⟨J, hJ, hmass⟩ := small
  by_cases done_ : mass S w J ≠ 0
  · exact ⟨J, by omega, done_⟩
  have e : mass S w J = mass P w J + mass N w J := mass_split S w J i
  refine ⟨insert i J, ?_, ?_⟩
  · calc
      2 ^ (insert i J).card ≤ 2 ^ (J.card + 1) := by
        gcongr; exact card_insert_le _ _
      _ ≤ S.card := by simpa [pow_succ, Nat.mul_comm] using hJ
  · rw [mass_insert]
    change mass P w J ≠ 0
    omega
termination_by S.card

/-- If the sum of weights is nonzero, at least one fiber of any map has a
nonzero sum. Taking its value in the image supplies a realizing object. -/
theorem discrepant_fiber {A B : Type*} [DecidableEq B] (s : Finset A) (f : A → B)
    (w : A → ℤ) (nz : ∑ a ∈ s, w a ≠ 0) :
    ∃ b ∈ s.image f, ∑ a ∈ s.filter (fun a => f a = b), w a ≠ 0 := by
  by_contra! h
  apply nz
  rw [← sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem f ha) w]
  exact sum_eq_zero h

/-- Object-list version of the marginal lemma, with signed multiplicities.
The uniform bound uses the number of objects before histogram cancellation. -/
theorem sparse_tests {A : Type*} (s : Finset A) (w : A → ℤ) (mask : A → Finset ι)
    (full : Finset ι) (nz : ∑ a ∈ s, (if full ⊆ mask a then w a else 0) ≠ 0) :
    ∃ J : Finset ι, 2^J.card ≤ s.card ∧
      ∑ a ∈ s, (if J ⊆ mask a then w a else 0) ≠ 0 := by
  classical
  let allMasks := s.image mask
  let weight (m : Finset ι) := ∑ a ∈ s.filter (fun a => mask a = m), w a
  let H := allMasks.filter (fun m => weight m ≠ 0)
  have evaluate (J : Finset ι) :
      mass H weight J = ∑ a ∈ s, if J ⊆ mask a then w a else 0 := by
    unfold mass
    calc
      _ = ∑ m ∈ allMasks, if J ⊆ m then weight m else 0 := by
        apply sum_subset (filter_subset ..)
        intro m hm hn
        have h : weight m = 0 := by simpa [H, hm] using hn
        simp [h]
      _ = ∑ m ∈ allMasks, ∑ a ∈ s.filter (fun a => mask a = m),
            if J ⊆ mask a then w a else 0 := by
        apply sum_congr rfl
        intro m _
        by_cases test : J ⊆ m
        · rw [ite_eq_left test]
          apply sum_congr rfl
          intro a ha
          rw [(mem_filter.mp ha).2, ite_eq_left test]
        · rw [ite_eq_right test, eq_comm]
          apply sum_eq_zero
          intro a ha
          rw [(mem_filter.mp ha).2, ite_eq_right test]
      _ = _ := sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem mask ha) _
  have hn : H.Nonempty := by
    by_contra! empty
    rw [← evaluate, empty] at nz
    simp [mass] at nz
  obtain ⟨J, size, hj⟩ := sparse_marginal H weight hn (fun m hm => (mem_filter.mp hm).2)
  exact ⟨J, size.trans ((card_filter_le ..).trans card_image_le), evaluate J ▸ hj⟩

end SeparatingWords
