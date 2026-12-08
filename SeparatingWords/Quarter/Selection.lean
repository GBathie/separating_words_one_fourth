module

public import SeparatingWords.Quarter.Addresses
public import SeparatingWords.Quarter.Trace
public import SeparatingWords.Sparse

@[expose] public section

namespace SeparatingWords.Quarter

open Finset Classical
variable {α I : Type*} [DecidableEq α] [Inhabited α]

/-- Sparse selection with the test indices constrained to the original family. -/
theorem select_tests {J : Type*} [DecidableEq J] (s : Finset I) (w : I → ℤ) (all : Finset J)
    (test : I → J → Prop) (nz : ∑ i ∈ s.filter (fun i => ∀ j ∈ all, test i j), w i ≠ 0) :
    ∃ B ⊆ all, 2 ^ B.card ≤ s.card ∧ ∑ i ∈ s.filter (fun i => ∀ j ∈ B, test i j), w i ≠ 0 := by
  let mask i := all.filter (test i)
  have cond (J' : Finset J) (sub : J' ⊆ all) (i : I) : J' ⊆ mask i ↔ ∀ j ∈ J', test i j :=
    ⟨fun h j hj => (mem_filter.mp (h hj)).2, fun h j hj => mem_filter.mpr ⟨sub hj, h j hj⟩⟩
  have full : ∑ i ∈ s, (if all ⊆ mask i then w i else 0) ≠ 0 := by
    simpa only [cond all Subset.rfl, sum_filter] using nz
  obtain ⟨B, small, disc⟩ := sparse_tests s w mask all full
  have sub : B ⊆ all := by
    by_contra ne
    exact
      disc (sum_eq_zero (fun i _ => ite_eq_right (fun inc => ne (inc.trans (filter_subset ..)))))
  exact ⟨B, sub, small, by simpa only [cond B sub, sum_filter] using disc⟩

def Cheap (q : Probe α) (V : List α) (r d : ℕ) :=
  q.depth ≤ d ∧ q.mass (q.run V) ≤ r * d

theorem word_tests [DecidableEq I] (s : Finset I) (word : I → List α) (w : I → ℤ) (V : List α)
    (r : ℕ) (split : Splittable V r) (disc : ∑ i ∈ s.filter (fun i => word i = V), w i ≠ 0) :
    ∃ B : Finset (Probe α),
      2 ^ B.card ≤ s.card ∧
        (∀ q ∈ B, Cheap q V r (3 * (V.length.log2 + 1) + 1)) ∧
        ∑ i ∈ s.filter (fun i => ∀ q ∈ B, q.run (word i) = q.run V), w i ≠ 0 := by
  let bad := s.filter (fun i => word i ≠ V)
  have wit (i : I) (hi : i ∈ bad) := small_probe split (word i) (Ne.symm (mem_filter.mp hi).2)
  let pick i := if h : i ∈ bad then (wit i h).choose else Probe.count default
  have spec i (hi : i ∈ bad) :
    Cheap (pick i) V r (3 * (V.length.log2 + 1) + 1) ∧ (pick i).run V ≠ (pick i).run (word i) := by
    rw [show pick i = (wit i hi).choose from dite_eq_left hi]
    simpa [Cheap, and_assoc] using (wit i hi).choose_spec
  let all := bad.image pick
  have eq :
    s.filter (fun i => ∀ q ∈ all, q.run (word i) = q.run V) = s.filter (fun i => word i = V) := by
    ext i
    simp only [mem_filter, and_congr_right_iff]
    intro hi
    constructor
    · intro same
      by_contra neq
      have hb : i ∈ bad := mem_filter.mpr ⟨hi, neq⟩
      exact (spec i hb).2 (same _ (mem_image_of_mem pick hb)).symm
    · intro h q _; rw [h]
  obtain ⟨B, sub, small, nz⟩ :=
    select_tests s w all (fun i q => q.run (word i) = q.run V) (eq ▸ disc)
  refine ⟨B, small, ?_, nz⟩
  intro q hq
  obtain ⟨i, hi, rfl⟩ := mem_image.mp (sub hq)
  exact (spec i hi).1

theorem named_tests (V : List α) (r : ℕ) (split : Splittable V r) (K : Finset ℕ)
    (valid : ∀ j ∈ K, j < V.length) :
    ∃ A : Finset (Probe α),
      A.card ≤ K.card ∧
        (∀ q ∈ A, Cheap q V r (3 * (V.length.log2 + 1) + 1)) ∧
        ∀ j ∈ K, ∃ u < (trace id A V).length, select A initial V u = j := by
  have existsQ j (hj : j ∈ K) :
    ∃ q : Probe α,
      Cheap q V r (3 * (V.length.log2 + 1) + 1) ∧
        q.tick (q.run (V.take j)) (letterAt V j) ≠ q.run (V.take j) := by
    have hj := valid j hj
    have e : V = V.take j ++ V[j] :: V.drop (j + 1) := by
      rw [List.getElem_cons_drop hj, List.take_append_drop]
    simpa [Cheap, and_assoc, letterAt_eq hj] using
      address_probe split (V.take j) (V.drop (j + 1)) V[j] e
  let pick j := if h : j ∈ K then (existsQ j h).choose else Probe.count default
  have spec j (hj : j ∈ K) :=
    (show
      Cheap (pick j) V r (3 * (V.length.log2 + 1) + 1) ∧
        (pick j).tick ((pick j).run (V.take j)) (letterAt V j) ≠ (pick j).run (V.take j)
      by
      rw [show pick j = (existsQ j hj).choose from dite_eq_left hj]
      exact (existsQ j hj).choose_spec)
  let A := K.image pick
  refine ⟨A, card_image_le, ?_, ?_⟩
  · intro q hq
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hq
    exact (spec j hj).1
  · intro j hj
    apply select_changed A initial V j (valid j hj)
    simp only [changed, decide_eq_true_eq]
    refine ⟨pick j, mem_image_of_mem pick hj, ?_⟩
    simpa [next, fold_history, Probe.run, initial, letterAt_eq (valid j hj)] using (spec j hj).2

end SeparatingWords.Quarter
