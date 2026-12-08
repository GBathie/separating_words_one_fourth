module

public import SeparatingWords.Occurrence
public import SeparatingWords.Slices

@[expose] public section

namespace SeparatingWords

open Finset
variable {α : Type*} [DecidableEq α] [Inhabited α]

/-- Positions address the original report stream. Both endpoints must
carry a retained anchor, so erased letters cannot create multiple lifts. -/
def spans (s : List (Timed α)) (base : Finset α) : Finset (ℕ × ℕ) :=
  (range s.length ×ˢ range s.length).filter
    (fun k =>
      k.1 ≤ k.2 ∧ letterAt (s.map Prod.snd) k.1 ∈ base ∧ letterAt (s.map Prod.snd) k.2 ∈ base)

theorem mem_spans {s : List (Timed α)} {base : Finset α} {i j : ℕ} :
    (i, j) ∈ spans s base ↔
      i < s.length ∧
        j < s.length ∧
        i ≤ j ∧ letterAt (s.map Prod.snd) i ∈ base ∧ letterAt (s.map Prod.snd) j ∈ base := by
  simp [spans, and_assoc]

private theorem kept_rank {D : Finset α} {s : List (Timed α)} {i : ℕ} (hi : i < s.length)
    (hd : letterAt (s.map Prod.snd) i ∈ D) :
    indexRank D s i < (retain D s).length ∧
      letterAt ((retain D s).map Prod.snd) (indexRank D s i) = letterAt (s.map Prod.snd) i := by
  have l : i < (s.map Prod.snd).length := by simpa using hi
  rw [letterAt_eq l] at hd
  obtain ⟨len, val⟩ := rank_kept D (s.map Prod.snd) i l hd
  have hl : indexRank D s i < (retain D s).length := by simpa [indexRank, ← retain_labels] using len
  refine ⟨hl, ?_⟩
  rw [retain_labels]
  unfold indexRank
  rw [letterAt_eq len, letterAt_eq l]
  exact val

private theorem index_strict {D : Finset α} {s : List (Timed α)} {i j : ℕ} (hi : i < s.length)
    (hd : letterAt (s.map Prod.snd) i ∈ D) (lt : i < j) : indexRank D s i < indexRank D s j := by
  have l : i < (s.map Prod.snd).length := by simpa using hi
  exact rank_strict D _ l (by rwa [← letterAt_eq l]) lt

private theorem index_onto {D : Finset α} {s : List (Timed α)} {i : ℕ}
    (hi : i < (retain D s).length) :
    ∃ j, j < s.length ∧ letterAt (s.map Prod.snd) j ∈ D ∧ indexRank D s j = i := by
  have l : i < (project D (s.map Prod.snd)).length := by rwa [← retain_labels, List.length_map]
  obtain ⟨j, hj, keep, e⟩ := rank_onto D (s.map Prod.snd) i l
  exact ⟨j, by simpa using hj, by rwa [letterAt_eq hj], e⟩

/-- Bijection of anchored raw intervals with anchored intervals of the
filtered stream. The predicate can inspect every retained timestamp. -/
theorem projected_span_count (s : List (Timed α)) (base D : Finset α) (inc : base ⊆ D)
    (P : List (Timed α) → Prop) [DecidablePred P] :
    ((spans s base).filter (fun k => P (retain D (segment s k.1 k.2)))).card =
      ((spans (retain D s) base).filter (fun k => P (segment (retain D s) k.1 k.2))).card := by
  let f (z : ℕ × ℕ) := (indexRank D s z.1, indexRank D s z.2)
  apply card_bij (fun z _ => f z)
  · rintro ⟨i, j⟩ hh
    obtain ⟨inS, pass⟩ := mem_filter.mp hh
    obtain ⟨hi, hj, le, bi, bj⟩ := mem_spans.mp inS
    obtain ⟨vi, ei⟩ := kept_rank hi (inc bi)
    obtain ⟨vj, ej⟩ := kept_rank hj (inc bj)
    have order : indexRank D s i ≤ indexRank D s j := by
      rcases le.eq_or_lt with rfl | l
      · exact le_rfl
      · exact (index_strict hi (inc bi) l).le
    refine mem_filter.mpr ⟨mem_spans.mpr ⟨vi, vj, order, ei ▸ bi, ej ▸ bj⟩, ?_⟩
    rwa [←
      retain_segment D s i j le hj
        (by
          have l : j < (s.map Prod.snd).length := by simpa using hj
          simpa only [letterAt_eq l, List.getElem_map] using inc bj)]
  · rintro ⟨i, j⟩ h₁ ⟨u, v⟩ h₂ e
    obtain ⟨hi, hj, _, bi, bj⟩ := mem_spans.mp (mem_filter.mp h₁).1
    obtain ⟨hu, hv, _, bu, bv⟩ := mem_spans.mp (mem_filter.mp h₂).1
    have eq (a b) (ha : a < s.length) (hb : b < s.length) (ca : letterAt (s.map Prod.snd) a ∈ base)
      (cb : letterAt (s.map Prod.snd) b ∈ base) (e : indexRank D s a = indexRank D s b) :
      a = b := by
      rcases lt_trichotomy a b with l | h | l
      · exact (ne_of_lt (index_strict ha (inc ca) l) e).elim
      · exact h
      · exact (ne_of_lt (index_strict hb (inc cb) l) e.symm).elim
    exact
      Prod.ext (eq _ _ hi hu bi bu (congrArg Prod.fst e)) (eq _ _ hj hv bj bv (congrArg Prod.snd e))
  · rintro ⟨u, v⟩ hh
    obtain ⟨inS, pass⟩ := mem_filter.mp hh
    obtain ⟨hu, hv, uv, bu, bv⟩ := mem_spans.mp inS
    obtain ⟨i, hi, ci, ei⟩ := index_onto hu
    obtain ⟨j, hj, cj, ej⟩ := index_onto hv
    have ij : i ≤ j := by
      by_contra! h
      have := index_strict hj cj h
      omega
    obtain ⟨_, li⟩ := kept_rank hi ci
    obtain ⟨_, lj⟩ := kept_rank hj cj
    rw [ei] at li
    rw [ej] at lj
    refine
      ⟨(i, j), mem_filter.mpr ⟨mem_spans.mpr ⟨hi, hj, ij, li ▸ bu, lj ▸ bv⟩, ?_⟩, Prod.ext ei ej⟩
    change P (retain D (segment s i j))
    rw [retain_segment D s i j ij hj
        (by
          have l : j < (s.map Prod.snd).length := by simpa using hj
          simpa only [letterAt_eq l, List.getElem_map] using cj),
      ei, ej]
    exact pass

end SeparatingWords
