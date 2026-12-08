module

public import SeparatingWords.Slots

@[expose] public section

namespace SeparatingWords

variable {α : Type*} [DecidableEq α]

def segment (s : List α) (a b : ℕ) :=
  (s.drop a).take (b + 1 - a)

def indexRank (D : Finset α) (s : List (Timed α)) (a : ℕ) :=
  rank D (s.map Prod.snd) a

theorem retain_prefix (D : Finset α) (s : List (Timed α)) (a : ℕ) :
    (retain D s).take (indexRank D s a) = retain D (s.take a) := by
  let pre := retain D (s.take a)
  let post := retain D (s.drop a)
  have size : pre.length = indexRank D s a := by
    simp [pre, indexRank, rank, ← List.map_take, ← retain_labels]
  have eq : retain D s = pre ++ post := by simp [pre, post, retain, ← List.filter_append]
  rw [← size, eq]
  exact List.take_append_length

theorem rank_after {D : Finset α} {s : List (Timed α)} {j : ℕ} (hj : j < s.length)
    (keep : s[j].2 ∈ D) : indexRank D s (j + 1) = indexRank D s j + 1 := by
  simp only [indexRank, rank, ← List.map_take, List.take_succ_eq_append_getElem hj, List.map_append,
    List.map_singleton, project, List.filter_append, List.filter_cons, List.filter_nil, keep,
    decide_true, ↓reduceIte, List.length_append, List.length_singleton]

theorem retain_segment (D : Finset α) (s : List (Timed α)) (a b : ℕ) (ab : a ≤ b)
    (bound : b < s.length) (kept : s[b].2 ∈ D) :
    retain D (segment s a b) = segment (retain D s) (indexRank D s a) (indexRank D s b) := by
  let pre := s.take a
  let mid := segment s a b
  have split : pre ++ mid = s.take (b + 1) := by
    dsimp [pre, mid, segment]
    rw [List.take_drop, show a + (b + 1 - a) = b + 1 by omega]
    have eq := List.take_append_drop a (s.take (b + 1))
    simpa [List.take_take, Nat.min_eq_left (show a ≤ b + 1 by omega)] using eq
  have keptSplit : retain D pre ++ retain D mid = retain D (s.take (b + 1)) := by
    rw [← split]; simp [retain]
  have size : (retain D pre).length = indexRank D s a := by
    dsimp [pre, indexRank, rank]
    rw [← List.map_take, ← retain_labels, List.length_map]
  change retain D mid = ((retain D s).drop (indexRank D s a)).take _
  rw [List.take_drop]
  have le : indexRank D s a ≤ indexRank D s b + 1 := by
    have e := congrArg List.length keptSplit
    rw [List.length_append, size, ← retain_prefix] at e
    simp only [List.length_take] at e
    rw [rank_after bound kept] at e
    omega
  rw [show indexRank D s a + (indexRank D s b + 1 - indexRank D s a) = indexRank D s (b + 1) by
      rw [rank_after bound kept]; omega,
    retain_prefix, ← keptSplit, ← size, List.drop_left]

end SeparatingWords
