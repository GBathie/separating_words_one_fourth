module

public import SeparatingWords.Occurrence
public import SeparatingWords.Quarter.Trace

@[expose] public section

namespace SeparatingWords.Quarter

open Finset Classical
variable {α : Type*} [DecidableEq α]

theorem trace_length_le {β : Type*} (lab : β → α) (S : Finset (Probe α)) (s : History α)
    (w : List β) : (traceFrom lab S s w).length ≤ w.length := by
  induction w generalizing s with
  | nil => rfl
  | cons c w ih =>
    cases h : changed S s (lab c) <;> simp [traceFrom, h] <;> have := ih (next s (lab c)) <;> omega

theorem strict_word (S : Finset (Probe α)) (s : History α) (w : List α)
    (fixed : traceFrom id S s w = w) (j : ℕ) (hj : j < w.length) :
    changed S ((w.take j).foldl next s) w[j] := by
  induction w generalizing s j with
  | nil => simp at hj
  | cons c w ih =>
    cases h : changed S s c
    · have eq : traceFrom id S (next s c) w = c :: w := by simpa [traceFrom, h] using fixed
      have := trace_length_le id S (next s c) w
      simp [eq] at this
    · cases j with
      | zero => exact h
      | succ j =>
        apply ih
        · simpa [traceFrom, h] using fixed

def history (U : List α) (j : ℕ) :=
  (U.take j).foldl next initial

theorem history_succ [Inhabited α] (U : List α) (j : ℕ) (hj : j < U.length) :
    history U (j + 1) = next (history U j) (letterAt U j) := by
  simp only [history, List.take_succ_eq_append_getElem hj, List.foldl_append, List.foldl_cons,
    List.foldl_nil, letterAt_eq hj]

theorem guard_sides [Inhabited α] (S : Finset (Probe α)) (U : List α) (fixed : trace id S U = U)
    (i : ℕ) (hi : 0 < i) (lt : i < U.length) :
    changed S (history U i) (letterAt U (i - 1)) ∧ changed S (history U i) (letterAt U i) := by
  have move j (hj : j < U.length) : changed S (history U j) (letterAt U j) := by
    rw [letterAt_eq hj]; exact strict_word S initial U fixed j hj
  refine ⟨?_, move _ lt⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  change changed S (history U (j + 1)) (letterAt U j)
  have h := move j (by omega)
  rw [history_succ U j (by omega)]
  obtain ⟨q, hq, ne⟩ :=
    (show ∃ q ∈ S, (next (history U j) (letterAt U j)) q ≠ (history U j) q by
      simpa [changed] using h)
  simp only [changed, decide_eq_true_eq]
  exact ⟨q, hq, fun e => ne (q.tick_injective _ e)⟩

noncomputable def lastStrict (S : Finset (Probe α)) (s : History α) : List α → Prop
  | [] => True
  | c :: w => (w = [] → changed S s c) ∧ lastStrict S (next s c) w

theorem lastStrict_empty (S : Finset (Probe α)) (s : History α) (w : List α)
    (empty : traceFrom id S s w = []) : lastStrict S s w ↔ w = [] := by
  induction w generalizing s with
  | nil => simp [lastStrict]
  | cons d w ih =>
    cases hd : changed S s d
    · have et : traceFrom id S (next s d) w = [] := by simpa [traceFrom, hd] using empty
      simp [lastStrict, hd, ih (next s d) et]
    · simp [traceFrom, hd] at empty

theorem lastStrict_iff (S : Finset (Probe α)) (s : History α) (w : List α)
    (nz : 0 < (traceFrom id S s w).length) :
    lastStrict S s w ↔ select S s w ((traceFrom id S s w).length - 1) = w.length - 1 := by
  induction w generalizing s with
  | nil => simp [traceFrom] at nz
  | cons c w ih =>
    let s' := next s c
    cases h : changed S s c
    · have p : 0 < (traceFrom id S s' w).length := by simpa [traceFrom, h, s'] using nz
      have nw : w ≠ [] := by
        intro e; subst w; simp [traceFrom] at p
      have len := List.length_pos_iff.mpr nw
      simp only [lastStrict, nw, false_implies, true_and, traceFrom, id_eq, h, Bool.false_eq_true,
        ite_false, select, List.length_cons, Nat.add_sub_cancel]
      change lastStrict S s' w ↔ select S s' w ((traceFrom id S s' w).length - 1) + 1 = w.length
      rw [ih s' p]; omega
    · by_cases p : 0 < (traceFrom id S s' w).length
      · have nw : w ≠ [] := by
          intro e; subst w; simp [traceFrom] at p
        have len := List.length_pos_iff.mpr nw
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
        have e := ih s' p
        simp only [hk] at e
        simp only [lastStrict, nw, false_implies, true_and, traceFrom, id_eq, h, ite_true,
          List.length_cons, Nat.add_sub_cancel]
        change lastStrict S s' w ↔ select S s (c :: w) (traceFrom id S s' w).length = w.length
        rw [hk]; simp only [select, h, ite_true]; rw [e]; dsimp [s']; omega
      · have empty : traceFrom id S s' w = [] := List.length_eq_zero_iff.mp (by omega)
        simp only [lastStrict, h, implies_true, true_and, traceFrom, id_eq, ite_true,
          show traceFrom id S (next s c) w = [] from empty, List.length_cons, List.length_nil,
          Nat.add_sub_cancel, select]
        rw [lastStrict_empty _ _ _ empty]
        simp [eq_comm]

theorem trimmed_iff (S : Finset (Probe α)) (c : α) (w : List α)
    (pos : 0 < (trace id S (c :: w)).length) :
    trimmed S (c :: w) ↔ changed S initial c ∧ lastStrict S initial (c :: w) := by
  unfold trimmed
  rw [lastStrict_iff _ _ _ pos]
  cases h : changed S initial c <;> simp [select, h, trace]

end SeparatingWords.Quarter
