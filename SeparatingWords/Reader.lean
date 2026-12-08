module

public import Mathlib.Computability.DFA
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

public section

/-! A clocked literal reader. Its state stores a clock residue alone, or a
nonempty proper prefix length together with its scheduled end residue. -/

namespace SeparatingWords

open Finset
variable {α : Type*} {M : ℕ}

private def eligible (w : List α) (E : Finset (ZMod M)) (x : List α) (j : ℕ) : Prop :=
  w.take j <:+ x ∧ ((x.length : ZMod M) + ((w.length - j : ℕ) : ZMod M)) ∈ E

private noncomputable def candidates (w : List α) (E : Finset (ZMod M)) (x : List α) :
    Finset ℕ := by classical exact (range w.length).filter (eligible w E x)

private noncomputable def longest (w : List α) (E : Finset (ZMod M)) (x : List α) :=
  (candidates w E x).sup id

private theorem mem_candidates (w : List α) (E : Finset (ZMod M)) (x : List α) (j : ℕ) :
    j ∈ candidates w E x ↔ j < w.length ∧ eligible w E x j := by classical simp [candidates]

private theorem longest_mem {w : List α} {E : Finset (ZMod M)} {x : List α}
    (h : longest w E x ≠ 0) : longest w E x ∈ candidates w E x := by
  classical
  have hn : (candidates w E x).Nonempty := by
    by_contra! h'
    simp [longest, h'] at h
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup (s := candidates w E x) hn id
  change (candidates w E x).sup id ∈ _
  rw [he]
  exact hj

abbrev ReaderState (M m : ℕ) (E : Finset (ZMod M)) :=
  ZMod M ⊕ Fin (m - 1) × E

noncomputable def readerState (w : List α) (E : Finset (ZMod M)) (x : List α) :
    ReaderState M w.length E := by
  classical
  by_cases h : longest w E x = 0
  · exact .inl x.length
  · have hh := (mem_candidates ..).mp (longest_mem h)
    exact .inr (⟨longest w E x - 1, by omega⟩, ⟨_, hh.2.2⟩)

private def decodeLen {m : ℕ} {E : Finset (ZMod M)} : ReaderState M m E → ℕ
  | .inl _ => 0
  | .inr (j, _) => j.val + 1

private def decodePhase {m : ℕ} {E : Finset (ZMod M)} : ReaderState M m E → ZMod M
  | .inl t => t
  | .inr (j, e) => e.val - ((m - (j.val + 1) : ℕ) : ZMod M)

private theorem decode_len (w : List α) (E : Finset (ZMod M)) (x : List α) :
    decodeLen (readerState w E x) = longest w E x := by
  classical
  by_cases h : longest w E x = 0 <;> simp [readerState, h, decodeLen]
  omega

private theorem decode_phase (w : List α) (E : Finset (ZMod M)) (x : List α) :
    decodePhase (readerState w E x) = (x.length : ZMod M) := by
  classical
  by_cases h : longest w E x = 0
  · simp [readerState, h, decodePhase]
  · simp [readerState, h, decodePhase, show longest w E x - 1 + 1 = longest w E x by omega]

private theorem same_eligible {w : List α} {E : Finset (ZMod M)} {x y : List α}
    (state : readerState w E x = readerState w E y) {j : ℕ} (hj : j < w.length) :
    eligible w E x j ↔ eligible w E y j := by
  have phase := congrArg decodePhase state
  simp only [decode_phase] at phase
  have len := congrArg decodeLen state
  simp only [decode_len] at len
  have oneWay (a b : List α) (e : longest w E a = longest w E b)
    (ph : (a.length : ZMod M) = b.length) (h : eligible w E a j) : eligible w E b j := by
    refine ⟨?_, ph ▸ h.2⟩
    by_cases zero : j = 0
    · simp [zero]
    have jm := (mem_candidates ..).mpr ⟨hj, h⟩
    have le : j ≤ longest w E a := Finset.le_sup (f := id) jm
    have na : longest w E a ≠ 0 := by omega
    have nb : longest w E b ≠ 0 := e ▸ na
    have ha := ((mem_candidates ..).mp (longest_mem na)).2.1
    have hb := ((mem_candidates ..).mp (longest_mem nb)).2.1
    have sub :=
      List.suffix_of_suffix_length_le h.1 ha
        (by
          simp only [List.length_take]; exact min_le_min_right _ le)
    exact (e ▸ sub).trans hb
  exact ⟨oneWay _ _ len phase, oneWay _ _ len.symm phase.symm⟩

private theorem eligible_succ (w x : List α) (E : Finset (ZMod M)) (c : α) (j : ℕ)
    (hj : j < w.length) : eligible w E (x ++ [c]) (j + 1) ↔ eligible w E x j ∧ w[j] = c := by
  unfold eligible
  rw [List.take_succ_eq_append_getElem hj,
    List.suffix_append_inj_of_length_eq (s₁ := [w[j]]) (s₂ := [c]) rfl]
  have h : w.length - j = 1 + (w.length - (j + 1)) := by omega
  rw [h, Nat.cast_add, List.length_append]
  simp only [List.length_singleton, Nat.cast_add, Nat.cast_one, List.cons.injEq, and_true]
  rw [add_assoc]
  tauto

/-- Equal reader states before a bit imply equal states after that bit. -/
theorem reader_right_congr {w : List α} {E : Finset (ZMod M)} {x y : List α}
    (state : readerState w E x = readerState w E y) (c : α) :
    readerState w E (x ++ [c]) = readerState w E (y ++ [c]) := by
  classical
  have ph := congrArg decodePhase state
  simp only [decode_phase] at ph
  have ph' : ((x ++ [c]).length : ZMod M) = (y ++ [c]).length := by simp [ph]
  have cand : candidates w E (x ++ [c]) = candidates w E (y ++ [c]) := by
    ext j
    rw [mem_candidates, mem_candidates]
    apply and_congr_right
    intro hj
    cases j with
    | zero => simp [eligible, ph]
    | succ j =>
      have lt : j < w.length := by omega
      simp only [eligible_succ _ _ _ _ _ lt, same_eligible state lt]
  have eqLen : longest w E (x ++ [c]) = longest w E (y ++ [c]) := congrArg (·.sup id) cand
  by_cases h : longest w E (y ++ [c]) = 0 <;> simp [readerState, eqLen, h, ph]

/-- The state before a bit also determines whether a scheduled full match
ends on that bit (and the end phase is determined by the state). -/
theorem reader_output_congr {w : List α} {E : Finset (ZMod M)} {x y : List α} (hw : w ≠ [])
    (state : readerState w E x = readerState w E y) (c : α) :
    (w <:+ x ++ [c] ∧ ((x ++ [c]).length : ZMod M) ∈ E) ↔
      (w <:+ y ++ [c] ∧ ((y ++ [c]).length : ZMod M) ∈ E) := by
  have h : w.length - 1 < w.length := by
    have := List.length_pos_iff.mpr hw; omega
  have eqn : w.length = w.length - 1 + 1 := by omega
  have rep (z : List α) : (w <:+ z ∧ (z.length : ZMod M) ∈ E) ↔ eligible w E z w.length := by
    simp [eligible]
  rw [rep, rep]
  rw [eqn]
  rw [eligible_succ _ _ _ _ _ h, eligible_succ _ _ _ _ _ h, same_eligible state h]

theorem reader_card [NeZero M] (m : ℕ) (E : Finset (ZMod M)) :
    Fintype.card (ReaderState M m E) = M + (m - 1) * E.card := by simp [ReaderState, ZMod.card]

/-- A semantic summary stable under appending one letter gives a complete
DFA. The transition at an unreachable state uses the empty history. -/
theorem dfa_of_summary {σ : Type*} (summary : List α → σ)
    (step_congr : ∀ x y, summary x = summary y → ∀ c, summary (x ++ [c]) = summary (y ++ [c]))
    (accept : Set σ) : ∃ d : DFA α σ, d.accept = accept ∧ ∀ x, d.eval x = summary x := by
  classical
  let rep (s : σ) : List α := if h : ∃ x, summary x = s then h.choose else []
  have ok (x : List α) : summary (rep (summary x)) = summary x := by
    have h : ∃ y, summary y = summary x := ⟨x, rfl⟩
    simpa [rep, h] using h.choose_spec
  let d : DFA α σ := ⟨fun s c => summary (rep s ++ [c]), summary [], accept⟩
  refine ⟨d, rfl, fun x => ?_⟩
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton x c ih =>
    rw [DFA.eval_append_singleton, ih]
    exact step_congr _ _ (ok x) c

@[expose]
noncomputable def report (w : List α) (E : Finset (ZMod M)) (x : List α) : Option (ZMod M) := by
  classical exact if w <:+ x ∧ (x.length : ZMod M) ∈ E then some x.length else none

/-- Compose the clocked reader with a finite register that updates on each
raw input bit, receiving the optional scheduled report. -/
theorem dfa_of_registers {σ : Type*} (w : List α) (hw : w ≠ []) (E : Finset (ZMod M))
    (reg : List α → σ) (step : σ → α → Option (ZMod M) → σ)
    (update : ∀ x c, reg (x ++ [c]) = step (reg x) c (report w E (x ++ [c]))) (x y : List α)
    (diff : reg x ≠ reg y) :
    ∃ d : DFA α (ReaderState M w.length E × σ), x ∈ d.accepts ∧ y ∉ d.accepts := by
  classical
  let f (z : List α) := (readerState w E z, reg z)
  have congruent (a b : List α) (eq : f a = f b) (c : α) : f (a ++ [c]) = f (b ++ [c]) := by
    have r := congrArg Prod.fst eq
    have v := congrArg Prod.snd eq
    change readerState w E a = readerState w E b at r
    change reg a = reg b at v
    apply Prod.ext (reader_right_congr r c)
    change reg _ = reg _
    rw [update, update, v]
    congr 1
    have out := reader_output_congr hw r c
    have ph := congrArg decodePhase r
    simp only [decode_phase] at ph
    unfold report
    split_ifs with h h' h'
    · simp [ph]
    · exact False.elim (h' (out.mp h))
    · exact False.elim (h (out.mpr h'))
    · rfl
  obtain ⟨d, hd, he⟩ := dfa_of_summary f congruent {s | s.2 = reg x}
  refine ⟨d, ?_, ?_⟩
  · change d.eval x ∈ d.accept
    rw [he, hd]
    rfl
  · change d.eval y ∉ d.accept
    rw [he, hd]
    exact Ne.symm diff

end SeparatingWords
