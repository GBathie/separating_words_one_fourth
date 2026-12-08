module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic
public import SeparatingWords.Reader

@[expose] public section

namespace SeparatingWords

open Filter Real

/-- State complexity measured using arbitrary complete, finite-state DFAs. -/
def SeparatesWithin (x y : List Bool) (bound : ℝ) : Prop :=
  ∃ (s : ℕ) (d : DFA Bool (Fin s)), (s : ℝ) ≤ bound ∧ (x ∈ d.accepts ↔ y ∉ d.accepts)

theorem separates_of_dfa {σ : Type*} [Fintype σ] {x y : List Bool} (d : DFA Bool σ)
    (diff : x ∈ d.accepts ↔ y ∉ d.accepts) : SeparatesWithin x y (Fintype.card σ) := by
  let e := Fintype.equivFin σ
  let f (z : List Bool) := e (d.eval z)
  have congruent (a b : List Bool) (h : f a = f b) (c : Bool) : f (a ++ [c]) = f (b ++ [c]) := by
    have eq := e.injective h
    simp [f, d.eval_append_singleton, eq]
  obtain ⟨D, ha, he⟩ := dfa_of_summary f congruent (e.symm ⁻¹' d.accept)
  refine ⟨_, D, le_rfl, ?_⟩
  change D.eval x ∈ D.accept ↔ D.eval y ∉ D.accept
  change d.eval x ∈ d.accept ↔ d.eval y ∉ d.accept at diff
  simpa [he, ha, f] using diff

theorem SeparatesWithin.mono {x y : List Bool} {a b : ℝ} (h : SeparatesWithin x y a) (le : a ≤ b) :
    SeparatesWithin x y b := by
  obtain ⟨s, d, size, h⟩ := h
  exact ⟨s, d, size.trans le, h⟩

theorem SeparatesWithin.symm {x y : List Bool} {v : ℝ} (h : SeparatesWithin x y v) :
    SeparatesWithin y x v := by
  obtain ⟨s, d, size, diff⟩ := h
  exact ⟨s, d, size, by tauto⟩

private def positionState (i : ℕ) (w : List Bool) : Fin (i + 1) ⊕ Bool :=
  if h : i < w.length then .inr w[i] else .inl ⟨w.length, by omega⟩

/-- Direct separator for a mismatch before the end of the first marker. -/
theorem bit_separator (x y : List Bool) (i : ℕ) (hx : i < x.length) (hy : i < y.length)
    (different : x[i] ≠ y[i]) : SeparatesWithin x y (i + 3) := by
  have congruent (a b : List Bool) (h : positionState i a = positionState i b) (c : Bool) :
    positionState i (a ++ [c]) = positionState i (b ++ [c]) := by
    unfold positionState at *
    split at h <;> rename_i ha <;> split at h <;> rename_i hb
    · simp [ha.le, hb.le, List.getElem_append_left, ha, hb] at *
      exact h
    · contradiction
    · contradiction
    · have eq : a.length = b.length := by
        simpa using
          congrArg
            (fun s : Fin (i + 1) ⊕ Bool =>
              match s with
              | .inl v => v.val
              | .inr _ => 0)
            h
      by_cases end_ : i = a.length
      · simp [end_, eq]
      · simp [List.length_append, show ¬i ≤ b.length by omega, eq]
  obtain ⟨d, hd, he⟩ := dfa_of_summary (positionState i) congruent {Sum.inr x[i]}
  have sep : x ∈ d.accepts ↔ y ∉ d.accepts := by
    change d.eval x ∈ d.accept ↔ d.eval y ∉ d.accept
    simp [hd, he, positionState, hx, hy, Ne.symm different]
  exact
    (separates_of_dfa d sep).mono
      (by
        simp; linarith)

def WorstCaseBound (f : ℕ → ℝ) : Prop :=
  ∃ C : ℝ,
    0 < C ∧
      ∀ᶠ n : ℕ in atTop,
        ∀ x y : List Bool, x.length = n → y.length = n → x ≠ y → SeparatesWithin x y (C * f n)

end SeparatingWords
