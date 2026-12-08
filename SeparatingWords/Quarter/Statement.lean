module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Computability.DFA

@[expose] public section

/-!
# The quarter-power bound for separating binary words

Given two different binary words of the same length, we can build a small
deterministic finite automaton (DFA) that accepts exactly one of them.
The automaton may depend on both words. The constant in the bound is universal.

This file states the result using only Mathlib. The full development proves
it as `SeparatingWords.quarter_power_separator_bound`.
-/

namespace SeparatingWords

/-- A word is a list of bits, with `false` for 0 and `true` for 1. -/
abbrev BinaryWord :=
  List Bool

/-- A complete binary DFA with exactly `s` states, numbered from 0 to `s - 1`.
Mathlib's `DFA` supplies three fields.

* `start  : Fin s` is the initial state.
* `step   : Fin s → Bool → Fin s` gives a next state for every state and bit.
* `accept : Set (Fin s)` is the set of accepting states. -/
abbrev BinaryDFA (s : ℕ) :=
  DFA Bool (Fin s)

/-- Read the bits from left to right, starting at `M.start` and applying
`M.step` once per bit. Accept if the final state belongs to `M.accept`. -/
def BinaryDFA.Accepts {s : ℕ} (M : BinaryDFA s) (word : BinaryWord) : Prop :=
  word.foldl M.step M.start ∈ M.accept

/-- Either the automaton accepts only `x` of the pair, or it accepts only `y`. -/
def BinaryDFA.Separates {s : ℕ} (M : BinaryDFA s) (x y : BinaryWord) : Prop :=
  (M.Accepts x ∧ ¬M.Accepts y) ∨ (M.Accepts y ∧ ¬M.Accepts x)

/-- One constant `C > 0` works for every length `n` and every distinct pair
`x, y` of that length. The state budget is C · n^(1/4) · (ln(2n + 2))^8,
where `Real.log` is the natural logarithm. -/
def QuarterPowerSeparatorBound : Prop :=
  ∃ C : ℝ,
    0 < C ∧
      ∀ (n : ℕ) (x y : BinaryWord),
        x.length = n →
          y.length = n →
          x ≠ y →
          ∃ (s : ℕ) (M : BinaryDFA s),
            (s : ℝ) ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) * (Real.log (2 * (n : ℝ) + 2)) ^ 8 ∧ M.Separates x y

end SeparatingWords
