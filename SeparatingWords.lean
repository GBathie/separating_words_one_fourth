module

public import SeparatingWords.Quarter.Theorem

/-!
# Separating binary words with finite automata

For any two distinct binary words of length `n`, there is a complete DFA that
accepts exactly one of them using at most `C n^(1/4) (log (2n+2))^8` states.

* `SeparatingWords.Quarter.Statement` gives the definitions and theorem statement.
* `SeparatingWords.quarter_power_separator_bound` proves that statement.
* `SeparatingWords.quarter_separator_for_every_length` gives the result in
  Mathlib's DFA notation, and `SeparatingWords.one_quarter` is its asymptotic form.

The construction passes from separated report words (`Quarter.report_word`) to
a short timed trace (`Quarter.compile_streams`) and then to a complete binary
DFA (`Quarter.binary_of_trace`).

With the pinned toolchain, run `lake exe cache get` and then `lake build`.
-/
