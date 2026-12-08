module

public import SeparatingWords.Quarter.Compiler
public import SeparatingWords.Quarter.Guard

@[expose] public section

namespace SeparatingWords.Quarter

open Finset Classical
variable {α : Type*} [DecidableEq α] [Inhabited α]

/-- At stage j the next strict event must fill slot j. The previous time is
used only for slots after the first. -/
structure Pattern (α : Type*) where
  word : List α
  modulus : ℕ → ℕ
  value : ℕ → ℤ

namespace Pattern

variable (p : Pattern α)

def gap (j : ℕ) (prev t : ℤ) :=
  j = 0 ∨ (t - prev) % p.modulus (j - 1) = p.value (j - 1)

def literal (j : ℕ) (prev : ℤ) (z : List (Timed α)) :=
  j + z.length = p.word.length ∧
    ∀ i (hi : i < z.length),
      z[i].2 = letterAt p.word (j + i) ∧
        p.gap (j + i) (if i = 0 then prev else slotTime z (i - 1)) z[i].1

omit [DecidableEq α] in
theorem literal_cons (j : ℕ) (prev : ℤ) (x : Timed α) (w : List (Timed α)) :
    p.literal j prev (x :: w) ↔
      x.2 = letterAt p.word j ∧ p.gap j prev x.1 ∧ p.literal (j + 1) x.1 w := by
  have shift i (hi : i < w.length) :
    slotTime (x :: w) i = (if i = 0 then (x.1 : ℤ) else slotTime w (i - 1)) := by
    cases i <;> simp [slotTime]
  constructor
  · rintro ⟨len, all⟩
    have fst := all 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero, ite_true] at fst
    refine
      ⟨fst.1, fst.2,
        ⟨by
          simp at len; omega, fun i hi => ?_⟩⟩
    have h := all (i + 1) (by simpa using hi)
    simpa [shift i hi, Nat.add_assoc, Nat.add_comm 1 i] using h
  · rintro ⟨a, b, len, all⟩
    refine
      ⟨by
        simp; omega, fun i hi => ?_⟩
    cases i with
    | zero => simpa using And.intro a b
    | succ i =>
      have lt : i < w.length := by simpa using hi
      simpa [shift i lt, Nat.add_assoc, Nat.add_comm 1 i] using all i lt

def residue {U : List α} (v : Fin (U.length - 1) → ℤ) (i : ℕ) :=
  if h : i < U.length - 1 then v ⟨i, h⟩ else 0

omit [DecidableEq α] in
theorem literal_zero (U : List α) (Q : ℕ → ℕ) (v : Fin (U.length - 1) → ℤ) (z : List (Timed α))
    (prev : ℤ) : (Pattern.mk U Q (residue v)).literal 0 prev z ↔ localTest U Q v z := by
  have slot i (hi : i < z.length) : slotTime z i = z[i].1 := by
    simp [slotTime, List.getElem?_eq_getElem hi]
  constructor
  · rintro ⟨l, all⟩
    change 0 + z.length = U.length at l
    have len : z.length = U.length := by omega
    constructor
    · apply List.ext_getElem (by simp [len])
      intro i _ hi
      have hh := (all i (by omega)).1
      simpa [letterAt_eq hi] using hh
    · intro e
      have h :=
        (all (e.val + 1)
            (by
              have := e.isLt; omega)).2
      have he := e.isLt
      simpa [gap, residue, he, slot _ (show e.val + 1 < z.length by omega)] using h
  · rintro ⟨word, gaps⟩
    have len : z.length = U.length := by simpa using congrArg List.length word
    refine ⟨by simpa only [Nat.zero_add] using len, fun i hi => ⟨?_, ?_⟩⟩
    · change z[i].2 = letterAt U (0 + i)
      rw [Nat.zero_add, ← word, letterAt_eq (by simpa using hi), List.getElem_map]
    · cases i with
      | zero => exact Or.inl rfl
      | succ i =>
        have bound : i < U.length - 1 := by omega
        right
        simp [residue, bound, ← slot _ hi]
        exact gaps ⟨i, bound⟩

omit [Inhabited α] in
theorem changed_congr (S : Finset (Probe α)) (s t : History α) (c : α) (eq : ∀ q ∈ S, s q = t q) :
    changed S s c = changed S t c := by
  unfold changed
  congr 1; apply propext
  constructor <;> rintro ⟨q, h, ne⟩ <;> exact ⟨q, h, by simpa only [next, eq q h] using ne⟩

omit [Inhabited α] in
theorem last_congr (S : Finset (Probe α)) (s t : History α) (w : List α) (eq : ∀ q ∈ S, s q = t q) :
    lastStrict S s w ↔ lastStrict S t w := by
  induction w generalizing s t with
  | nil => rfl
  | cons c w ih =>
    simp only [lastStrict, changed_congr S s t c eq,
      ih (next s c) (next t c) (fun q h => congrArg (fun a => q.tick a c) (eq q h))]

def firstStrict (S : Finset (Probe α)) (s : History α) : List α → Prop
  | [] => True
  | c :: _ => changed S s c

def fits (S : Finset (Probe α)) (j : ℕ) (prev : ℤ) (w : List (Timed α)) :=
  let s := history p.word j
  p.literal j prev (traceFrom Prod.snd S s w) ∧
    lastStrict S s (w.map Prod.snd) ∧ (j = 0 → firstStrict S s (w.map Prod.snd))

theorem fits_nil (S : Finset (Probe α)) (j : ℕ) (prev : ℤ) :
    p.fits S j prev [] ↔ j = p.word.length := by
  simp [fits, literal, traceFrom, lastStrict, firstStrict]

theorem fits_cons (S : Finset (Probe α)) (j : ℕ) (prev : ℤ) (x : Timed α) (w : List (Timed α)) :
    p.fits S j prev (x :: w) ↔
      if changed S (history p.word j) x.2 then
        j < p.word.length ∧ x.2 = letterAt p.word j ∧ p.gap j prev x.1 ∧ p.fits S (j + 1) x.1 w
      else 0 < j ∧ j < p.word.length ∧ p.fits S j prev w := by
  let s := history p.word j
  let nxt := next s x.2
  cases h : changed S s x.2
  · have eq : ∀ q ∈ S, nxt q = s q := by simpa [changed, nxt] using h
    have tr := trace_congr Prod.snd S nxt s w eq
    have last := last_congr S nxt s (w.map Prod.snd) eq
    simp only [Bool.false_eq_true, ite_false]
    unfold fits
    change
      (p.literal j prev (traceFrom Prod.snd S s (x :: w)) ∧
          lastStrict S s (x.2 :: w.map Prod.snd) ∧
          (j = 0 → firstStrict S s (x.2 :: w.map Prod.snd))) ↔
        _
    simp only [traceFrom, h, Bool.false_eq_true, ite_false, lastStrict, firstStrict,
      List.map_eq_nil_iff, show next s x.2 = nxt from rfl, tr, last, imp_false]
    constructor
    · rintro ⟨ok, ⟨nw, lh⟩, jpos⟩
      have ntr : traceFrom Prod.snd S s w ≠ [] := by
        intro emp
        have em : traceFrom id S s (w.map Prod.snd) = [] := by
          rw [← trace_map Prod.snd id]; exact congrArg (List.map Prod.snd) emp
        have empty := (lastStrict_empty S s _ em).mp lh
        exact nw (List.map_eq_nil_iff.mp empty)
      have := List.length_pos_iff.mpr ntr
      have le := ok.1
      exact ⟨by omega, by omega, ok, lh, fun z => (jpos z).elim⟩
    · rintro ⟨pos, lt, ok, lh, _⟩
      have nw : w ≠ [] := by
        intro e; subst w; have := ok.1; simp [traceFrom] at this; omega
      exact ⟨ok, ⟨nw, lh⟩, by omega⟩
  · simp only [ite_true]
    unfold fits
    change
      (p.literal j prev (traceFrom Prod.snd S s (x :: w)) ∧
          lastStrict S s (x.2 :: w.map Prod.snd) ∧
          (j = 0 → firstStrict S s (x.2 :: w.map Prod.snd))) ↔
        _
    simp only [traceFrom, h, ite_true, literal_cons, lastStrict, firstStrict, implies_true,
      true_and, Nat.add_one_ne_zero, false_implies, and_true]
    constructor
    · rintro ⟨⟨label, g, ok⟩, lh⟩
      have le := ok.1
      have lt : j < p.word.length := by omega
      have eq : next s x.2 = history p.word (j + 1) := by rw [history_succ _ _ lt, ← label]
      exact ⟨lt, label, g, eq ▸ ok, eq ▸ lh⟩
    · rintro ⟨lt, label, g, ok, lh⟩
      have eq : next s x.2 = history p.word (j + 1) := by rw [history_succ _ _ lt, ← label]
      exact ⟨⟨label, g, eq ▸ ok⟩, eq ▸ lh⟩

theorem fits_zero (S : Finset (Probe α)) (U : List α) (Q : ℕ → ℕ) (v : Fin (U.length - 1) → ℤ)
    (pos : 0 < U.length) (z : List (Timed α)) (prev : ℤ) :
    (Pattern.mk U Q (residue v)).fits S 0 prev z ↔ traceTest S U Q v z := by
  change (_ ∧ lastStrict S initial _ ∧ (0 = 0 → firstStrict S initial _)) ↔ _
  rw [show history U 0 = initial from rfl]
  simp only [literal_zero, traceTest, true_implies]
  by_cases test : localTest U Q v (trace Prod.snd S z)
  · have eq := (trace_map Prod.snd id S initial z).symm.trans test.1
    have nz : 0 < (trace id S (z.map Prod.snd)).length := by
      rw [show trace id S (z.map Prod.snd) = U from eq]; exact pos
    cases z with
    | nil => simp [trace, traceFrom] at nz
    | cons x w =>
      have trim := trimmed_iff S x.2 (w.map Prod.snd) nz
      change (_ ∧ _ ∧ firstStrict _ _ _) ↔ trimmed S (x.2 :: w.map Prod.snd) ∧ _
      rw [trim];
      simpa [firstStrict, trace] using
        (show
          (localTest U Q v (trace Prod.snd S (x :: w)) ∧
              lastStrict S initial (x.2 :: w.map Prod.snd) ∧ changed S initial x.2) ↔
            (changed S initial x.2 ∧ lastStrict S initial (x.2 :: w.map Prod.snd)) ∧
              localTest U Q v (trace Prod.snd S (x :: w))
          from by tauto)
  · change (localTest U Q v (trace Prod.snd S z) ∧ _) ↔ _ ∧ localTest U Q v (trace Prod.snd S z)
    simp [test]

end Pattern

end SeparatingWords.Quarter
