module

public import SeparatingWords.Bounds
public import SeparatingWords.Quarter.Retained
public import SeparatingWords.Quarter.Scanner

@[expose] public section

namespace SeparatingWords.Quarter

open Finset Classical FactorMachine
variable {α : Type*} [DecidableEq α] {T P : ℕ}

namespace Scanner

variable (s : Scanner α T)

def twist (t : ℤ) (a : Token s.Cell P) : Token s.Cell P :=
  (s.clock t a.1, a.2)

theorem twist_add (k l : ℤ) (a : Token s.Cell P) : s.twist l (s.twist k a) = s.twist (k + l) a :=
  Prod.ext (s.clock_add ..) rfl

theorem twist_zero (a : Token s.Cell P) : s.twist 0 a = a := by
  simp [twist, clock, ClockRegister.shift_zero]

variable [Inhabited α]

noncomputable def emit (c : α) (a : Token s.Cell P) : Token s.Cell P :=
  let q := s.event c a.1
  let alive := decide (q = s.machine.start) || (a.2.1 && s.legal c a.1)
  (q, alive, a.2.2 + if q = s.machine.finish ∧ alive then 1 else 0)

noncomputable def tick (a : Token s.Cell P) (x : Option α) : Token s.Cell P :=
  let b := s.twist 1 a
  match x with
  | none => b
  | some c => s.emit c b

theorem twist_update (t : ℕ) (c : α) (a : Token s.Cell P) :
    s.twist t (s.machine.update a (t, c)) = s.emit c (s.twist t a) := by
  let q := s.event c (s.clock t a.1)
  have mv : s.machine.move (t, c) a.1 = s.clock (-(t : ℤ)) q := rfl
  have inv : s.clock t (s.clock (-(t : ℤ)) q) = q := by
    rw [clock_add]; simp [clock, ClockRegister.shift_zero]
  have test j (h : j.val = 0 ∨ j.val = s.word.length) :
    s.clock (-(t : ℤ)) q = s.mark j 0 ↔ q = s.mark j 0 := by
    rw [← (s.clock t).injective.eq_iff, inv, s.clock_end _ h]
  have src : s.machine.move (t, c) a.1 = s.machine.start ↔ q = s.machine.start :=
    mv ▸ test s.source (Or.inl rfl)
  have dst : s.machine.move (t, c) a.1 = s.machine.finish ↔ q = s.machine.finish :=
    mv ▸ test s.sink (Or.inr rfl)
  let live₁ :=
    decide (s.machine.move (t, c) a.1 = s.machine.start) || (a.2.1 && s.machine.legal (t, c) a.1)
  let live₂ := decide (q = s.machine.start) || (a.2.1 && s.legal c (s.clock t a.1))
  have same : live₁ = live₂ := by
    change (decide _ || (a.2.1 && s.legal c (s.clock t a.1))) = (decide _ || _)
    by_cases hs : q = s.machine.start
    · simp [src.mpr hs, hs]
    · simp [mt src.mp hs, hs]
  change
    (s.clock t (s.machine.move (t, c) a.1), live₁,
        a.2.2 + if s.machine.move (t, c) a.1 = s.machine.finish ∧ live₁ then 1 else 0) =
      (q, live₂, a.2.2 + if q = s.machine.finish ∧ live₂ then 1 else 0)
  rw [same]
  refine Prod.ext ((congrArg (s.clock t) mv).trans inv) (Prod.ext rfl ?_)
  by_cases hf : q = s.machine.finish
  · simp [dst.mpr hf, hf]
  · simp [mt dst.mp hf, hf]

theorem tape_run (xs : List (Option α)) (t : ℕ) (a : Token s.Cell P) :
    xs.foldl s.tick (s.twist t a) =
      s.twist (t + xs.length : ℕ) ((stamped t xs).foldl s.machine.update a) := by
  induction xs generalizing t a with
  | nil => simp [stamped]
  | cons x xs
    ih =>
    have add : t + (x :: xs).length = t + 1 + xs.length := by
      simp; omega
    rw [add]
    cases x with
    | none =>
      change xs.foldl s.tick (s.twist 1 (s.twist t a)) = _
      rw [twist_add]; exact ih (t + 1) a
    | some c =>
      change xs.foldl s.tick (s.emit c (s.twist 1 (s.twist t a))) = _
      rw [twist_add, ← Nat.cast_one (R := ℤ), ← Nat.cast_add, ← twist_update]
      exact ih (t + 1) _

end Scanner

theorem binary_of_trace :
    ∃ C : ℝ,
      0 < C ∧
        ∀ {N k n q p} [NeZero q] [NeZero p] (X Y : ReportStream N k n),
          0 < k →
            ∀ (w x y : List Bool) (S : Finset (Probe (Descriptor q p))) (U : List (Descriptor q p))
              (Q : ℕ → ℕ) (v : Fin (U.length - 1) → ℤ) (T : ℕ),
              q.Coprime p →
                0 < q →
                0 < p →
                w ≠ [] →
                0 < U.length →
                (∀ j, 0 < Q j ∧ Q j ≤ T) →
                trace id S U = U →
                (range N).image X.time = insert 0 (ends w x) →
                (range N).image Y.time = insert 0 (ends w y) →
                (hits (traceTest S U Q v) (streamWord X q p) ≠
                  hits (traceTest S U Q v) (streamWord Y q p)) →
                ∃ P : ℕ,
                  Nat.Prime P ∧
                    (P : ℝ) ≤ C * (1 + Real.log (N + 1)) ∧
                    SeparatesWithin x y
                      ((q * p + (w.length - 1) * (letters S).card) *
                          ((U.length + 1) * T * (2 * P)) :
                        ℕ) := by
  classical
  obtain ⟨C, hC, avoid⟩ := bounded_prime_avoiding
  refine
    ⟨2 * C, by positivity,
      fun {N k n q p} _ _ X Y hk w x y S U Q v T cp hq hp hw hL bounds strict xEnds yEnds diff =>
      ?_⟩
  let : NeZero (q * p) := ⟨(Nat.mul_pos hq hp).ne'⟩
  let s : Scanner (Descriptor q p) T := ⟨⟨U, Q, Pattern.residue v⟩, S, strict, hL, bounds⟩
  let D := letters S
  let rpt (Z : ReportStream N k n) := retain D (streamWord Z q p)
  let cnt (Z : ReportStream N k n) := hits (traceTest S U Q v) (streamWord Z q p)
  have counter (Z : ReportStream N k n) : cnt Z = s.machine.total (rpt Z) := by
    rw [← hits_eq_total]
    change hits _ _ = _
    rw [hits_retain S U Q v hL]
    congr 1
    funext z; apply propext
    exact (Pattern.fits_zero S U Q v hL z 0).symm.trans (s.walk_iff z).symm
  have disc : cnt X ≠ cnt Y := diff
  let d := (cnt X : ℤ) - cnt Y
  have nz : d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast disc)
  obtain ⟨P, prime, _, good, size⟩ := avoid d.natAbs 0 (Int.natAbs_pos.mpr nz)
  let : NeZero P := ⟨prime.ne_zero⟩
  have bound (Z : ReportStream N k n) : cnt Z ≤ N ^ 2 := by
    simpa [cnt, streamWord] using hits_bound (traceTest S U Q v) (streamWord Z q p)
  have lim : d.natAbs ≤ (N + 1) ^ 2 := by
    apply le_trans (b := N ^ 2) _ (Nat.pow_le_pow_left (Nat.le_succ N) 2)
    have hx := bound X
    have hy := bound Y
    change ((cnt X : ℤ) - cnt Y).natAbs ≤ N ^ 2
    omega
  have lg :=
    Real.log_le_log (show (0 : ℝ) < d.natAbs by exact_mod_cast Int.natAbs_pos.mpr nz)
      (show (d.natAbs : ℝ) ≤ ((N : ℝ) + 1) ^ 2 by exact_mod_cast lim)
  rw [Real.log_pow] at lg
  have cdiff : (cnt X : ZMod P) ≠ cnt Y := by
    intro eq
    have zero : (d : ZMod P) = 0 := by simpa [d, sub_eq_zero] using eq
    exact
      good
        (by simpa using Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zero))
  have witness :
    ∃ u : s.Cell,
      (s.machine.run (P := P) u (rpt X)).2.2 ≠ (s.machine.run (P := P) u (rpt Y)).2.2 := by
    by_contra! same
    apply cdiff
    rw [counter, counter, ← s.machine.tally_sum P, ← s.machine.tally_sum P]
    exact sum_congr rfl fun u _ => same u
  obtain ⟨u, hu⟩ := witness
  let send := realDescriptor cp
  let E := calendar cp D
  let sent : Descriptor q p := (none, 0)
  let begin_ : List (Timed (Descriptor q p)) := if sent ∈ D then [(0, sent)] else []
  let init := begin_.foldl s.machine.update (s.machine.seed u P)
  let R (a : List Bool) := ((tape w E a).map (Option.map send)).foldl s.tick init
  have upd a c : R (a ++ [c]) = s.tick (R a) ((report w E (a ++ [c])).map send) := by
    simp [R, tape_append]
  have computes (Z : ReportStream N k n) (a : List Bool)
    (endsEq : (range N).image Z.time = insert 0 (ends w a)) :
    (R a).2.2 = (s.machine.run (P := P) u (rpt Z)).2.2 := by
    let xs := (tape w E a).map (Option.map send)
    have st : begin_ ++ stamped 0 xs = rpt Z := reader_stream Z hk cp w a D endsEq
    change (xs.foldl s.tick init).2.2 = _
    have tapeEq := s.tape_run xs 0 init
    simp only [Nat.cast_zero, s.twist_zero] at tapeEq
    rw [tapeEq]
    change _ = ((rpt Z).foldl s.machine.update (s.machine.seed u P)).2.2
    rw [← st, List.foldl_append]; rfl
  have ne : R x ≠ R y := fun eq =>
    hu ((computes X x xEnds).symm.trans ((congrArg (fun a => a.2.2) eq).trans (computes Y y yEnds)))
  obtain ⟨dfa, hx, hy⟩ := dfa_of_registers w hw E R (fun a _ r => s.tick a (r.map send)) upd x y ne
  simp only [Nat.cast_zero, add_zero] at size
  refine ⟨P, prime, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left lg hC.le
    push_cast at this
    linarith
  · apply (separates_of_dfa dfa (iff_of_true hx hy)).mono
    simp only [Fintype.card_prod, reader_card, Scanner.Cell, Scanner.Stage, FactorMachine.Token,
      Fintype.card_fin, Fintype.card_bool, ZMod.card, Nat.cast_le]
    change (q * p + (w.length - 1) * E.card) * ((U.length + 1) * T * (2 * P)) ≤ _
    gcongr; exact calendar_card cp D

end SeparatingWords.Quarter
