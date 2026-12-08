module

public import SeparatingWords.Quarter.FactorCount
public import SeparatingWords.Quarter.Pattern
public import SeparatingWords.Quarter.Permutation
public import SeparatingWords.Quarter.Rotation

@[expose] public section

namespace SeparatingWords.Quarter

open Finset Classical ClockRegister
variable {α : Type*} [DecidableEq α] {T : ℕ}

structure Scanner (α : Type*) [DecidableEq α] (T : ℕ) extends Pattern α where
  probes : Finset (Probe α)
  fixed : trace id probes word = word
  pos : 0 < word.length
  bounds : ∀ j, 0 < modulus j ∧ modulus j ≤ T

namespace Scanner

variable (s : Scanner α T)

abbrev Stage :=
  Fin (s.word.length + 1)

abbrev Cell :=
  s.Stage × Fin T

def source : s.Stage :=
  ⟨0, by omega⟩

def sink : s.Stage :=
  ⟨s.word.length, by omega⟩

def mu (j : ℕ) :=
  if j = 0 ∨ j = s.word.length then 1 else s.modulus (j - 1)

theorem mu_bounds j : 0 < s.mu j ∧ s.mu j ≤ T := by
  have := s.bounds 0
  unfold mu
  split <;>
    first
    | exact s.bounds _
    | omega

def enc (j : ℕ) (k : ℤ) :=
  code (s.mu_bounds j).1 (s.mu_bounds j).2 k

def mark (j : s.Stage) (prev : ℤ) : s.Cell :=
  (j, s.enc j (-prev))

def clock (k : ℤ) : Equiv.Perm s.Cell where
  toFun a := (a.1, shift (s.mu_bounds a.1).1 (s.mu_bounds a.1).2 k a.2)
  invFun a := (a.1, shift (s.mu_bounds a.1).1 (s.mu_bounds a.1).2 (-k) a.2)
  left_inv a := by simp [shift_add, shift_zero]
  right_inv a := by simp [shift_add, shift_zero]

theorem clock_add (k l : ℤ) (a : s.Cell) : s.clock l (s.clock k a) = s.clock (k + l) a := by
  exact Prod.ext rfl (shift_add ..)

theorem clock_mark (k : ℤ) (j : s.Stage) (prev : ℤ) :
    s.clock k (s.mark j prev) = (j, s.enc j (k - prev)) := by
  refine Prod.ext rfl ?_
  change shift (s.mu_bounds j).1 (s.mu_bounds j).2 k (s.enc j (-prev)) = _
  unfold enc
  rw [shift_code]; simp [sub_eq_add_neg, add_comm]

theorem enc_end (j : s.Stage) (h : j.val = 0 ∨ j.val = s.word.length) (a b : ℤ) :
    s.enc j a = s.enc j b := by
  have one : s.mu j = 1 := ite_eq_left h
  apply Fin.ext; simp [enc, ClockRegister.code, one]

theorem mark_end (j : s.Stage) (h : j.val = 0 ∨ j.val = s.word.length) (t : ℤ) :
    s.mark j t = s.mark j 0 :=
  Prod.ext rfl (s.enc_end j h _ _)

theorem clock_end (j : s.Stage) (h : j.val = 0 ∨ j.val = s.word.length) (t : ℤ) :
    s.clock t (s.mark j 0) = s.mark j 0 := by
  rw [clock_mark]; exact Prod.ext rfl (s.enc_end j h _ _)

noncomputable def active (j : ℕ) (c : α) :=
  changed s.probes (history s.word j) c

variable [Inhabited α]

/-- Extend the prescribed waits and advances for one descriptor to a stage permutation. -/
theorem completion (c : α) :
    ∃ π : Equiv.Perm s.Stage,
      ∀ i j,
        Edge s.word.length (fun k => letterAt s.word (k - 1)) (fun k => {x | s.active k x}) c i j →
          π i = j := by
  apply complete_edges
  intro i hi lt
  simpa [active] using guard_sides s.probes s.word s.fixed i hi lt

noncomputable def stages (c : α) :=
  (s.completion c).choose

theorem stages_advance (c : α) (j : s.Stage) (h : j.val < s.word.length)
    (hc : c = letterAt s.word j) : s.stages c j = ⟨j.val + 1, by omega⟩ :=
  (s.completion c).choose_spec _ _ (Or.inr ⟨rfl, h, by simpa using hc⟩)

theorem stages_idle (c : α) (j : s.Stage) (h : 0 < j.val) (lt : j.val < s.word.length)
    (hc : s.active j c = false) : s.stages c j = j :=
  (s.completion c).choose_spec _ _ (Or.inl ⟨rfl, h, lt, by simpa using hc⟩)

def want (j : ℕ) : ℤ :=
  if j = 0 then 0 else s.value (j - 1)

noncomputable def swapClock (c : α) (j : s.Stage) : Equiv.Perm (Fin T) :=
  if s.active j c then Equiv.swap (s.enc j (s.want j)) (s.enc (j.val + 1) 0) else Equiv.refl _

noncomputable def event (c : α) : Equiv.Perm s.Cell where
  toFun a := (s.stages c a.1, s.swapClock c a.1 a.2)
  invFun a := ((s.stages c).symm a.1, (s.swapClock c ((s.stages c).symm a.1)).symm a.2)
  left_inv a := by simp
  right_inv a := by simp

noncomputable def legal (c : α) (a : s.Cell) : Bool :=
  if s.active a.1 c then
    decide (a.1.val < s.word.length ∧ c = letterAt s.word a.1 ∧ (a.2.val : ℤ) = s.want a.1)
  else decide (0 < a.1.val ∧ a.1.val < s.word.length)

noncomputable def machine : FactorMachine (Timed α) s.Cell where
  start := s.mark s.source 0
  finish := s.mark s.sink 0
  distinct e := by
    have := congrArg (fun a : s.Cell => a.1.val) e; exact s.pos.ne this
  move x := (s.clock x.1).trans ((s.event x.2).trans (s.clock (-(x.1 : ℤ))))
  legal x a := s.legal x.2 (s.clock x.1 a)
  noArrival x a h := by
    change s.legal x.2 (s.clock x.1 a) = true at h
    intro eq
    have e : (s.stages x.2 a.1).val = 0 := congrArg (fun a : s.Cell => a.1.val) eq
    cases act : s.active a.1 x.2
    · have h' : 0 < a.1.val ∧ a.1.val < s.word.length := by simpa [legal, clock, act] using h
      rw [s.stages_idle _ _ h'.1 h'.2 act] at e; omega
    · unfold legal at h
      rw [ite_eq_left (show s.active (s.clock x.1 a).1 x.2 = true from act)] at h
      have h' := of_decide_eq_true h
      rw [s.stages_advance x.2 a.1 h'.1 h'.2.1] at e; exact Nat.succ_ne_zero _ e
  noDeparture x := by
    rw [s.clock_end _ (Or.inr rfl)]
    simp [legal, mark, sink]

theorem legal_mark (j : s.Stage) (prev : ℤ) (x : Timed α) :
    s.machine.legal x (s.mark j prev) ↔
      if s.active j x.2 then j.val < s.word.length ∧ x.2 = letterAt s.word j ∧ s.gap j prev x.1
      else 0 < j.val ∧ j.val < s.word.length := by
  change s.legal x.2 (s.clock x.1 (s.mark j prev)) = true ↔ _
  rw [clock_mark]
  cases h : s.active j x.2
  · simp [legal, h]
  · simp only [legal, h, ite_true, decide_eq_true_eq]
    rw [show (↑(s.enc j (x.1 - prev)).val : ℤ) = (x.1 - prev) % s.mu j from code_val ..]
    by_cases zero : j.val = 0
    · simp [zero, want, mu, Pattern.gap]
    · by_cases lt : j.val < s.word.length
      · simp [lt, zero, want, mu, lt.ne, Pattern.gap]
      · simp [lt]

theorem move_advance (j : s.Stage) (prev : ℤ) (x : Timed α) (h : s.active j x.2)
    (lt : j.val < s.word.length) (eq : x.2 = letterAt s.word j) (g : s.gap j prev x.1) :
    s.machine.move x (s.mark j prev) = s.mark ⟨j.val + 1, by omega⟩ x.1 := by
  let k : s.Stage := ⟨j.val + 1, by omega⟩
  have legal_ :=
    (s.legal_mark j prev x).mpr
      (by
        rw [ite_eq_left h]; exact ⟨lt, eq, g⟩)
  change s.legal x.2 (s.clock x.1 (s.mark j prev)) = true at legal_
  rw [clock_mark] at legal_
  have good : (↑(s.enc j (x.1 - prev)).val : ℤ) = s.want j :=
    (show _ ∧ _ ∧ _ by simpa [legal, h] using legal_).2.2
  have modulus_ : (x.1 - prev) % s.mu j = s.want j := (code_val ..).symm.trans good
  have e : s.enc j (x.1 - prev) = s.enc j (s.want j) := by
    apply Fin.ext
    dsimp [enc, ClockRegister.code]
    rw [modulus_, ← modulus_, Int.emod_emod]
  change s.clock (-(x.1 : ℤ)) (s.event x.2 (s.clock x.1 (s.mark j prev))) = _
  rw [clock_mark, e]
  have event_ : s.event x.2 (j, s.enc j (s.want j)) = s.mark k 0 := by
    apply Prod.ext (s.stages_advance _ _ lt eq)
    simp [event, swapClock, h, k, mark]
  rw [event_, clock_mark]
  simp [mark, k]

theorem move_idle (j : s.Stage) (prev : ℤ) (x : Timed α) (h : s.active j x.2 = false)
    (pos : 0 < j.val) (lt : j.val < s.word.length) :
    s.machine.move x (s.mark j prev) = s.mark j prev := by
  change s.clock (-(x.1 : ℤ)) (s.event x.2 (s.clock x.1 (s.mark j prev))) = _
  have e : s.event x.2 (s.clock x.1 (s.mark j prev)) = s.clock x.1 (s.mark j prev) := by
    rw [clock_mark]
    exact Prod.ext (s.stages_idle _ _ pos lt h) (by simp [event, swapClock, h])
  rw [e, clock_add]
  simp [clock, shift_zero]

theorem read_none (z : List (Timed α)) :
    z.foldl (fun acc x => s.machine.step x acc) none = none := by
  induction z with
  | nil => rfl
  | cons x w ih => exact ih

theorem read_iff (z : List (Timed α)) (j : s.Stage) (prev : ℤ) :
    z.foldl (fun acc x => s.machine.step x acc) (some (s.mark j prev)) = some s.machine.finish ↔
      s.fits s.probes j prev z := by
  induction z generalizing j prev with
  | nil =>
    rw [Pattern.fits_nil]
    constructor
    · exact fun eq => congrArg (fun a : s.Cell => a.1.val) (Option.some.inj eq)
    · intro e
      have js : j = s.sink := Fin.ext e
      subst j
      exact congrArg some (s.mark_end _ (Or.inr rfl) _)
  | cons x w ih =>
    rw [Pattern.fits_cons]
    rw [List.foldl_cons]
    change
      w.foldl (fun acc x => s.machine.step x acc)
            (if s.machine.legal x (s.mark j prev) then some (s.machine.move x (s.mark j prev))
            else none) =
          some s.machine.finish ↔
        _
    cases h : s.active j x.2
    · have h' : changed s.probes (history s.word j) x.2 = false := h
      simp only [h', Bool.false_eq_true, ite_false]
      by_cases good : 0 < j.val ∧ j.val < s.word.length
      · have legal_ := (s.legal_mark j prev x).mpr (by simpa [h] using good)
        rw [ite_eq_left legal_, s.move_idle _ _ _ h good.1 good.2, ih]
        simp [good.1, good.2]
      · have bad : ¬s.machine.legal x (s.mark j prev) := by simpa [s.legal_mark, h] using good
        rw [ite_eq_right bad, s.read_none]; simp; tauto
    · have h' : changed s.probes (history s.word j) x.2 = true := h
      simp only [h', ite_true]
      by_cases good : j.val < s.word.length ∧ x.2 = letterAt s.word j ∧ s.gap j prev x.1
      · have legal_ := (s.legal_mark j prev x).mpr (by simpa only [h, ite_true] using good)
        rw [ite_eq_left legal_, s.move_advance _ _ _ h good.1 good.2.1 good.2.2, ih]
        exact
          (and_iff_right good.1 |>.trans
              ((and_iff_right good.2.1).trans (and_iff_right good.2.2))).symm
      · have bad : ¬s.machine.legal x (s.mark j prev) := by simpa [s.legal_mark, h] using good
        rw [ite_eq_right bad, s.read_none]; simp; tauto

theorem walk_iff (z : List (Timed α)) :
    s.machine.walk z = some s.machine.finish ↔ s.fits s.probes 0 0 z :=
  s.read_iff z s.source 0

end Scanner

end SeparatingWords.Quarter
