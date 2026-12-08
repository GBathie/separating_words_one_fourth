module

public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic

@[expose] public section

namespace SeparatingWords.Quarter

open Finset Classical
variable {α σ : Type*} [DecidableEq σ]

/-- Every input letter acts by a partial injection on progress states. -/
structure FactorMachine (α σ : Type*) where
  start : σ
  finish : σ
  distinct : start ≠ finish
  move : α → Equiv.Perm σ
  legal : α → σ → Bool
  noArrival : ∀ c q, legal c q → move c q ≠ start
  noDeparture : ∀ c, legal c finish = false

namespace FactorMachine

variable (M : FactorMachine α σ)

def step (c : α) (s : Option σ) : Option σ :=
  s.bind fun q => if M.legal c q then some (M.move c q) else none

def walk (u : List α) :=
  u.foldl (fun s c => M.step c s) (some M.start)

omit [DecidableEq σ] in
@[simp]
theorem walk_append (u : List α) (c : α) : M.walk (u ++ [c]) = M.step c (M.walk u) := by simp [walk]

omit [DecidableEq σ] in
theorem step_eq (c : α) (s : Option σ) (q : σ) :
    M.step c s = some q ↔ s = some ((M.move c).symm q) ∧ M.legal c ((M.move c).symm q) := by
  cases s with
  | none => simp [step]
  | some t =>
    by_cases h : M.legal c t
    · simp [step, h, Equiv.eq_symm_apply]
      intro e
      simpa [← e] using h
    · simp [step, h]
      intro e; subst t; simpa using h

/-- Suffixes are indexed by their starting position, including the empty
suffix. Only the empty suffix can contribute at the launch state. -/
def ways (u : List α) (q : σ) :=
  ((range (u.length + 1)).filter (fun a => M.walk (u.drop a) = some q)).card

theorem ways_snoc (u : List α) (c : α) (q : σ) :
    M.ways (u ++ [c]) q =
      (if M.start = q then 1 else 0) +
        (if M.legal c ((M.move c).symm q) then M.ways u ((M.move c).symm q) else 0) := by
  classical
  let pred := (M.move c).symm q
  let test a := M.walk ((u ++ [c]).drop a) = some q
  have values a (ha : a ∈ range (u.length + 1)) :
    test a ↔ M.walk (u.drop a) = some pred ∧ M.legal c pred := by
    have le : a ≤ u.length := by
      have := mem_range.mp ha; omega
    dsimp [test]
    rw [List.drop_append_of_le_length le, walk_append, step_eq]
  have atEnd : test (u.length + 1) ↔ M.start = q := by simp [test, walk]
  change ((range ((u ++ [c]).length + 1)).filter test).card = _
  rw [List.length_append, List.length_singleton, range_add_one, filter_insert]
  have ni : u.length + 1 ∉ (range (u.length + 1)).filter test := fun h =>
    (Nat.lt_irrefl _) (mem_range.mp (mem_filter.mp h).1)
  have old :
    ((range (u.length + 1)).filter test).card = if M.legal c pred then M.ways u pred else 0 := by
    rw [filter_congr values]
    cases h : M.legal c pred <;> simp [ways]
  by_cases h : M.start = q <;> simp [atEnd, h, ni, old, pred, Nat.add_comm]

/-- A token follows the permutation even when its current attempt is invalid.
At launch it starts a fresh attempt. -/
abbrev Token (σ : Type*) (P : ℕ) :=
  σ × Bool × ZMod P

def seed (u : σ) (P : ℕ) : Token σ P :=
  (u, decide (u = M.start), 0)

def update {P : ℕ} (state : Token σ P) (c : α) : Token σ P :=
  let q := M.move c state.1
  let alive := decide (q = M.start) || (state.2.1 && M.legal c state.1)
  (q, alive, state.2.2 + if q = M.finish ∧ alive then 1 else 0)

def run {P : ℕ} (u : σ) (w : List α) :=
  w.foldl M.update (M.seed u P)

def position : List α → Equiv.Perm σ
  | [] => Equiv.refl σ
  | c :: w => (M.move c).trans (position w)

omit [DecidableEq σ] in
theorem position_snoc (w : List α) (c : α) (u : σ) :
    M.position (w ++ [c]) u = M.move c (M.position w u) := by
  induction w generalizing u with
  | nil => rfl
  | cons x w ih => exact ih _

theorem token_position {P : ℕ} (w : List α) (u : σ) : (M.run (P := P) u w).1 = M.position w u := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w c ih =>
    rw [position_snoc]
    simpa [run, update] using congrArg (M.move c) ih

theorem token_live {P : ℕ} (w : List α) (u : σ) :
    M.ways w (M.position w u) = if (M.run (P := P) u w).2.1 then 1 else 0 := by
  induction w using List.reverseRecOn with
  | nil =>
    change M.ways [] u = if decide (u = M.start) then 1 else 0
    by_cases e : u = M.start <;> simp [ways, walk, e, Ne.symm, eq_comm]
  | append_singleton w c
    ih =>
    rw [ways_snoc, position_snoc, Equiv.symm_apply_apply, ih]
    let st := M.run (P := P) u w
    have eq := M.token_position (P := P) w u
    change
      (if M.start = M.move c (M.position w u) then 1 else 0) +
          (if M.legal c (M.position w u) then (if st.2.1 then 1 else 0) else 0) =
        _
    have snoc : M.run (P := P) u (w ++ [c]) = M.update st c := by simp [run, st]
    rw [snoc, ← eq]
    change
      (if M.start = M.move c st.1 then 1 else 0) +
          (if M.legal c st.1 then (if st.2.1 then 1 else 0) else 0) =
        _
    by_cases legal : M.legal c st.1
    · have ne := M.noArrival c st.1 legal
      simp [update, legal, ne, Ne.symm ne]
    · by_cases arr : M.move c st.1 = M.start <;> simp [update, legal, arr, eq_comm];
      exact Ne.symm arr

def total (w : List α) :=
  ∑ b ∈ range w.length, M.ways (w.take (b + 1)) M.finish

theorem total_snoc (w : List α) (c : α) :
    M.total (w ++ [c]) = M.total w + M.ways (w ++ [c]) M.finish := by
  simp only [total, List.length_append, List.length_singleton, sum_range_succ]
  rw [List.take_of_length_le (by simp)]
  congr 1
  exact sum_congr rfl fun b hb => by rw [List.take_append_of_le_length (mem_range.mp hb)]

/-- The sum of one-token tallies is the total number of accepting factors. -/
theorem tally_sum [Fintype σ] (P : ℕ) (w : List α) :
    ∑ u : σ, (M.run (P := P) u w).2.2 = (M.total w : ZMod P) := by
  classical
    induction w using List.reverseRecOn with
  | nil => simp [run, seed, total, List.foldl]
  | append_singleton w c ih =>
    let w' := w ++ [c]
    let owner := (M.position w').symm M.finish
    have eq u : M.position w' u = M.finish ↔ u = owner := (M.position w').eq_symm_apply.symm
    let last (u : σ) := M.run (P := P) u w'
    have one u :
      (last u).2.2 =
        (M.run (P := P) u w).2.2 + (if u = owner then (if (last u).2.1 then 1 else 0) else 0) := by
      have pos : (last u).1 = M.position w' u := M.token_position _ _
      have defn : last u = M.update (M.run (P := P) u w) c := by simp [last, w', run]
      have add :
        (last u).2.2 =
          (M.run (P := P) u w).2.2 + (if (last u).1 = M.finish ∧ (last u).2.1 then 1 else 0) := by
        rw [defn]; rfl
      rw [add, pos]
      by_cases e : u = owner
      · subst u; simp [(eq owner).mpr rfl]
      · simp [e, mt (eq u).mp e]
    change ∑ u : σ, (last u).2.2 = _
    simp_rw [one]
    rw [sum_add_distrib, ih, total_snoc, Nat.cast_add]
    congr 1
    rw [Finset.sum_eq_single owner]
    · have h := M.token_live (P := P) w' owner
      have o : M.position w' owner = M.finish := (eq _).mpr rfl
      rw [o] at h
      change _ = (M.ways w' M.finish : ZMod P)
      rw [h]; cases b : (last owner).2.1 <;> simp [last] at b ⊢
    · intro u _ ne; simp [ne]
    · simp

end FactorMachine

end SeparatingWords.Quarter
