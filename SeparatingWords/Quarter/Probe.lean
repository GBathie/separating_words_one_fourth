module

public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

@[expose] public section

namespace SeparatingWords.Quarter

open Finset
variable {α : Type*} [DecidableEq α]

/-- At each level locate the occurrence numbered `rank` of a delimiter
and continue on its left or right. At the leaf count one letter. -/
inductive Probe (α : Type*)
  | count (c : α)
  | branch (c : α) (rank : ℕ) (right : Bool) (child : Probe α)
  deriving DecidableEq

namespace Probe

@[reducible]
def State : Probe α → Type
  | .count _ => ℕ
  | .branch _ _ _ q => ℕ × q.State

def start : (q : Probe α) → q.State
  | .count _ => (0 : ℕ)
  | .branch _ _ _ q => (0, q.start)

def gate (right : Bool) (rank before : ℕ) (isDelimiter : Bool) : Bool :=
  if right then rank < before else before < rank || (before == rank && !isDelimiter)

def tick : (q : Probe α) → q.State → α → q.State
  | .count c, s, x => (s : ℕ) + if x = c then 1 else 0
  | .branch c k r q, (n, s), x =>
    (n + if x = c then 1 else 0, if gate r k n (x = c) then q.tick s x else s)

@[simp]
theorem tick_pair (q : Probe α) (c x : α) (k n : ℕ) (r : Bool) (s : q.State) :
    (branch c k r q).tick (n, s) x =
      (n + if x = c then 1 else 0, if gate r k n (x = c) then q.tick s x else s) :=
  rfl

def depth : Probe α → ℕ
  | .count _ => 1
  | .branch _ _ _ q => q.depth + 1

def alphabet : Probe α → Finset α
  | .count c => {c}
  | .branch c _ _ q => insert c q.alphabet

def mass : (q : Probe α) → q.State → ℕ
  | .count _, s => s
  | .branch _ _ _ q, (n, s) => n + q.mass s

def run (q : Probe α) (w : List α) :=
  w.foldl q.tick q.start

@[simp]
theorem run_count (c : α) (w : List α) : (count c).run w = w.count c := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w x ih =>
    change ((w ++ [x]).foldl _ _) = _
    rw [List.foldl_append]
    change (count c).run w + (if x = c then 1 else 0) = _
    rw [ih, List.count_append]
    by_cases h : x = c <;> simp [h]

theorem tick_injective (q : Probe α) (x : α) : Function.Injective (fun s => q.tick s x) := by
  induction q with
  | count c =>
    intro a b h; simp [tick] at h; exact h
  | branch c k r q ih =>
    rintro ⟨a, s⟩ ⟨b, t⟩ h
    obtain ⟨ab, h⟩ := Prod.ext_iff.mp h
    simp [tick] at ab
    subst b
    congr 1
    by_cases g : gate r k a (x = c) <;> simp [tick, g] at h
    · exact ih h
    · exact h

theorem mass_tick (q : Probe α) (s : q.State) (x : α) :
    q.mass s ≤ q.mass (q.tick s x) ∧ (q.tick s x ≠ s → q.mass s < q.mass (q.tick s x)) := by
  induction q with
  | count c => by_cases e : x = c <;> simp [tick, mass, e]
  | branch c k r q ih =>
    obtain ⟨n, s⟩ := s
    obtain ⟨h, h'⟩ := ih s
    by_cases e : x = c
    · subst x
      cases g : gate r k n true <;> simp [mass, g]; omega
    · by_cases v : q.tick s x = s
      · cases g : gate r k n false <;> simp [mass, g, e, v]
      · have lt := h' v
        cases g : gate r k n false <;> simp [mass, g, e, h, lt]

theorem idle (q : Probe α) (s : q.State) (x : α) (h : x ∉ q.alphabet) : q.tick s x = s := by
  induction q with
  | count c =>
    simp [alphabet] at h; simp [tick, h]
  | branch c k r q ih =>
    obtain ⟨n, s⟩ := s
    simp [alphabet] at h
    simp [tick, h.1, ih s h.2]

theorem alphabet_card (q : Probe α) : q.alphabet.card ≤ q.depth := by
  induction q with
  | count => simp [alphabet, depth]
  | branch c k r q ih =>
    exact (card_insert_le ..).trans (by simpa [depth] using Nat.add_le_add_right ih 1)

private theorem before_fold (q : Probe α) (c : α) (k : ℕ) (r : Bool) (w : List α) (n : ℕ)
    (s : q.State) (le : n + w.count c ≤ k) :
    w.foldl (branch c k r q).tick (n, s) = (n + w.count c, if r then s else w.foldl q.tick s) := by
  induction w generalizing n s with
  | nil => cases r <;> simp [List.foldl]
  | cons x w ih =>
    by_cases e : x = c
    · subst x
      simp only [List.count_cons_self] at le ⊢
      have g : n < k := by omega
      cases r <;>
        simp [List.foldl, gate, g, show ¬k < n by omega, ih (n + 1) _ (by omega),
          Nat.add_right_comm] <;>
        omega
    · simp [e] at le
      have g : n ≤ k := by omega
      have en : (n < k || n == k) = true := by
        simp; omega
      cases r <;> simp [List.foldl, gate, e, show ¬k < n by omega, en, ih _ _ le]

private theorem after_fold (q : Probe α) (c : α) (k : ℕ) (r : Bool) (w : List α) (n : ℕ)
    (s : q.State) (gt : k < n) :
    w.foldl (branch c k r q).tick (n, s) = (n + w.count c, if r then w.foldl q.tick s else s) := by
  induction w generalizing n s with
  | nil => cases r <;> simp [List.foldl]
  | cons x w ih =>
    by_cases e : x = c <;> cases r <;>
      simp [List.foldl, gate, e, gt, show ¬n < k by omega, show n ≠ k by omega,
        ih (n + 1) _ (by omega), ih n _ gt, Nat.add_right_comm] <;>
      omega

/-- Exact execution on either side of the distinguished occurrence. -/
theorem run_branch (c : α) (L R : List α) (r : Bool) (q : Probe α) :
    (branch c (L.count c) r q).run (L ++ c :: R) =
      ((L ++ c :: R).count c, q.run (if r then R else L)) := by
  unfold run
  rw [List.foldl_append]
  change ((c :: R).foldl _ (L.foldl _ (0, q.start))) = _
  rw [before_fold q c (L.count c) r L 0 q.start (by simp)]
  cases r <;>
    simp [List.foldl, gate, after_fold _ _ _ _ _ _ _ (Nat.lt_succ_self _), Nat.add_comm,
      Nat.add_left_comm]

/-- Select the occurrence numbered k (starting at zero). -/
theorem cut_at_rank (w : List α) (c : α) (k : ℕ) (lt : k < w.count c) :
    ∃ L R, w = L ++ c :: R ∧ L.count c = k := by
  induction w generalizing k with
  | nil => simp at lt
  | cons x w ih =>
    by_cases e : x = c
    · subst x
      cases k with
      | zero => exact ⟨[], w, rfl, by simp⟩
      | succ k =>
        obtain ⟨L, R, eq, n⟩ := ih k (by simpa using lt)
        exact ⟨c :: L, R, by simp [eq], by simp [n]⟩
    · obtain ⟨L, R, eq, n⟩ := ih k (by simpa [List.count_cons, e, Ne.symm e] using lt)
      exact ⟨x :: L, R, by simp [eq], by simp [e, n]⟩

end Probe

end SeparatingWords.Quarter
