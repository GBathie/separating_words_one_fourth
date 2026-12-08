module

public import SeparatingWords.Tape
public import SeparatingWords.TimedIntervals

@[expose] public section

namespace SeparatingWords

open Finset

def stamped {α : Type*} (d : ℕ) : List (Option α) → List (Timed α)
  | [] => []
  | none :: xs => stamped (d + 1) xs
  | some a :: xs => (d + 1, a) :: stamped (d + 1) xs

theorem mem_stamped {α : Type*} (xs : List (Option α)) (d t : ℕ) (a : α) :
    (t, a) ∈ stamped d xs ↔ ∃ j, ∃ h : j < xs.length, t = d + j + 1 ∧ xs[j] = some a := by
  induction xs generalizing d t with
  | nil => simp [stamped]
  | cons c xs
    ih =>
    have rest :
      (∃ j, ∃ h : j < xs.length, t = d + 1 + j + 1 ∧ xs[j] = some a) ↔
        ∃ j, ∃ h : j < xs.length, t = d + (j + 1) + 1 ∧ xs[j] = some a := by
      simp [Nat.add_comm 1, Nat.add_assoc]
    cases c with
    | none =>
      rw [stamped, ih, rest]
      constructor
      · rintro ⟨j, hj, e, v⟩
        exact ⟨j + 1, by simpa using hj, e, v⟩
      · rintro ⟨j, hj, e, v⟩
        cases j with
        | zero => simp at v
        | succ j => exact ⟨j, by simpa using hj, e, v⟩
    | some b =>
      rw [stamped, List.mem_cons, ih, rest]
      constructor
      · rintro (e | ⟨j, hj, e, v⟩)
        · exact
            ⟨0, by simp, by simpa using congrArg Prod.fst e, by
              exact congrArg some (congrArg Prod.snd e).symm⟩
        · exact ⟨j + 1, by simpa using hj, e, v⟩
      · rintro ⟨j, hj, e, v⟩
        cases j with
        | zero => exact Or.inl (Prod.ext (by simpa using e) (by simpa [eq_comm] using v))
        | succ j => exact Or.inr ⟨j, by simpa using hj, e, v⟩

theorem sorted_stamped {α : Type*} (xs : List (Option α)) (d : ℕ) :
    (stamped d xs).Pairwise (fun i j => i.1 < j.1) := by
  induction xs generalizing d with
  | nil => simp [stamped]
  | cons c xs ih =>
    cases c with
    | none => exact ih _
    | some a =>
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih _⟩
      rintro ⟨t, b⟩ hb
      obtain ⟨j, _, e, _⟩ := (mem_stamped xs _ t b).mp hb
      change d + 1 < t
      omega

def streamWord {N k n} (S : ReportStream N k n) (q p : ℕ) : List (Timed (Descriptor q p)) :=
  List.ofFn (fun j : Fin N => (S.time j, tag q (S.time j), (S.time j : ZMod p)))

theorem streamWord_sorted {N k n} (S : ReportStream N k n) (q p : ℕ) (hk : k > 0) :
    (streamWord S q p).Pairwise (fun i j => i.1 < j.1) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j _ hj ij
  simpa only [streamWord, List.getElem_ofFn] using S.strict hk ij (by simpa [streamWord] using hj)

private theorem eq_of_sorted_times {α : Type*} (s t : List (Timed α))
    (ss : s.Pairwise (fun i j => i.1 < j.1)) (st : t.Pairwise (fun i j => i.1 < j.1))
    (same : ∀ a, a ∈ s ↔ a ∈ t) : s = t := by
  have nd (xs : List (Timed α)) (h : xs.Pairwise (fun i j => i.1 < j.1)) : xs.Nodup :=
    h.imp (fun {a b} lt eq => (ne_of_lt lt) (congrArg Prod.fst eq))
  have perm := (List.perm_ext_iff_of_nodup (nd s ss) (nd t st)).mpr same
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => (lt_asymm h₁ h₂).elim) ss st perm

/-- The timestamped raw DFA tape, with the time-zero report included iff
retained, is exactly the projected mathematical report stream. -/
theorem reader_stream {N k n q p} (S : ReportStream N k n) (hk : k > 0) (coprime : q.Coprime p)
    (w x : List Bool) (D : Finset (Descriptor q p))
    (endsEq : (range N).image S.time = insert 0 (ends w x)) :
    let realTape := (tape w (calendar coprime D) x).map (Option.map (realDescriptor coprime))
    let sentinel : Timed (Descriptor q p) := (0, none, 0)
    (if sentinel.2 ∈ D then [sentinel] else []) ++ stamped 0 realTape =
      retain D (streamWord S q p) := by
  classical
  dsimp only
  let tape' := (tape w (calendar coprime D) x).map (Option.map (realDescriptor coprime))
  let sent : Timed (Descriptor q p) := (0, none, 0)
  change (if sent.2 ∈ D then [sent] else []) ++ stamped 0 tape' = _
  apply eq_of_sorted_times
  · have st := sorted_stamped tape' 0
    by_cases keep : sent.2 ∈ D
    · simp only [keep, ↓reduceIte, List.singleton_append, List.pairwise_cons]
      refine ⟨fun z hz => ?_, st⟩
      obtain ⟨j, _, e, _⟩ := (mem_stamped tape' 0 z.1 z.2).mp hz
      change 0 < z.1
      omega
    · simpa [keep] using st
  · exact (streamWord_sorted S q p hk).filter _
  · rintro ⟨t, a⟩
    have inS :
      (t, a) ∈ streamWord S q p ↔ t ∈ insert 0 (ends w x) ∧ a = (tag q t, (t : ZMod p)) := by
      simp only [streamWord, List.mem_ofFn, ← endsEq, mem_image, mem_range]
      constructor
      · rintro ⟨j, e⟩
        obtain ⟨e₁, e₂⟩ := Prod.ext_iff.mp e
        change S.time j = t at e₁
        exact
          ⟨⟨j.val, j.isLt, e₁⟩, by
            rw [← e₁]; exact e₂.symm⟩
      · rintro ⟨⟨j, hj, rfl⟩, rfl⟩
        exact ⟨⟨j, hj⟩, rfl⟩
    have real :
      (t, a) ∈ stamped 0 tape' ↔ t ≠ 0 ∧ t ∈ ends w x ∧ a = (tag q t, (t : ZMod p)) ∧ a ∈ D := by
      rw [mem_stamped]
      constructor
      · rintro ⟨j, hj, e, out⟩
        have len : j < x.length := by simpa [tape', tape_length] using hj
        have hit := tape_emits coprime D w x j len
        change ((tape w (calendar coprime D) x).map _)[j] = _ at out
        rw [List.getElem_map, hit] at out
        split at out <;> simp_all
      · rintro ⟨pos, hw, rfl, hd⟩
        have lim := (end_iff.mp hw).1
        have i : t - 1 < x.length := by omega
        refine ⟨t - 1, by simpa [tape', tape_length] using i, by omega, ?_⟩
        simpa only [tape', List.getElem_map, show t - 1 + 1 = t by omega, hw, hd, and_self,
          ↓reduceIte] using tape_emits coprime D w x (t - 1) i
    simp only [retain, List.mem_filter, decide_eq_true_eq, inS, List.mem_append, real, mem_insert]
    by_cases zero : t = 0
    · subst t
      simp [sent, tag]
      grind
    · simp [sent, zero]
      grind

end SeparatingWords
