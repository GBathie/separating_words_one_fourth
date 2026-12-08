module

public import SeparatingWords.Quarter.Probe
public import SeparatingWords.Quarter.Reports

@[expose] public section

namespace SeparatingWords.Quarter

open Finset
variable {α : Type*} [DecidableEq α] [Inhabited α]

/-- Express the central split directly in the coordinates of a factor. -/
private theorem split_factor {V : List α} {r : ℕ} (split : Splittable V r) (P W S : List α)
    (word : V = P ++ W ++ S) (pos : W ≠ []) :
    ∃ (L R : List α) (c : α),
      W = L ++ c :: R ∧
        W.count c ≤ r ∧ 2 * L.length ^ 3 ≤ W.length ^ 3 ∧ 2 * R.length ^ 3 ≤ W.length ^ 3 := by
  have room : P.length + W.length ≤ V.length := by simp [word]
  obtain ⟨i, hi, small⟩ := split P.length W.length (List.length_pos_iff.mpr pos) room
  obtain ⟨lo, up⟩ := mem_Ico.mp hi
  let j := i - P.length
  have jm : j < W.length := by
    dsimp [j]; omega
  have li (u : ℕ) (hu : u < W.length) : letterAt V (P.length + u) = W[u] := by
    rw [word,
      letterAt_eq
        (by
          simp; omega),
      List.getElem_append_left
        (by
          simp; omega),
      List.getElem_append_right (by omega)]
    simp
  have ij : P.length + j = i := by
    dsimp [j]; omega
  let c := W[j]
  have ci : letterAt V i = c := ij ▸ li j jm
  have cap : W.count c ≤ r := by
    have ofFn : W = List.ofFn (fun j : Fin W.length => W[j.val]) := by simp
    rw [ofFn, List.count_ofFn]
    apply le_trans _ small
    apply card_le_card_of_injOn (fun (u : Fin W.length) => P.length + u.val)
    · intro u hu
      apply mem_filter.mpr
      exact
        ⟨mem_Ico.mpr ⟨Nat.le_add_right .., Nat.add_lt_add_left u.isLt _⟩,
          (li u u.isLt).trans ((mem_filter.mp hu).2.trans ci.symm)⟩
    · intro x _ y _ e; exact Fin.ext (Nat.add_left_cancel e)
  refine ⟨W.take j, W.drop (j + 1), c, ?_, cap, ?_, ?_⟩
  · dsimp [c]; rw [List.getElem_cons_drop jm, List.take_append_drop]
  all_goals
    simp only [List.length_take, List.length_drop, min_eq_left jm.le]
    have shrink (v : ℕ) (h : 4 * v ≤ 3 * W.length) : 2 * v ^ 3 ≤ W.length ^ 3 := by
      have := Nat.pow_le_pow_left h 3
      simp only [mul_pow] at this
      norm_num at this
      omega
    apply shrink
    dsimp [j] at *
    omega

/-- Every unequal word is rejected by an injective counter program.
The depth bounds the number of observable letters; the mass bounds the
number of state changes on every run with the designated final state. -/
theorem distinguish_factor {V : List α} {r : ℕ} (split : Splittable V r) (d : ℕ) (P W S Z : List α)
    (word : V = P ++ W ++ S) (size : W.length ^ 3 < 2 ^ d) (ne : W ≠ Z) :
    ∃ q : Probe α, q.depth ≤ d + 1 ∧ q.mass (q.run W) ≤ r * (d + 1) ∧ q.run W ≠ q.run Z := by
  induction d generalizing P W S Z with
  | zero =>
    have w0 : W = [] :=
      List.length_eq_zero_iff.mp
        (by
          norm_num at size; simpa using size)
    subst W
    cases Z with
    | nil => exact (ne rfl).elim
    | cons c z => exact ⟨.count c, by simp [Probe.depth], by simp [Probe.mass], by simp⟩
  | succ d ih =>
    by_cases w0 : W = []
    · subst W
      cases Z with
      | nil => exact (ne rfl).elim
      | cons c z => exact ⟨.count c, by simp [Probe.depth], by simp [Probe.mass], by simp⟩
    obtain ⟨L, R, c, decomp, cap, lhs, rhs⟩ := split_factor split P W S word w0
    by_cases same : W.count c = Z.count c
    · have klt : L.count c < Z.count c := by
        rw [← same, decomp]; simp
      obtain ⟨L', R', zword, rank⟩ := Probe.cut_at_rank Z c _ klt
      have recur (side : Bool) (U U' P' S' : List α) (ctx : V = P' ++ U ++ S')
        (le : 2 * U.length ^ 3 ≤ W.length ^ 3) (neq : U ≠ U') (si : (if side then R else L) = U)
        (si' : (if side then R' else L') = U') :
        ∃ q : Probe α,
          q.depth ≤ d + 1 + 1 ∧ q.mass (q.run W) ≤ r * (d + 1 + 1) ∧ q.run W ≠ q.run Z := by
        obtain ⟨q, depth, growth, diff⟩ :=
          ih P' U S' U' ctx
            (by
              rw [pow_succ (2 : ℕ) d] at size; omega)
            neq
        let z := Probe.branch c (L.count c) side q
        have wx : z.run W = (W.count c, q.run U) := by
          rw [decomp]; exact (Probe.run_branch ..).trans (by rw [si])
        have wy : z.run Z = (Z.count c, q.run U') := by
          dsimp [z]; rw [zword, ← rank, Probe.run_branch, si']
        refine ⟨z, Nat.succ_le_succ depth, ?_, ?_⟩
        · rw [wx]
          change W.count c + q.mass (q.run U) ≤ _
          rw [Nat.mul_add, Nat.mul_one]; omega
        · intro e; rw [wx, wy] at e; exact diff (congrArg Prod.snd e)
      by_cases left : L = L'
      · apply
          recur true R R' (P ++ L ++ [c]) S (by simp [word, decomp, List.append_assoc]) rhs _ rfl
            rfl
        intro e; exact ne (by simp [decomp, zword, left, e])
      · exact
          recur false L L' P (c :: R ++ S) (by simp [word, decomp, List.append_assoc]) lhs left rfl
            rfl
    · refine ⟨.count c, by simp [Probe.depth], ?_, by simpa using same⟩
      change ((Probe.count c).run W : ℕ) ≤ _
      rw [Probe.run_count]
      exact cap.trans (Nat.le_mul_of_pos_right _ (by omega))

theorem small_probe {V : List α} {r : ℕ} (split : Splittable V r) (Z : List α) (ne : V ≠ Z) :
    ∃ q : Probe α,
      q.depth ≤ 3 * (V.length.log2 + 1) + 1 ∧
        q.mass (q.run V) ≤ r * (3 * (V.length.log2 + 1) + 1) ∧ q.run V ≠ q.run Z := by
  apply distinguish_factor split _ [] V [] Z (by simp) _ ne
  have lt : V.length < 2 ^ (V.length.log2 + 1) := by
    by_cases e : V.length = 0
    · simp [e]
    · exact (Nat.log2_lt e).mp (by omega)
  rw [Nat.mul_comm 3, pow_mul]
  exact Nat.pow_lt_pow_left lt (by decide)

/-- A cheap program changes state at any specified occurrence. Omitting that
occurrence would otherwise give the same run on the shorter word. -/
theorem address_probe {V : List α} {r : ℕ} (split : Splittable V r) (L R : List α) (c : α)
    (eq : V = L ++ c :: R) :
    ∃ q : Probe α,
      q.depth ≤ 3 * (V.length.log2 + 1) + 1 ∧
        q.mass (q.run V) ≤ r * (3 * (V.length.log2 + 1) + 1) ∧ q.tick (q.run L) c ≠ q.run L := by
  obtain ⟨q, d, m, ne⟩ :=
    small_probe split (L ++ R)
      (by
        intro h; rw [eq] at h; simpa using congrArg List.length h)
  refine ⟨q, d, m, fun idle => ne ?_⟩
  rw [eq]
  simp only [Probe.run, List.foldl_append, List.foldl_cons]
  exact congrArg (fun s => R.foldl q.tick s) idle

end SeparatingWords.Quarter
