module

public import Mathlib.Data.ZMod.Basic
public import SeparatingWords.Markers
public import SeparatingWords.Moments

@[expose] public section

namespace SeparatingWords

open Finset

/-- A sorted report stream including the special timestamp zero. -/
structure ReportStream (N k n : ℕ) where
  time : ℕ → ℕ
  zero : time 0 = 0
  gap : ∀ i, i + 1 < N → time i + k ≤ time (i + 1)
  bound : ∀ i < N, time i ≤ n

theorem ReportStream.span {N k n} (S : ReportStream N k n) {i j : ℕ} (le : i ≤ j) (hj : j < N) :
    S.time i + k * (j - i) ≤ S.time j := by
  induction j, le using Nat.le_induction with
  | base => simp
  | succ j le ih =>
    have old := ih (by omega)
    have next := S.gap j hj
    rw [show j + 1 - i = j - i + 1 by omega, Nat.mul_succ]
    omega

theorem ReportStream.strict {N k n} (S : ReportStream N k n) (hk : k > 0) {i j : ℕ} (lt : i < j)
    (hj : j < N) : S.time i < S.time j := by
  have := S.span lt.le hj
  have pos := Nat.mul_pos hk (Nat.sub_pos_of_lt lt)
  omega

def tag (q t : ℕ) : Option (ZMod q) :=
  if t = 0 then none else some t

noncomputable def copies {α : Type*} [DecidableEq α] (stream pattern : ℕ → α) (N m : ℕ) :
    Finset ℕ := by
  classical exact (range N).filter (fun a => a + m ≤ N ∧ OccursAt stream pattern m a)

theorem mem_copies {α : Type*} [DecidableEq α] {stream pat : ℕ → α} {N m a : ℕ} :
    a ∈ copies stream pat N m ↔ a < N ∧ a + m ≤ N ∧ OccursAt stream pat m a := by
  classical simp [copies]

theorem label_diff (x y p : ℕ) (good : ¬p ∣ ((x : ℤ) - y).natAbs) : tag p x ≠ tag p y := by
  intro eq
  have ph : (x : ZMod p) = y := by
    unfold tag at eq
    split at eq <;> split at eq <;> simp_all
  have zero : (((x : ℤ) - y : ℤ) : ZMod p) = 0 := by
    push_cast; exact sub_eq_zero.mpr ph
  exact
    good
      (by simpa using Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zero))

/-- Pick one of two unequal labels and its context. In the short-prefix
case the pattern includes the sentinel and therefore has only one possible
start per input. In the interior case its occurrences are h-separated. -/
theorem report_pattern {N k n h q d : ℕ} (X Y : ReportStream N k n) (hk : 0 < k) (hh : 0 < h)
    (hd : d < N) (eq : ∀ j < d, X.time j = Y.time j) (diff : tag q (X.time d) ≠ tag q (Y.time d)) :
    ∃ (Q : ℕ → Option (ZMod q)) (a m : ℕ),
      0 < m ∧
        m ≤ 2 * h ∧
        a + m ≤ N ∧
        X.time a = Y.time a ∧
        (a ∈ copies (tag q ∘ X.time) Q N m ↔ a ∉ copies (tag q ∘ Y.time) Q N m) ∧
        Separated h (copies (tag q ∘ X.time) Q N m) ∧
        Separated h (copies (tag q ∘ Y.time) Q N m) := by
  have dpos : 0 < d := by
    by_contra! h
    have e : d = 0 := Nat.eq_zero_of_le_zero h
    exact diff (by rw [e, X.zero, Y.zero])
  let a := d + 1 - 2 * h
  let m := d + 1 - a
  have asum : a + m = d + 1 := by
    dsimp [a, m]; omega
  have mpos : 0 < m := by
    dsimp [m, a]; omega
  have msize : m ≤ 2 * h := by
    dsimp [m, a]; omega
  have apos : a < d := by
    dsimp [a]; omega
  let sx := tag q ∘ X.time
  let sy := tag q ∘ Y.time
  let px j := sx (a + j)
  let py j := sy (a + j)
  have last : px (m - 1) ≠ py (m - 1) := by
    simpa [px, py, sx, sy, show a + (m - 1) = d by omega] using diff
  have uniqueSide {u v : ℕ → Option (ZMod q)} (e : u d ≠ v d) :
    a ∈ copies u (fun j => u (a + j)) N m ∧ a ∉ copies v (fun j => u (a + j)) N m := by
    refine ⟨mem_copies.mpr ⟨by omega, by omega, fun _ _ => rfl⟩, fun hc => ?_⟩
    have mis := (mem_copies.mp hc).2.2 (m - 1) (by omega)
    change v (a + (m - 1)) = u (a + (m - 1)) at mis
    rw [show a + (m - 1) = d by omega] at mis
    exact e mis.symm
  have select : ∃ Q, (Q = px ∨ Q = py) ∧ (∀ p < h, ¬PeriodOn Q m p ∨ a = 0) := by
    by_cases zero : a = 0
    · exact ⟨px, Or.inl rfl, fun _ _ => Or.inr zero⟩
    have len : m = 2 * h := by
      dsimp [m, a] at *; omega
    have c j (hj : j < 2 * h - 1) : px j = py j := by exact congrArg (tag q) (eq (a + j) (by omega))
    rw [len] at last
    rcases high_period_extension hh c last with hi | hi
    · exact ⟨px, Or.inl rfl, fun p hp => Or.inl (len ▸ hi p hp)⟩
    · exact ⟨py, Or.inr rfl, fun p hp => Or.inl (len ▸ hi p hp)⟩
  obtain ⟨Q, side, hi⟩ := select
  have sep (S : ReportStream N k n) : Separated h (copies (tag q ∘ S.time) Q N m) := by
    intro b hb c hc bc
    obtain ⟨_, _, bo⟩ := mem_copies.mp hb
    obtain ⟨cN, _, co⟩ := mem_copies.mp hc
    by_cases zero : a = 0
    · have label : Q 0 = none := by
        rcases side with rfl | rfl <;> simp [px, py, sx, sy, zero, X.zero, Y.zero, tag]
      have positive := S.strict hk (show 0 < c by omega) cN
      rw [S.zero] at positive
      have impossible := co 0 mpos
      simp [label, tag, positive.ne'] at impossible
    · exact occurrences_separated (fun p hp => (hi p hp).resolve_right zero) bo co bc
  refine ⟨Q, a, m, mpos, msize, by omega, eq _ apos, ?_, sep X, sep Y⟩
  rcases side with rfl | rfl
  · have sel := uniqueSide (u := sx) (v := sy) diff
    exact iff_of_true sel.1 sel.2
  · have sel := uniqueSide (u := sy) (v := sx) (Ne.symm diff)
    exact iff_of_false sel.2 (not_not_intro sel.1)

theorem separated_start_times {N k n h : ℕ} (S : ReportStream N k n) (starts : Finset ℕ)
    (valid : ∀ i ∈ starts, i < N) (separated : Separated h starts) :
    Separated (k * h) (starts.image S.time) := by
  intro x hx y hy xy
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
  have ij : i < j := by
    by_contra! le
    have := S.span le (valid i hi)
    omega
  have dist := separated i hi j hj ij
  have raw := S.span ij.le (valid j hj)
  have := Nat.mul_le_mul_left k (show h ≤ j - i by omega)
  omega

end SeparatingWords
