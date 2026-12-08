module

public import SeparatingWords.Count
public import SeparatingWords.ReportTimes

@[expose] public section

/-! The first marker either gives a small separator immediately or produces two separated report streams. -/

namespace SeparatingWords

open Finset

/-- All data for the second-marker branch, with the original binary inputs
and the real marker end sets retained in the statement. -/
structure Prepared (x y : List Bool) (n k h : ℕ) (C : ℝ) where
  marker : List Bool
  marker_length : marker.length = 2 * k
  N : ℕ
  X : ReportStream N k n
  Y : ReportStream N k n
  xEnds : (range N).image X.time = insert 0 (ends marker x)
  yEnds : (range N).image Y.time = insert 0 (ends marker y)
  q : ℕ
  prime : Nat.Prime q
  small : (q : ℝ) ≤ C * (1 + Real.log (n + 1))
  Q : ℕ → Option (ZMod q)
  a : ℕ
  m : ℕ
  mpos : 0 < m
  msize : m ≤ 2 * h
  room : a + m ≤ N
  common : X.time a = Y.time a
  designated : a ∈ copies (tag q ∘ X.time) Q N m ↔ a ∉ copies (tag q ∘ Y.time) Q N m
  sepX : Separated (k * h) ((copies (tag q ∘ X.time) Q N m).image X.time)
  sepY : Separated (k * h) ((copies (tag q ∘ Y.time) Q N m).image Y.time)

private theorem ordered_stream (S : Finset ℕ) (N n k : ℕ) (card : S.card = N) (sent : 0 ∈ S)
    (bounds : ∀ t ∈ S, t ≤ n) (sep : Separated k S) :
    ∃ Z : ReportStream N k n, (range N).image Z.time = S := by
  subst N
  exact ⟨_, stream_values S sent bounds sep⟩

/-- For every pair, the early mismatch or unequal report-count branch
already gives a separator, or the two separated report streams exist. -/
theorem prepare :
    ∃ C : ℝ,
      0 < C ∧
        ∀ (x y : List Bool) (n k h : ℕ),
          x.length = n →
            y.length = n →
            x ≠ y →
            0 < k →
            0 < h →
            SeparatesWithin x y (C * (1 + k) * (1 + Real.log (n + 1))) ∨
              Nonempty (Prepared x y n k h C) := by
  classical
  obtain ⟨C₀, hC₀, counter⟩ := marker_count_separator
  obtain ⟨C₁, hC₁, second⟩ := second_marker
  let C := 4 + 2 * C₀ + C₁
  refine
    ⟨C, by
      dsimp [C]; positivity, fun x y n k h xn yn ne hk hh => ?_⟩
  have logs : 1 ≤ 1 + Real.log ((n : ℝ) + 1) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ n + 1 by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  obtain early | ⟨w, t, wl, tn, sx, sy, different, _⟩ := first_marker x y k hk (xn.trans yn.symm) ne
  · obtain ⟨i, small, ix, ine⟩ := early
    have iy : i < y.length := by omega
    have sep := bit_separator x y i ix iy (by simpa [letterAt_eq ix, letterAt_eq iy] using ine)
    left
    apply sep.mono
    have reali : (i : ℝ) < 2 * k := by exact_mod_cast small
    have ck : 4 * (1 + (k : ℝ)) ≤ C * (1 + k) := by
      dsimp [C]; gcongr; linarith
    have pos : 0 ≤ C * (1 + (k : ℝ)) := by
      dsimp [C]; positivity
    linarith [mul_le_mul_of_nonneg_left logs pos]
  have wn : w ≠ [] := by
    intro e; simp [e] at wl; omega
  by_cases count : (ends w x).card = (ends w y).card
  · right
    let A := insert 0 (ends w x)
    let B := insert 0 (ends w y)
    have not0 (z : List Bool) : 0 ∉ ends w z := by
      intro h
      have e := (end_iff.mp h).2.length_le
      simp [wl] at e
      omega
    have cards : B.card = A.card := by simp [A, B, not0, count]
    have bounds (z : List Bool) (len : z.length = n) (u : ℕ) (hu : u ∈ insert 0 (ends w z)) :
      u ≤ n := by
      rcases mem_insert.mp hu with rfl | hu
      · omega
      · exact len ▸ (end_iff.mp hu).1
    obtain ⟨X, hX⟩ :=
      ordered_stream A A.card n k rfl (mem_insert_self ..) (bounds x xn)
        (sentinel_separated (by omega : k ≤ w.length) sx)
    obtain ⟨Y, hY⟩ :=
      ordered_stream B A.card n k cards (mem_insert_self ..) (bounds y yn)
        (sentinel_separated (by omega : k ≤ w.length) sy)
    have ex : ∃ i < A.card, X.time i ≠ Y.time i := by
      by_contra! hEq
      have e : (range A.card).image X.time = (range A.card).image Y.time :=
        image_congr (fun i hi => hEq i (mem_range.mp hi))
      rw [hX, hY] at e
      have ze : t ≠ 0 := by
        intro h; simp [h, not0] at different
      have ht : t ∈ A ↔ t ∈ B := e ▸ Iff.rfl
      simp [A, B, ze] at ht
      tauto
    obtain ⟨q, Q, a, m, pr, small, mp, ms, room, eq, side, sa, sb⟩ := second X Y hk hh ex
    exact
      ⟨⟨w, wl, A.card, X, Y, hX, hY, q, pr,
          small.trans
            (mul_le_mul_of_nonneg_right
              (by
                dsimp [C]; linarith)
              (by linarith)),
          Q, a, m, mp, ms, room, eq, side, sa, sb⟩⟩
  · left
    apply (counter _ _ _ n wn xn.le yn.le count).mono
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    rw [wl]; push_cast
    dsimp [C]
    nlinarith [mul_nonneg hC₁.le (Nat.cast_nonneg (α := ℝ) k), Nat.cast_nonneg (α := ℝ) k]

/-- Interchange the streams when the designated copy belongs to the second word. -/
def Prepared.swap {x y n k h C} (d : Prepared x y n k h C) : Prepared y x n k h C :=
  ⟨d.marker, d.marker_length, d.N, d.Y, d.X, d.yEnds, d.xEnds, d.q, d.prime, d.small, d.Q, d.a, d.m,
    d.mpos, d.msize, d.room, d.common.symm,
    (by
      have := d.designated; tauto),
    d.sepY, d.sepX⟩

theorem Prepared.length_bound {x y n k h C} (Z : Prepared x y n k h C) (hk : k > 0) :
    Z.N ≤ n + 1 := by
  have inj : Set.InjOn Z.X.time (↑(range Z.N) : Set ℕ) := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with l | e | l
    · exact (ne_of_lt (Z.X.strict hk l (mem_range.mp hj)) eq).elim
    · exact e
    · exact (ne_of_lt (Z.X.strict hk l (mem_range.mp hi)) eq.symm).elim
  have incl : (range Z.N).image Z.X.time ⊆ range (n + 1) := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
    exact mem_range.mpr (Nat.lt_succ_of_le (Z.X.bound _ (mem_range.mp hi)))
  simpa only [card_image_of_injOn inj, card_range] using card_le_card incl

end SeparatingWords
