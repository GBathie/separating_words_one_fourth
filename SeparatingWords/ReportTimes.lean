module

public import SeparatingWords.Clocks
public import SeparatingWords.Occurrence
public import SeparatingWords.Reports

@[expose] public section

namespace SeparatingWords

open Finset

noncomputable def ReportStream.ofFinset (S : Finset ℕ) {n k : ℕ} (sent : 0 ∈ S)
    (bounds : ∀ t ∈ S, t ≤ n) (sep : Separated k S) : ReportStream S.card k n
    where
  time i := if h : i < S.card then S.orderEmbOfFin rfl ⟨i, h⟩ else 0
  zero := by
    have pos := card_pos.mpr ⟨_, sent⟩
    simp [pos, orderEmbOfFin_zero, min'_eq_iff, sent]
  gap i hi := by
    have hj : i < S.card := by omega
    simp only [hj, hi, ↓reduceDIte]
    apply sep _ (orderEmbOfFin_mem ..) _ (orderEmbOfFin_mem ..)
    exact
      (S.orderEmbOfFin rfl).strictMono
        (show (⟨i, hj⟩ : Fin S.card) < ⟨i + 1, hi⟩ by exact Nat.lt_succ_self _)
  bound i hi := by simpa [hi] using bounds _ (S.orderEmbOfFin_mem rfl ⟨i, hi⟩)

theorem stream_values (S : Finset ℕ) {n k} (sent : 0 ∈ S) (bounds : ∀ t ∈ S, t ≤ n)
    (sep : Separated k S) :
    (range S.card).image (ReportStream.ofFinset S sent bounds sep).time = S := by
  ext t
  constructor
  · intro ht
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
    simp [ReportStream.ofFinset, mem_range.mp hi]
  · intro ht
    have hi : t ∈ Set.range (S.orderEmbOfFin rfl) := by simpa using ht
    obtain ⟨i, rfl⟩ := hi
    exact mem_image.mpr ⟨i.val, mem_range.mpr i.isLt, by simp [ReportStream.ofFinset, i.isLt]⟩

theorem sentinel_separated {w x : List Bool} {k : ℕ} (len : k ≤ w.length)
    (sep : Separated k (ends w x)) : Separated k (insert 0 (ends w x)) := by
  intro i hi j hj lt
  have jmem : j ∈ ends w x := (mem_insert.mp hj).resolve_left (by omega)
  rcases mem_insert.mp hi with rfl | hm
  · have := (end_iff.mp jmem).2.length_le
    simp only [List.length_take] at this
    omega
  · exact sep _ hm _ jmem lt

/-- For distinct equal-size timestamp lists, a logarithmic prime and a
short second marker give a designated start exclusive to one input and
kh-separated raw starts on each input. -/
theorem second_marker :
    ∃ C : ℝ,
      0 < C ∧
        ∀ {N k n h : ℕ} (X Y : ReportStream N k n),
          0 < k →
            0 < h →
            (∃ i < N, X.time i ≠ Y.time i) →
            ∃ (q : ℕ) (Q : ℕ → Option (ZMod q)) (a m : ℕ),
              Nat.Prime q ∧
                (q : ℝ) ≤ C * (1 + Real.log (n + 1)) ∧
                0 < m ∧
                m ≤ 2 * h ∧
                a + m ≤ N ∧
                X.time a = Y.time a ∧
                (a ∈ copies (tag q ∘ X.time) Q N m ↔ a ∉ copies (tag q ∘ Y.time) Q N m) ∧
                Separated (k * h) ((copies (tag q ∘ X.time) Q N m).image X.time) ∧
                Separated (k * h) ((copies (tag q ∘ Y.time) Q N m).image Y.time) := by
  classical
  obtain ⟨C, hC, avoid⟩ := bounded_prime_avoiding
  refine ⟨C, hC, fun {N k n h} X Y hk hh ex => ?_⟩
  let d := Nat.find ex
  have ⟨hd, diff⟩ := Nat.find_spec ex
  change d < N at hd
  change X.time d ≠ Y.time d at diff
  have common (i) (hi : i < d) : X.time i = Y.time i := by
    by_contra hn
    exact Nat.find_min ex hi ⟨by omega, hn⟩
  let z := (X.time d : ℤ) - Y.time d
  have nz : z ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast diff)
  obtain ⟨q, hq, _, good, size⟩ := avoid z.natAbs 0 (Int.natAbs_pos.mpr nz)
  have zsize : z.natAbs ≤ n + 1 := by
    dsimp [z]; have := X.bound d hd; have := Y.bound d hd; omega
  have logle :=
    Real.log_le_log (show (0 : ℝ) < z.natAbs by exact_mod_cast Int.natAbs_pos.mpr nz)
      (show (z.natAbs : ℝ) ≤ n + 1 by exact_mod_cast zsize)
  obtain ⟨Q, a, m, mp, ms, win, te, side, sx, sy⟩ :=
    report_pattern X Y hk hh hd common (label_diff _ _ _ good)
  refine
    ⟨q, Q, a, m, hq, ?_, mp, ms, win, te, side,
      separated_start_times X _ (fun i hi => (mem_copies.mp hi).1) sx,
      separated_start_times Y _ (fun i hi => (mem_copies.mp hi).1) sy⟩
  simp only [Nat.cast_zero, add_zero] at size
  exact size.trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)

end SeparatingWords
