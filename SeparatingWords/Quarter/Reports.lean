module

public import SeparatingWords.Quarter.Splitter
public import SeparatingWords.ReportWindows

@[expose] public section

namespace SeparatingWords.Quarter

open Finset Classical

/-- A splitter in every subinterval has bounded local multiplicity. -/
def Splittable {α : Type*} [DecidableEq α] [Inhabited α] (V : List α) (r : ℕ) : Prop :=
  ∀ a l,
    0 < l →
      a + l ≤ V.length →
      ∃ i ∈ Ico (a + l / 4) (a + l - l / 4),
        ((Ico a (a + l)).filter (fun j => letterAt V j = letterAt V i)).card ≤ r

/-- Starting with the two streams of the preliminary construction, produce
an actual discrepant timed descriptor word at the harmonic clock size. -/
theorem report_word :
    ∃ C : ℝ,
      0 < C ∧
        ∀ {N k n h q a m : ℕ} (X Y : ReportStream N k n) (Q : ℕ → Option (ZMod q))
          (t u b cutoff : ℕ),
          0 < k →
            0 < n →
            0 < m →
            n ≤ u ^ 2 * (k * h) →
            (n + 1) ^ 2 < 2 ^ b →
            poolThreshold ≤ t →
            Real.log n ≤ Real.log 2 * t →
            X.time a = Y.time a →
            a ∈ copies (tag q ∘ X.time) Q N m →
            a ∉ copies (tag q ∘ Y.time) Q N m →
            Separated (k * h) ((copies (tag q ∘ X.time) Q N m).image X.time) →
            Separated (k * h) ((copies (tag q ∘ Y.time) Q N m).image Y.time) →
            ∃ (f : ℕ → ℕ) (p : ℕ) (V : List (Descriptor q p)) (want : ℕ → ℤ),
              Nat.Prime p ∧
                cutoff < p ∧
                (p : ℝ) ≤
                  C * (1 + cutoff + (u * b + 3 + 8 * m * (1 + Real.log m)) * Real.log (n + 1)) ∧
                (∀ j < m - 1, Nat.Prime (f j) ∧ t < f j ∧ f j ≤ 16 * t) ∧
                V.length = m ∧
                Splittable V (2 * ((2 * N).log2 + 1)) ∧
                (starts (streamWord X q p) m (fullTest V f want)).card ≠
                  (starts (streamWord Y q p) m (fullTest V f want)).card := by
  classical
  obtain ⟨C, hC, clock⟩ := harmonic_clock
  refine ⟨C, hC, fun {N k n h q a m} X Y Q t u b cut hk hn hm deg amp T logn same hx hy sx sy => ?_⟩
  let time := reportTime X Y
  let d : ReportId := (false, a)
  let ids := candidates X Y Q m
  let A := ids false
  let B := ids true
  let ref := time d
  let start (i : ReportId) := time i 0
  obtain ⟨dd, unique, inj, mono, sep, bnd, gap⟩ := candidate_data X Y Q hk same hx hy sx sy
  obtain ⟨f, primes, neq, sa, sb, raw, few⟩ :=
    filtered_starts A B time d m n (k * h) t hm T logn dd unique (sep false) (sep true) bnd gap
  let pass (i : ReportId) := range (m - 1) ⊆ gapTests m f (time i) ref
  let X' := (A.filter pass).image start
  let Y' := (B.filter pass).image start
  obtain ⟨j, hj, hz⟩ := separated_moment X' Y' hn raw neq sa sb deg amp
  let z := (∑ i ∈ X', (i : ℤ) ^ j) - ∑ i ∈ Y', (i : ℤ) ^ j
  have zpos : 0 < z.natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hz)
  obtain ⟨p, hp, pc, avoid, localClock, size⟩ :=
    clock ref m n cut z.natAbs mono (bnd d (mem_union_left _ dd)) zpos
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨r, dr⟩ :=
    phase_of_moment X' Y' j p (fun h => avoid (by simpa using Int.natAbs_dvd_natAbs.mpr h))
  obtain ⟨v, dv⟩ :=
    discrepant_profile hm (A.filter pass) (B.filter pass) time ((inj false).mono (filter_subset ..))
      ((inj true).mono (filter_subset ..)) r dr
  let V := List.ofFn (fun j : Fin m => (Q j, v j))
  have len : V.length = m := by simp [V]
  let hit (i : ReportId) := descriptors q p (time i) m = V ∧ pass i
  have eq (s : Bool) :
    (reportIds s N m).filter hit =
      ((ids s).filter pass).filter (fun i => (fun j : Fin m => (time i j : ZMod p)) = v) := by
    ext i
    simp only [hit, ids, candidates, mem_filter, V, descriptor_match, time]
    tauto
  have diff : ((reportIds false N m).filter hit).card ≠ ((reportIds true N m).filter hit).card := by
    rw [eq, eq]; exact dv
  have existsHit : ∃ s i, i ∈ (reportIds s N m).filter hit := by
    by_contra! h
    have empty s := eq_empty_iff_forall_notMem.mpr (h s)
    exact diff (by rw [empty false, empty true])
  obtain ⟨s, i, hi⟩ := existsHit
  have member : i ∈ ids s := (mem_filter.mp (mem_filter.mp (eq s ▸ hi)).1).1
  have inBoth : i ∈ A ∪ B := by
    cases s <;>
      first
      | exact mem_union_left _ member
      | exact mem_union_right _ member
  obtain ⟨realized, passes⟩ := (mem_filter.mp hi).2
  let cuts := (range (m - 1)).filter (fun j => gapDiff (time i) ref j ≠ 0)
  have cutCount : cuts.card ≤ (2 * N).log2 := by
    have sizes s : (ids s).card ≤ N :=
      calc
        _ ≤ (reportIds s N m).card := card_filter_le ..
        _ ≤ (({s} : Finset Bool) ×ˢ range N).card := card_filter_le ..
        _ = _ := by simp
    have h := (few i inBoth passes).trans (card_union_le A B)
    change 2 ^ cuts.card ≤ (ids false).card + (ids true).card at h
    have h' : 2 ^ cuts.card ≤ 2 * N := by
      have := sizes true; have := sizes false; omega
    by_contra! bad
    exact
      (Nat.not_lt_of_le h')
        ((Nat.log2_lt
              (by
                intro e; rw [e] at h'; simp at h')).mp
          bad)
  have split : Splittable V (2 * ((2 * N).log2 + 1)) := by
    let lab j := (tag q (time i j), (time i j : ZMod p))
    have label j (hj : j < m) : letterAt V j = lab j := by
      rw [← realized, letterAt_eq (by simpa [descriptors] using hj)]
      simp [lab, descriptors]
    intro a l hl room
    rw [len] at room
    have step z (hz : z + 1 < m) (clean : z ∉ cuts) :
      (time i (z + 1) : ZMod p) - ref (z + 1) = (time i z : ZMod p) - ref z := by
      have e : gapDiff (time i) ref z = 0 := by
        by_contra ne
        exact clean (mem_filter.mpr ⟨mem_range.mpr (by omega), ne⟩)
      have mod := congrArg (fun z : ℤ => (z : ZMod p)) e
      simp only [gapDiff, Int.cast_sub, Int.cast_natCast, Int.cast_zero] at mod
      linear_combination mod
    obtain ⟨j, hmid, count⟩ :=
      central_splitter ref (time i) lab p m cuts mono localClock step
        (fun _ _ h => congrArg Prod.snd h) a l hl room
    refine ⟨j, hmid, ?_⟩
    have jm : j < m := by
      have := (mem_Ico.mp hmid).2; omega
    have sameSet :
      ((Ico a (a + l)).filter (fun u => letterAt V u = letterAt V j)) =
        ((Ico a (a + l)).filter (fun u => lab u = lab j)) := by
      ext u
      simp only [mem_filter, and_congr_right_iff]
      intro hu
      rw [label j jm, label u ((mem_Ico.mp hu).2.trans_le room)]
    rw [sameSet]
    omega
  have zsize : z.natAbs ≤ (n + 1) ^ (j + 1) := moment_size X' Y' n j raw
  have lsize :=
    Real.log_le_log (show (0 : ℝ) < z.natAbs by exact_mod_cast zpos)
      (show (z.natAbs : ℝ) ≤ ((n : ℝ) + 1) ^ (j + 1) by exact_mod_cast zsize)
  rw [Real.log_pow] at lsize
  have hs :
    (p : ℝ) ≤ C * (1 + cut + (u * b + 3 + 8 * m * (1 + Real.log m)) * Real.log (n + 1)) := by
    apply size.trans (mul_le_mul_of_nonneg_left _ hC.le)
    have e : (j : ℝ) + 1 ≤ (u : ℝ) * b + 3 := by exact_mod_cast (show j + 1 ≤ u * b + 3 by omega)
    push_cast at lsize
    nlinarith only [lsize,
      mul_le_mul_of_nonneg_right e
        (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n] : 1 ≤ (n : ℝ) + 1))]
  refine ⟨f, p, V, (fun j => ((ref (j + 1) : ℤ) - ref j) % f j), hp, pc, hs, primes, len, split, ?_⟩
  simpa only [hit, pass, ref, time, d, Bool.false_eq_true, ite_false, ite_true,
    report_windows X Y false V len f (reportTime X Y (false, a)),
    report_windows X Y true V len f (reportTime X Y (false, a))] using diff

end SeparatingWords.Quarter
