module

public import SeparatingWords.Survivors
public import SeparatingWords.TimedTape
public import SeparatingWords.Windows

@[expose] public section

namespace SeparatingWords

open Finset

abbrev ReportId :=
  Bool × ℕ

def reportIds (side : Bool) (N m : ℕ) : Finset ReportId :=
  ({side} ×ˢ range N).filter (fun i => i.2 + m ≤ N)

def reportTime {N k n} (X Y : ReportStream N k n) (i : ReportId) (j : ℕ) :=
  (if i.1 then Y else X).time (i.2 + j)

private theorem ReportStream.inj_time {N k n} (X : ReportStream N k n) (hk : k > 0) {i j : ℕ}
    (hi : i < N) (hj : j < N) (h : X.time i = X.time j) : i = j := by
  rcases lt_trichotomy i j with l | e | l
  · exact (ne_of_lt (X.strict hk l hj) h).elim
  · exact e
  · exact (ne_of_lt (X.strict hk l hi) h.symm).elim

def candidates {N k n q} (X Y : ReportStream N k n) (Q : ℕ → Option (ZMod q)) (m : ℕ) (s : Bool) :
    Finset ReportId :=
  (reportIds s N m).filter (fun i => ∀ j < m, tag q (reportTime X Y i j) = Q j)

theorem candidate_data {N k n h q a m : ℕ} (X Y : ReportStream N k n) (Q : ℕ → Option (ZMod q))
    (hk : k > 0) (same : X.time a = Y.time a) (hx : a ∈ copies (tag q ∘ X.time) Q N m)
    (hy : a ∉ copies (tag q ∘ Y.time) Q N m)
    (sx : Separated (k * h) ((copies (tag q ∘ X.time) Q N m).image X.time))
    (sy : Separated (k * h) ((copies (tag q ∘ Y.time) Q N m).image Y.time)) :
    let time := reportTime X Y
    let ids := candidates X Y Q m
    let d := (false, a)
    d ∈ ids false ∧
      time d 0 ∉ (ids true).image (fun i => time i 0) ∧
      (∀ s, Set.InjOn (fun i => time i 0) (ids s)) ∧
      (∀ i j, i < j → j < m → time d i < time d j) ∧
      (∀ s, Separated (k * h) ((ids s).image (fun i => time i 0))) ∧
      (∀ i ∈ ids false ∪ ids true, ∀ j < m, time i j ≤ n) ∧
      (∀ i ∈ ids false ∪ ids true, ∀ j < m - 1, (gapDiff (time i) (time d) j).natAbs ≤ n) := by
  classical
  let time := reportTime X Y
  let stream (s : Bool) := if s then Y else X
  let lab (i : ReportId) := ∀ j < m, tag q (time i j) = Q j
  let ids (s : Bool) := (reportIds s N m).filter lab
  let d : ReportId := (false, a)
  have iffmem s i : i ∈ ids s ↔ i.1 = s ∧ i.2 ∈ copies (tag q ∘ (stream s).time) Q N m := by
    rcases i with ⟨si, idx⟩
    cases si <;> cases s <;>
      simp [ids, reportIds, lab, time, reportTime, stream, mem_copies, OccursAt, and_assoc]
  have starts (s : Bool) :
    (ids s).image (fun i => time i 0) =
      (copies (tag q ∘ (stream s).time) Q N m).image (stream s).time := by
    ext z
    constructor
    · rintro hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
      obtain ⟨eq, h⟩ := (iffmem ..).mp hi
      exact mem_image.mpr ⟨i.2, h, by simp [time, reportTime, eq, stream]⟩
    · intro hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨(s, i), (iffmem ..).mpr ⟨rfl, hi⟩, by simp [time, reportTime, stream]⟩
  have sideInj (s : Bool) : Set.InjOn (fun i => time i 0) (↑(ids s) : Set ReportId) := by
    intro i hi j hj eq
    obtain ⟨ei, hi⟩ := (iffmem ..).mp hi
    obtain ⟨ej, hj⟩ := (iffmem ..).mp hj
    exact
      Prod.ext (ei.trans ej.symm)
        ((stream s).inj_time hk (mem_copies.mp hi).1 (mem_copies.mp hj).1
          (by simpa [time, reportTime, stream, ei, ej] using eq))
  have valid i (hi : i ∈ ids false ∪ ids true) : i.2 + m ≤ N := by
    rcases mem_union.mp hi with h | h <;> exact (mem_copies.mp ((iffmem ..).mp h).2).2.1
  have dd : d ∈ ids false := (iffmem ..).mpr ⟨rfl, by simpa [stream] using hx⟩
  have unique : time d 0 ∉ (ids true).image (fun i => time i 0) := by
    rw [starts]
    intro h
    obtain ⟨j, hj, e⟩ := mem_image.mp h
    have eq :=
      Y.inj_time hk (mem_copies.mp hj).1 (mem_copies.mp hx).1
        ((by simpa [time, d, reportTime, stream] using e : Y.time j = X.time a).trans same)
    exact hy (eq ▸ hj)
  have bnd i (hi : i ∈ ids false ∪ ids true) j (hj : j < m) : time i j ≤ n :=
    (stream i.1).bound _
      (by
        have := valid i hi; omega)
  have gap i (hi : i ∈ ids false ∪ ids true) j (hj : j < m - 1) :
    (gapDiff (time i) (time d) j).natAbs ≤ n := by
    have di : d ∈ ids false ∪ ids true := mem_union_left _ dd
    have inc (z : ReportId) (hz : z ∈ ids false ∪ ids true) : time z j ≤ time z (j + 1) := by
      exact
        ((stream z.1).strict hk (show z.2 + j < z.2 + (j + 1) by omega)
            (by
              have := valid z hz; omega)).le
    have := bnd i hi (j + 1) (by omega)
    have := bnd d di (j + 1) (by omega)
    have := inc i hi
    have := inc d di
    unfold gapDiff
    omega
  refine ⟨dd, unique, sideInj, ?_, ?_, bnd, gap⟩
  · intro i j ij jm
    have room := (mem_copies.mp hx).2.1
    exact X.strict hk (show a + i < a + j by omega) (by omega)
  · intro s
    change Separated (k * h) ((ids s).image (fun i => time i 0))
    rw [starts]
    cases s
    · exact sx
    · exact sy

open Classical

theorem report_windows {N k n m q p} (X Y : ReportStream N k n) (side : Bool)
    (V : List (Descriptor q p)) (len : V.length = m) (f : ℕ → ℕ) (ref : ℕ → ℕ) :
    ((reportIds side N m).filter
          (fun i =>
            descriptors q p (reportTime X Y i) m = V ∧
              range (m - 1) ⊆ gapTests m f (reportTime X Y i) ref)).card =
      (starts (streamWord (if side then Y else X) q p) m
          (fullTest V f (fun j => ((ref (j + 1) : ℤ) - ref j) % f j))).card := by
  let S := if side then Y else X
  let z a := window (streamWord S q p) a m
  have slice (a) (room : a + m ≤ N) :
    (z a).map Prod.snd = descriptors q p (reportTime X Y (side, a)) m := by
    apply List.ext_getElem
    · simp [z, window, descriptors, streamWord]; omega
    · intro j hj hj'
      simp only [List.length_map, z, window, List.length_take, streamWord, List.length_drop,
        List.length_ofFn] at hj
      simp [z, window, streamWord, descriptors, reportTime, S]
  have atSlot (a) (room : a + m ≤ N) (j) (hj : j < m) :
    slotTime (z a) j = reportTime X Y (side, a) j := by
    have l : j < (z a).length := by
      simp [z, window, streamWord]; omega
    simp only [slotTime, List.getElem?_eq_getElem l, Option.map_some, Option.getD_some]
    simp [z, window, streamWord, reportTime, S]
  have tests (a) (room : a + m ≤ N) :
    fullTest V f (fun j => ((ref (j + 1) : ℤ) - ref j) % f j) (z a) ↔
      descriptors q p (reportTime X Y (side, a)) m = V ∧
        range (m - 1) ⊆ gapTests m f (reportTime X Y (side, a)) ref := by
    rw [fullTest, slice a room, len]
    apply and_congr_right
    intro _
    constructor
    · intro h j hj
      have l := mem_range.mp hj
      have hh := h j l
      rw [atSlot a room _ (by omega), atSlot a room _ (by omega)] at hh
      exact mem_filter.mpr ⟨hj, Int.modEq_iff_dvd.mp (Int.ModEq.symm hh)⟩
    · intro h j hj
      rw [atSlot a room _ (by omega), atSlot a room _ (by omega)]
      exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr (mem_filter.mp (h (mem_range.mpr hj))).2)
  apply card_bij (fun i _ => i.2)
  · rintro ⟨b, a⟩ h
    obtain ⟨hi, hit⟩ := mem_filter.mp h
    obtain ⟨prod, room⟩ := mem_filter.mp hi
    obtain ⟨eq, bound⟩ := mem_product.mp prod
    have e : b = side := mem_singleton.mp eq
    subst b
    exact
      mem_filter.mpr
        ⟨by simpa [streamWord] using bound, by simpa [streamWord] using room,
          (tests a room).mpr hit⟩
  · rintro ⟨b, a⟩ h₁ ⟨c, j⟩ h₂ e
    have sideEq u i (h : (u, i) ∈ reportIds side N m) : u = side :=
      mem_singleton.mp (mem_product.mp (mem_filter.mp h).1).1
    exact
      Prod.ext ((sideEq b a (mem_filter.mp h₁).1).trans (sideEq c j (mem_filter.mp h₂).1).symm) e
  · intro a h
    obtain ⟨bound, room, hit⟩ := mem_filter.mp h
    have le : a + m ≤ N := by simpa [streamWord] using room
    exact
      ⟨(side, a),
        mem_filter.mpr
          ⟨mem_filter.mpr
              ⟨mem_product.mpr ⟨mem_singleton_self _, by simpa [streamWord] using bound⟩, le⟩,
            (tests a le).mp hit⟩,
        rfl⟩

end SeparatingWords
