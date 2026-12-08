module

public import SeparatingWords.Clocks
public import SeparatingWords.GapFilter
public import SeparatingWords.Moments

@[expose] public section

namespace SeparatingWords

open Finset
variable {I : Type*} [DecidableEq I]

def gapDiff (t ref : ℕ → ℕ) (j : ℕ) : ℤ :=
  ((t (j + 1) : ℤ) - t j) - ((ref (j + 1) : ℤ) - ref j)

def gapTests (m : ℕ) (f : ℕ → ℕ) (t ref : ℕ → ℕ) : Finset ℕ :=
  (range (m - 1)).filter fun j => (f j : ℤ) ∣ gapDiff t ref j

noncomputable def poolThreshold : ℕ :=
  prime_pool.choose

omit [DecidableEq I] in
/-- All surviving copies obey the same fixed gap congruences, and each
differs in at most log₂(#copies) raw gaps from the designated copy. -/
theorem duration_filter (s : Finset I) (time : I → ℕ → ℕ) (ref : ℕ → ℕ) (m n : ℕ)
    (bounds : ∀ i ∈ s, ∀ j < m - 1, (gapDiff (time i) ref j).natAbs ≤ n) :
    ∀ t ≥ poolThreshold,
      Real.log n ≤ Real.log 2 * t →
        ∃ f : ℕ → ℕ,
          (∀ j < m - 1, Nat.Prime (f j) ∧ t < f j ∧ f j ≤ 16 * t) ∧
            ∀ i ∈ s,
              range (m - 1) ⊆ gapTests m f (time i) ref →
                2 ^ ((range (m - 1)).filter (fun j => gapDiff (time i) ref j ≠ 0)).card ≤
                  s.card := by
  intro t ht hn
  obtain ⟨Q, hQ, pr, half⟩ := prime_pool.choose_spec t n ht hn
  let changed (j : ℕ) (i : I) := decide (gapDiff (time i) ref j ≠ 0)
  let pass (j : ℕ) (i : I) (q : ℕ) := decide ((q : ℤ) ∣ gapDiff (time i) ref j)
  have hc j (hj : j ∈ range (m - 1)) i (hi : i ∈ s) (h : changed j i = true) :
    2 * (Q.filter (fun q => pass j i q)).card ≤ Q.card := by
    have nz : gapDiff (time i) ref j ≠ 0 := by simpa [changed] using h
    convert half _ (Int.natAbs_pos.mpr nz) (bounds i hi j (mem_range.mp hj)) using 3
    ext q
    simp [pass, ← Int.natAbs_dvd_natAbs]
  obtain ⟨f, valid, bound⟩ := few_changed_gaps s (range (m - 1)) Q hQ changed pass hc
  refine ⟨f, fun j hj => pr _ (valid j (mem_range.mpr hj)), fun i hi good => ?_⟩
  have b := bound i hi (fun j hj => by simpa [pass] using (mem_filter.mp (good hj)).2)
  simpa [changed] using b

/-- A raw start discrepancy gives a discrepancy in a whole report-phase
profile, provided the first component is the start time and starts on
each side index the objects injectively. -/
theorem discrepant_profile {p m : ℕ} (hm : 0 < m) (A B : Finset I) (t : I → ℕ → ℕ)
    (injA : Set.InjOn (fun i => t i 0) A) (injB : Set.InjOn (fun i => t i 0) B) (r : ZMod p)
    (diff :
      ((A.image (fun i => t i 0)).filter (fun z : ℕ => (z : ZMod p) = r)).card ≠
        ((B.image (fun i => t i 0)).filter (fun z : ℕ => (z : ZMod p) = r)).card) :
    ∃ v : Fin m → ZMod p,
      (A.filter (fun i => (fun j : Fin m => (t i j : ZMod p)) = v)).card ≠
        (B.filter (fun i => (fun j : Fin m => (t i j : ZMod p)) = v)).card := by
  classical
  let F (i : I) (j : Fin m) : ZMod p := t i j
  let profiles := (A ∪ B).image F
  let classes := profiles.filter (fun v => v ⟨0, hm⟩ = r)
  have partition (S : Finset I) (sub : S ⊆ A ∪ B) (inj : Set.InjOn (fun i => t i 0) S) :
    ((S.image (fun i => t i 0)).filter (fun z : ℕ => (z : ZMod p) = r)).card =
      ∑ v ∈ classes, (S.filter (fun i => F i = v)).card := by
    have proj :
      (S.image (fun i => t i 0)).filter (fun z : ℕ => (z : ZMod p) = r) =
        (S.filter (fun i => (t i 0 : ZMod p) = r)).image (fun i => t i 0) := by
      ext z
      simp
      grind
    rw [proj, card_image_of_injOn (inj.mono (filter_subset ..))]
    have e := sum_fiberwise_eq_sum_filter S classes F (fun _ : I => (1 : ℕ))
    simp at e
    rw [e]
    congr 1
    ext i
    simp only [mem_filter]
    apply and_congr_right
    intro hi
    have hv : F i ∈ profiles := mem_image_of_mem F (sub hi)
    simp [classes, hv, F]
  by_contra! h
  apply diff
  rw [partition A subset_union_left injA, partition B subset_union_right injB]
  exact sum_congr rfl (fun v _ => h v)

/-- The gap primes preserve a discrepancy in the spaced start sets and control
the number of translations of every surviving occurrence. -/
theorem filtered_starts (A B : Finset I) (time : I → ℕ → ℕ) (d : I) (m n H t : ℕ) (hm : 0 < m)
    (bigT : poolThreshold ≤ t) (logn : Real.log n ≤ Real.log 2 * t) (hd : d ∈ A)
    (exclusive : time d 0 ∉ B.image (fun i => time i 0))
    (sa : Separated H (A.image (fun i => time i 0)))
    (sb : Separated H (B.image (fun i => time i 0))) (bounds : ∀ i ∈ A ∪ B, ∀ j < m, time i j ≤ n)
    (gaps : ∀ i ∈ A ∪ B, ∀ j < m - 1, (gapDiff (time i) (time d) j).natAbs ≤ n) :
    ∃ f : ℕ → ℕ,
      (∀ j < m - 1, Nat.Prime (f j) ∧ t < f j ∧ f j ≤ 16 * t) ∧
        let pass := fun i => range (m - 1) ⊆ gapTests m f (time i) (time d)
        let X := (A.filter pass).image (fun i => time i 0)
        let Y := (B.filter pass).image (fun i => time i 0)
        X ≠ Y ∧
          Separated H X ∧
          Separated H Y ∧
          (∀ z ∈ X ∪ Y, z ≤ n) ∧
          ∀ i ∈ A ∪ B,
            pass i →
              2 ^ ((range (m - 1)).filter (fun j => gapDiff (time i) (time d) j ≠ 0)).card ≤
                (A ∪ B).card := by
  classical
  let s := A ∪ B
  let start (i : I) := time i 0
  let ref := time d
  obtain ⟨f, primes, few⟩ := duration_filter s time ref m n gaps t bigT logn
  let pass i := range (m - 1) ⊆ gapTests m f (time i) ref
  let A' := A.filter pass
  let B' := B.filter pass
  let X := A'.image start
  let Y := B'.image start
  have subA : X ⊆ A.image start := image_subset_image (filter_subset ..)
  have subB : Y ⊆ B.image start := image_subset_image (filter_subset ..)
  have keep : pass d := by
    intro j hj; exact mem_filter.mpr ⟨hj, by simp [gapDiff, ref]⟩
  have neq : X ≠ Y := by
    intro eq
    have mem : start d ∈ X := mem_image_of_mem start (mem_filter.mpr ⟨hd, keep⟩)
    exact exclusive (subB (eq ▸ mem))
  have rawBounds (z) (hz : z ∈ X ∪ Y) : z ≤ n := by
    rcases mem_union.mp hz with hx | hy
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp (subA hx)
      exact bounds i (mem_union_left _ hi) 0 hm
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp (subB hy)
      exact bounds i (mem_union_right _ hi) 0 hm
  exact
    ⟨f, primes, neq, fun a ha b hb => sa a (subA ha) b (subA hb), fun a ha b hb =>
      sb a (subB ha) b (subB hb), rawBounds, few⟩

end SeparatingWords
