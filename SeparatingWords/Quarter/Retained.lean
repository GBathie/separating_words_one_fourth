module

public import SeparatingWords.Quarter.StreamCompiler

@[expose] public section

namespace SeparatingWords.Quarter

open Finset Classical
variable {α : Type*} [DecidableEq α]

def letters (S : Finset (Probe α)) :=
  S.biUnion Probe.alphabet

theorem letters_bound (S : Finset (Probe α)) (d : ℕ) (bound : ∀ q ∈ S, q.depth ≤ d) :
    (letters S).card ≤ S.card * d := by
  calc
    _ ≤ ∑ q ∈ S, q.alphabet.card := card_biUnion_le
    _ ≤ ∑ _q ∈ S, d := sum_le_sum (fun q h => q.alphabet_card.trans (bound q h))
    _ = _ := by simp

private def allTests (S : Finset (Probe α)) :=
  S ∪ (letters S).image Probe.count

private theorem all_changed (S : Finset (Probe α)) (s : History α) (c : α) :
    changed (allTests S) s c ↔ c ∈ letters S := by
  simp only [changed, decide_eq_true_eq]
  constructor
  · rintro ⟨q, hq, h⟩
    rcases mem_union.mp hq with mem | mem
    · by_contra absent
      exact h (q.idle _ _ (fun hc => absent (mem_biUnion.mpr ⟨q, mem, hc⟩)))
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp mem
      by_contra absent
      exact h (by simp [next, Probe.tick, show c ≠ a from fun eq => absent (eq ▸ ha)])
  · intro hc
    exact ⟨.count c, mem_union_right _ (mem_image_of_mem _ hc), by simp [next, Probe.tick]⟩

private theorem trace_filter {β : Type*} (lab : β → α) (S : Finset (Probe α)) (s : History α)
    (w : List β) : traceFrom lab (allTests S) s w = w.filter (fun x => lab x ∈ letters S) := by
  induction w generalizing s with
  | nil => rfl
  | cons c w ih => simp [traceFrom, all_changed, ih, List.filter_cons]

private theorem trim_all [Inhabited α] (S : Finset (Probe α)) (w : List α) (l : 0 < w.length) :
    trimmed (allTests S) w ↔ letterAt w 0 ∈ letters S ∧ letterAt w (w.length - 1) ∈ letters S := by
  let B := allTests S
  let s := trace id B w
  have eq : s = w.filter (fun x => x ∈ letters S) := trace_filter id S initial w
  have last : select B initial w s.length = w.length := select_end ..
  have mono := select_strict B initial w
  constructor
  · intro tr
    have fst := tr.1
    have tail := tr.2
    change select B initial w 0 = 0 at fst
    change select B initial w (s.length - 1) = w.length - 1 at tail
    have pos : 0 < s.length := by
      by_contra! h
      have z : s.length = 0 := by omega
      rw [z, fst] at last
      omega
    have atIdx j (hj : j < s.length) : letterAt w (select B initial w j) ∈ letters S := by
      obtain ⟨h, e⟩ := select_get id B initial w j hj
      simp only [List.map_id_fun, id_eq] at h e
      rw [letterAt_eq h, ← e]
      have mem : s[j] ∈ s := List.getElem_mem hj
      have mem' : s[j] ∈ w.filter (fun x => x ∈ letters S) := eq ▸ mem
      exact of_decide_eq_true (List.mem_filter.mp mem').2
    exact ⟨fst ▸ atIdx 0 pos, tail ▸ atIdx _ (by omega)⟩
  · rintro ⟨first, tail⟩
    have idx i (hi : i < w.length) (h : letterAt w i ∈ letters S) :
      ∃ j < s.length, select B initial w j = i := by
      apply select_changed _ _ _ i hi
      exact (all_changed ..).mpr (by rwa [← letterAt_eq hi])
    obtain ⟨j, hj, ej⟩ := idx 0 l first
    obtain ⟨k, hk, ek⟩ := idx (w.length - 1) (by omega) tail
    have a := mono.monotone (Nat.zero_le j)
    have b := mono.monotone (show k ≤ s.length - 1 by omega)
    have c := mono (show s.length - 1 < s.length by omega)
    exact
      ⟨by
        change select B initial w 0 = 0; omega, by
        change select B initial w (s.length - 1) = _; omega⟩

theorem hits_retain [Inhabited α] [Fintype α] (S : Finset (Probe α)) (U : List α) (Q : ℕ → ℕ)
    (v : Fin (U.length - 1) → ℤ) (pos : 0 < U.length) (z : List (Timed α)) :
    hits (traceTest S U Q v) z = hits (traceTest S U Q v) (retain (letters S) z) := by
  let D := letters S
  let B := allTests S
  have sub : S ⊆ B := subset_union_left
  let P := traceTest S U Q v
  have transfer (w : List (Timed α)) (nz : 0 < w.length) :
    P w ↔
      (letterAt (w.map Prod.snd) 0 ∈ D ∧ letterAt (w.map Prod.snd) (w.length - 1) ∈ D) ∧
        P (retain D w) := by
    have tb : trace Prod.snd B w = retain D w := trace_filter Prod.snd S initial w
    have nst : trace Prod.snd S (retain D w) = trace Prod.snd S w :=
      tb ▸ trace_nested Prod.snd sub initial w
    have liter :
      localTest U Q v (trace Prod.snd S (retain D w)) ↔ localTest U Q v (trace Prod.snd S w) := by
      rw [nst]
    change (_ ∧ localTest U Q v _) ↔ _ ∧ _ ∧ localTest U Q v _
    rw [liter]
    by_cases ok : localTest U Q v (trace Prod.snd S w)
    · have eq := (trace_map Prod.snd id S initial w).symm.trans ok.1
      have positive : 0 < (trace id S (w.map Prod.snd)).length := by
        rw [show trace id S (w.map Prod.snd) = U from eq]; exact pos
      have proj : trace id B (w.map Prod.snd) = (retain D w).map Prod.snd :=
        (trace_map Prod.snd id B initial w).symm.trans (congrArg (List.map Prod.snd) tb)
      rw [trimmed_comp sub _ positive, proj, trim_all S _ (by simpa using nz)]
      simp [ok, D]
    · simp [ok]
  have lift (s : List (Timed α)) :
    hits P s = ((spans s D).filter (fun k => P (retain D (segment s k.1 k.2)))).card := by
    unfold hits
    congr 1
    ext ⟨a, b⟩
    simp only [mem_filter, mem_spans, mem_univ, and_true]
    by_cases valid : a < s.length ∧ b < s.length ∧ a ≤ b
    · obtain ⟨ha, hb, ab⟩ := valid
      let w := segment s a b
      have len : w.length = b + 1 - a := by
        simp [w, segment]; omega
      have atIdx i (hi : i < w.length) :
        letterAt (w.map Prod.snd) i = letterAt (s.map Prod.snd) (a + i) := by
        rw [letterAt_eq (by simpa using hi),
          letterAt_eq
            (by
              simp; omega)]
        simp [w, segment]
      have tr := transfer w (by omega)
      rw [atIdx 0 (by omega), atIdx (w.length - 1) (by omega), Nat.add_zero,
        show a + (w.length - 1) = b by omega] at tr
      simpa [ha, hb, ab, w, and_assoc] using tr
    · tauto
  rw [lift, projected_span_count z D D Subset.rfl P]
  symm
  unfold hits
  congr 1
  ext ⟨a, b⟩
  simp only [mem_filter, mem_spans, mem_univ, and_true]
  have allD i (hi : i < (retain D z).length) : letterAt ((retain D z).map Prod.snd) i ∈ D := by
    rw [letterAt_eq (by simpa using hi), List.getElem_map]
    exact of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hi)).2
  constructor
  · rintro ⟨⟨ha, hb, ab⟩, ok⟩
    exact ⟨⟨ha, hb, ab, allD _ ha, allD _ hb⟩, ok⟩
  · tauto

end SeparatingWords.Quarter
