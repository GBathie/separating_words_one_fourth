module

public import SeparatingWords.Quarter.Probe
public import SeparatingWords.TimedIntervals

@[expose] public section

namespace SeparatingWords.Quarter

open Finset Classical
variable {α : Type*} [DecidableEq α]

/-- Run all programs from a shared history. Only programs in S determine
whether an input event is retained. -/
abbrev History (α : Type*) :=
  (q : Probe α) → q.State

def next (s : History α) (c : α) : History α := fun q => q.tick (s q) c

def initial : History α := fun q => q.start

noncomputable def changed (S : Finset (Probe α)) (s : History α) (c : α) : Bool :=
  decide (∃ q ∈ S, (next s c) q ≠ s q)

noncomputable def traceFrom {β : Type*} (lab : β → α) (S : Finset (Probe α)) :
    History α → List β → List β
  | _, [] => []
  | s, x :: w =>
    let tail := traceFrom lab S (next s (lab x)) w
    if changed S s (lab x) then x :: tail else tail

noncomputable def trace {β : Type*} (lab : β → α) (S : Finset (Probe α)) :=
  traceFrom lab S initial

theorem trace_map {β γ : Type*} (f : β → γ) (lab : γ → α) (S : Finset (Probe α)) (s : History α)
    (w : List β) : (traceFrom (lab ∘ f) S s w).map f = traceFrom lab S s (w.map f) := by
  induction w generalizing s with
  | nil => rfl
  | cons x w ih => cases h : changed S s (lab (f x)) <;> simp [traceFrom, h, ih]

theorem trace_congr {β : Type*} (lab : β → α) (S : Finset (Probe α)) (s t : History α) (w : List β)
    (eq : ∀ q ∈ S, s q = t q) : traceFrom lab S s w = traceFrom lab S t w := by
  induction w generalizing s t with
  | nil => rfl
  | cons x w
    ih =>
    have et : ∀ q ∈ S, (next s (lab x)) q = (next t (lab x)) q := fun q h =>
      congrArg (fun a => q.tick a (lab x)) (eq q h)
    have ch : changed S s (lab x) = changed S t (lab x) := by
      unfold changed
      congr 1
      apply propext
      simp only [ne_eq]
      constructor <;> rintro ⟨q, h, ne⟩ <;>
        exact ⟨q, h, by simpa only [← et q h, ← eq q h] using ne⟩
    simp only [traceFrom, ch, ih _ _ et]

theorem trace_nested {β : Type*} (lab : β → α) {A B : Finset (Probe α)} (sub : A ⊆ B)
    (s : History α) (w : List β) :
    traceFrom lab A s (traceFrom lab B s w) = traceFrom lab A s w := by
  induction w generalizing s with
  | nil => rfl
  | cons x w ih =>
    cases h : changed B s (lab x)
    · have eq : ∀ q ∈ B, (next s (lab x)) q = s q := by simpa [changed] using h
      have ha : changed A s (lab x) = false := by simpa [changed] using fun q hq => eq q (sub hq)
      simp only [traceFrom, h, ha, Bool.false_eq_true, ite_false]
      rw [trace_congr lab A s (next s (lab x)) _ (fun q hq => (eq q (sub hq)).symm), ih]
    · simp only [traceFrom, h, ite_true, ih]

theorem fold_history (s : History α) (w : List α) (q : Probe α) :
    (w.foldl next s) q = w.foldl q.tick (s q) := by
  induction w generalizing s with
  | nil => rfl
  | cons x w ih => exact ih (next s x)

theorem trace_fold {S : Finset (Probe α)} {q : Probe α} (hq : q ∈ S) (s : History α) (w : List α) :
    (traceFrom id S s w).foldl q.tick (s q) = w.foldl q.tick (s q) := by
  induction w generalizing s with
  | nil => rfl
  | cons x w ih =>
    cases h : changed S s x
    · have e : (next s x) q = s q :=
        (show ∀ z ∈ S, (next s x) z = s z by simpa [changed] using h) q hq
      simp only [traceFrom, id_eq, h, Bool.false_eq_true, ite_false, List.foldl_cons]
      calc
        _ = (traceFrom id S (next s x) w).foldl q.tick ((next s x) q) := by rw [e]
        _ = _ := ih (next s x)
    · exact (by simpa [traceFrom, h, List.foldl, next] using ih (next s x))

theorem trace_cost (S : Finset (Probe α)) (s : History α) (w : List α) :
    (traceFrom id S s w).length + (∑ q ∈ S, q.mass (s q)) ≤
      ∑ q ∈ S, q.mass ((w.foldl next s) q) := by
  induction w generalizing s with
  | nil => simp [traceFrom, List.foldl]
  | cons x w ih =>
    have weak (q : Probe α) (_ : q ∈ S) := (q.mass_tick (s q) x).1
    have low : (∑ q ∈ S, q.mass (s q)) ≤ ∑ q ∈ S, q.mass ((next s x) q) := sum_le_sum weak
    have tail := ih (next s x)
    cases h : changed S s x
    · simp only [traceFrom, h, id_eq, Bool.false_eq_true, ite_false, List.foldl_cons]; omega
    · obtain ⟨q, hq, move⟩ := (show ∃ q ∈ S, (next s x) q ≠ s q by simpa [changed] using h)
      have strong := Finset.sum_lt_sum weak ⟨q, hq, (q.mass_tick (s q) x).2 move⟩
      change (∑ q ∈ S, q.mass (s q)) < ∑ q ∈ S, q.mass ((next s x) q) at strong
      simp only [traceFrom, id_eq, h, ite_true, List.length_cons, List.foldl_cons]; omega

/-- Select the original index of a retained event. The definition extends
strictly increasingly beyond the list, which simplifies order arguments. -/
noncomputable def select (S : Finset (Probe α)) : History α → List α → ℕ → ℕ
  | _, [], i => i
  | s, x :: w, i =>
    if changed S s x then
      match i with
      | 0 => 0
      | j + 1 => select S (next s x) w j + 1
    else select S (next s x) w i + 1

theorem select_strict (S : Finset (Probe α)) (s : History α) (w : List α) :
    StrictMono (select S s w) := by
  induction w generalizing s with
  | nil => exact strictMono_id
  | cons c w ih =>
    apply strictMono_nat_of_lt_succ
    intro i
    cases h : changed S s c <;> cases i <;> simp [select, h, (ih (next s c)) (Nat.lt_succ_self _)]

theorem select_get {β : Type*} (lab : β → α) (S : Finset (Probe α)) (s : History α) (w : List β)
    (i : ℕ) (hi : i < (traceFrom lab S s w).length) :
    ∃ h : select S s (w.map lab) i < w.length,
      (traceFrom lab S s w)[i] = w[select S s (w.map lab) i] := by
  induction w generalizing s i with
  | nil => simp [traceFrom] at hi
  | cons x w ih =>
    cases ch : changed S s (lab x)
    · simp only [traceFrom, ch, Bool.false_eq_true, ite_false] at hi ⊢
      obtain ⟨h, eq⟩ := ih (next s (lab x)) i hi
      simp [select, ch]
      exact ⟨h, eq⟩
    · simp only [traceFrom, ch, ite_true] at hi ⊢
      cases i with
      | zero => simp [select, ch]
      | succ i =>
        obtain ⟨h, eq⟩ := ih (next s (lab x)) i (by simpa using hi)
        simp [select, ch]
        exact ⟨h, eq⟩

theorem select_changed (S : Finset (Probe α)) (s : History α) (w : List α) (i : ℕ)
    (hi : i < w.length) (h : changed S ((w.take i).foldl next s) w[i] = true) :
    ∃ j < (traceFrom id S s w).length, select S s w j = i := by
  induction w generalizing s i with
  | nil => simp at hi
  | cons x w ih =>
    cases i with
    | zero =>
      change changed S s x = true at h
      exact ⟨0, by simp [traceFrom, h], by simp [select, h]⟩
    | succ i =>
      have lt : i < w.length := by simpa using hi
      obtain ⟨j, hj, e⟩ := ih (next s x) i lt (by simpa [List.take_succ_cons, List.foldl] using h)
      cases ch : changed S s x
      · exact ⟨j, by simpa [traceFrom, ch] using hj, by simp [select, ch, e]⟩
      · exact ⟨j + 1, by simpa [traceFrom, ch] using hj, by simp [select, ch, e]⟩

theorem select_end (S : Finset (Probe α)) (s : History α) (w : List α) :
    select S s w (traceFrom id S s w).length = w.length := by
  induction w generalizing s with
  | nil => rfl
  | cons c w ih => cases h : changed S s c <;> simp [select, traceFrom, h, ih]

theorem select_congr (S : Finset (Probe α)) (s t : History α) (w : List α) (i : ℕ)
    (eq : ∀ q ∈ S, s q = t q) : select S s w i = select S t w i := by
  induction w generalizing s t i with
  | nil => rfl
  | cons x w
    ih =>
    have et : ∀ q ∈ S, (next s x) q = (next t x) q := fun q h =>
      congrArg (fun a => q.tick a x) (eq q h)
    have ch : changed S s x = changed S t x := by
      unfold changed
      congr 1; apply propext
      constructor <;> rintro ⟨q, h, ne⟩ <;>
        exact ⟨q, h, by simpa only [← et q h, ← eq q h] using ne⟩
    cases i <;> simp only [select, ch, ih _ _ _ et]

theorem select_comp {A B : Finset (Probe α)} (sub : A ⊆ B) (s : History α) (w : List α) (i : ℕ) :
    select A s w i = select B s w (select A s (traceFrom id B s w) i) := by
  induction w generalizing s i with
  | nil => rfl
  | cons c w ih =>
    cases h : changed B s c
    · have eq : ∀ q ∈ B, (next s c) q = s q := by simpa [changed] using h
      have ha : changed A s c = false := by simpa [changed] using fun q hq => eq q (sub hq)
      simp only [select, traceFrom, id_eq, h, ha, Bool.false_eq_true, ite_false]
      rw [select_congr A s (next s c) _ _ (fun q hq => (eq q (sub hq)).symm), ih]
    · cases ha : changed A s c <;> cases i <;> simp [select, traceFrom, h, ha, ih]

def trimmed (S : Finset (Probe α)) (w : List α) :=
  select S initial w 0 = 0 ∧ select S initial w ((trace id S w).length - 1) = w.length - 1

theorem trimmed_comp {A B : Finset (Probe α)} (sub : A ⊆ B) (w : List α)
    (pos : 0 < (trace id A w).length) : trimmed A w ↔ trimmed B w ∧ trimmed A (trace id B w) := by
  let U := trace id B w
  have nest : trace id A U = trace id A w := trace_nested id sub initial w
  have f := select_strict B initial w
  have loc := select_strict A initial U
  have endB : select B initial w U.length = w.length := select_end ..
  have endA : select A initial U (trace id A w).length = U.length := nest ▸ select_end ..
  have idx : select A initial U ((trace id A w).length - 1) < U.length := by
    rw [← endA]; exact loc (by omega)
  have last : select B initial w (U.length - 1) < w.length := by
    rw [← endB]; exact f (by omega)
  change trimmed A w ↔ trimmed B w ∧ trimmed A U
  unfold trimmed
  rw [nest]
  rw [select_comp sub initial w 0, select_comp sub initial w ((trace id A w).length - 1)]
  change
    (select B initial w (select A initial U 0) = 0 ∧
        select B initial w (select A initial U ((trace id A w).length - 1)) = w.length - 1) ↔
      (select B initial w 0 = 0 ∧ select B initial w (U.length - 1) = w.length - 1) ∧
        (select A initial U 0 = 0 ∧ select A initial U ((trace id A w).length - 1) = U.length - 1)
  constructor
  · rintro ⟨h, k⟩
    have low := f.monotone (Nat.zero_le (select A initial U 0))
    have high :=
      f.monotone (show select A initial U ((trace id A w).length - 1) ≤ U.length - 1 by omega)
    have z : select B initial w 0 = 0 := by omega
    have e : select B initial w (U.length - 1) = w.length - 1 := by omega
    exact ⟨⟨z, e⟩, f.injective (h.trans z.symm), f.injective (k.trans e.symm)⟩
  · rintro ⟨⟨h, k⟩, z, e⟩
    simp [z, e, h, k]

theorem trace_times (S : Finset (Probe α)) (z : List (Timed α)) (i : ℕ)
    (hi : i < (trace id S (z.map Prod.snd)).length) :
    slotTime (trace Prod.snd S z) i = slotTime z (select S initial (z.map Prod.snd) i) := by
  have labels : (trace Prod.snd S z).map Prod.snd = trace id S (z.map Prod.snd) :=
    trace_map Prod.snd id S initial z
  have h : i < (trace Prod.snd S z).length := by simpa only [← labels, List.length_map] using hi
  obtain ⟨lt, eq⟩ := select_get Prod.snd S initial z i h
  simp [slotTime, List.getElem?_eq_getElem h, List.getElem?_eq_getElem lt]
  exact congrArg Prod.fst eq

end SeparatingWords.Quarter
