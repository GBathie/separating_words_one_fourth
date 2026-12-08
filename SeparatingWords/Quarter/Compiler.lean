module

public import SeparatingWords.Durations
public import SeparatingWords.Quarter.Selection

@[expose] public section

namespace SeparatingWords.Quarter

open Finset Classical
variable {α I : Type*} [DecidableEq α] [Inhabited α] [DecidableEq I]

/-- A match is trimmed at both ends, spells the chosen trace, and passes its adjacent gap tests. -/
def traceTest (S : Finset (Probe α)) (U : List α) (Q : ℕ → ℕ) (v : Fin (U.length - 1) → ℤ)
    (z : List (Timed α)) : Prop :=
  trimmed S (z.map Prod.snd) ∧ localTest U Q v (trace Prod.snd S z)

set_option maxHeartbeats 1600000 in
/-- Compress a discrepant timed word into a short trace with unequal total weights in the original interval universe. -/
theorem compile (objs : Finset I) (z : I → List (Timed α)) (w : I → ℤ) (V : List α) (r T : ℕ)
    (modulus : ℕ → ℕ) (want : ℕ → ℤ) (pos : 0 < V.length) (split : Splittable V r) (ht : 0 < T)
    (bound : ∀ j < V.length - 1, 0 < modulus j ∧ modulus j ≤ T)
    (disc : ∑ i ∈ objs.filter (fun i => fullTest V modulus want (z i)), w i ≠ 0) :
    ∃ (S : Finset (Probe α)) (U : List α) (Q : ℕ → ℕ) (v : Fin (U.length - 1) → ℤ) (b e : ℕ),
      2 ^ b ≤ objs.card ∧
        2 ^ e ≤ objs.card ∧
        0 < U.length ∧
        S.card ≤ 2 + 2 * b + e ∧
        (∀ q ∈ S, q.depth ≤ 3 * (V.length.log2 + 1) + 1) ∧
        U.length ≤ S.card * (r * (3 * (V.length.log2 + 1) + 1)) ∧
        (∀ j, 0 < Q j ∧ Q j ≤ T) ∧
        trace id S U = U ∧ ∑ i ∈ objs.filter (fun i => traceTest S U Q v (z i)), w i ≠ 0 := by
  let W i := (z i).map Prod.snd
  let G := range (V.length - 1)
  let gap (i : I) (j : ℕ) := (slotTime (z i) (j + 1) - slotTime (z i) j) % modulus j = want j
  have full :
    ∑ i ∈ (objs.filter (fun i => W i = V)).filter (fun i => ∀ j ∈ G, gap i j), w i ≠ 0 := by
    convert disc using 2
    ext i
    constructor
    · intro h
      obtain ⟨h, hh⟩ := mem_filter.mp h
      obtain ⟨obj, word⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨obj, word, fun j hj => hh j (mem_range.mpr hj)⟩
    · intro h
      obtain ⟨obj, word, hh⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨obj, word⟩, fun j hj => hh j (mem_range.mp hj)⟩
  obtain ⟨J, sub, jSmall, raw⟩ :=
    select_tests (objs.filter (fun i => W i = V)) w G gap
      (by
        convert full using 2; exact filter_congr_decidable ..)
  -- Address both ends of each selected gap, including the endpoints of the whole word.
  let K := insert 0 (insert (V.length - 1) (J ∪ J.image (· + 1)))
  have ends j (hj : j ∈ J) : j ∈ K ∧ j + 1 ∈ K :=
    ⟨mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ hj)),
      mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem (· + 1) hj)))⟩
  have first : 0 ∈ K := mem_insert_self ..
  have last : V.length - 1 ∈ K := mem_insert_of_mem (mem_insert_self ..)
  have valid j (hj : j ∈ K) : j < V.length := by
    simp only [K, mem_insert, mem_union, mem_image] at hj
    rcases hj with e | e | h | ⟨k, h, e⟩ <;>
      first
      | omega
      | have := mem_range.mp (sub h); omega
  obtain ⟨A, cardA, cheapA, names⟩ := named_tests V r split K valid
  let f j := if h : j ∈ K then (names j h).choose else 0
  let V₀ := trace id A V
  have atName j (hj : j ∈ K) : f j < V₀.length ∧ select A initial V (f j) = j := by
    simpa [f, hj, V₀] using (names j hj).choose_spec
  have mono := select_strict A initial V
  have zero := atName 0 first
  have tail := atName (V.length - 1) last
  have nz : 0 < V₀.length := by omega
  have trimV : trimmed A V := by
    have low := mono.monotone (Nat.zero_le (f 0))
    have high := mono.monotone (show f (V.length - 1) ≤ V₀.length - 1 by omega)
    have end_ : select A initial V V₀.length = V.length := select_end ..
    have strict := mono (show V₀.length - 1 < V₀.length by omega)
    change select A initial V 0 = 0 ∧ select A initial V (V₀.length - 1) = V.length - 1
    omega
  let tm (i : I) := slotTime (trace Prod.snd A (z i))
  let timed i := ∀ j ∈ J, (tm i (f (j + 1)) - tm i (f j)) % modulus j = want j
  let prelim i := trimmed A (W i) ∧ trace id A (W i) = V₀ ∧ timed i
  have onExact (i : I) (h : W i = V) : prelim i ↔ ∀ j ∈ J, gap i j := by
    have lift j (hj : j ∈ K) : tm i (f j) = slotTime (z i) j := by
      have hyp : f j < (trace id A (W i)).length := h ▸ (atName j hj).1
      rw [show tm i (f j) = slotTime (z i) (select A initial (W i) (f j)) from
          trace_times A _ _ hyp,
        h, (atName j hj).2]
    simp only [prelim, h, trimV, true_and, show trace id A V = V₀ from rfl, timed, gap]
    exact
      forall_congr' fun j =>
        forall_congr' fun hj => by rw [lift _ (ends j hj).1, lift _ (ends j hj).2]
  -- On exact copies of V, the enlarged set recovers precisely the selected gap checks.
  let base := objs.filter prelim
  have exactDisc : ∑ i ∈ base.filter (fun i => W i = V), w i ≠ 0 := by
    convert raw using 2
    ext i
    simp only [base, mem_filter]
    grind
  obtain ⟨B, cardB, cheapB, selected⟩ := word_tests base W w V r split exactDisc
  let S := A ∪ B
  have subA : A ⊆ S := subset_union_left
  have subB : B ⊆ S := subset_union_right
  let passing := base.filter (fun i => ∀ q ∈ B, q.run (W i) = q.run V)
  let key i := trace id S (W i)
  obtain ⟨U, hu, hist⟩ := discrepant_fiber passing key w selected
  obtain ⟨i₀, ok₀, key₀⟩ := mem_image.mp hu
  obtain ⟨base₀, checks₀⟩ := mem_filter.mp ok₀
  obtain ⟨tr₀, v₀, _⟩ := (mem_filter.mp base₀).2
  have aU : trace id A U = V₀ := by
    rw [← key₀]; exact (trace_nested id subA initial _).trans v₀
  have posU : 0 < U.length := by
    have := (select_strict A initial U) (show 0 < (trace id A U).length by rwa [aU])
    rw [show select A initial U (trace id A U).length = U.length from select_end ..] at this
    omega
  have trimmedU : trimmed A U := by
    rw [← key₀]
    exact
      ((trimmed_comp subA _
              (by
                rw [v₀]; exact nz)).mp
          tr₀).2
  -- Lift the named slots through the nested traces. Each lift selects the same raw report.
  let slot j := select A initial U (f j)
  let times (i : I) := slotTime (trace Prod.snd S (z i))
  have lift (i : I) (eq : key i = U) j (hj : j ∈ K) : tm i (f j) = times i (slot j) := by
    have zz := trace_nested Prod.snd subA initial (z i)
    have labs : (trace Prod.snd S (z i)).map Prod.snd = U :=
      (trace_map Prod.snd id S initial _).trans eq
    have le : f j < (trace id A ((trace Prod.snd S (z i)).map Prod.snd)).length := by
      rw [labs, aU]; exact (atName j hj).1
    change slotTime (traceFrom Prod.snd A initial (z i)) _ = _
    rw [← zz]
    change slotTime (trace Prod.snd A (trace Prod.snd S (z i))) _ = _
    rw [trace_times A _ _ le, labs]
  have transfers (i : I) (eq : key i = U) :
    prelim i ↔
      trimmed S (W i) ∧
        ∀ j ∈ J, (times i (slot (j + 1)) - times i (slot j)) % modulus j = want j := by
    have aV : trace id A (W i) = V₀ :=
      (trace_nested id subA initial _).symm.trans ((congrArg (trace id A) eq).trans aU)
    simp only [prelim, aV, true_and, trimmed_comp subA _ (aV ▸ nz),
      show trace id S (W i) = U from eq, trimmedU, and_true, timed]
    apply and_congr_right
    intro _
    exact
      forall_congr' fun j =>
        forall_congr' fun hj => by rw [lift i eq _ (ends j hj).1, lift i eq _ (ends j hj).2]
  have sameRun (q : Probe α) (hq : q ∈ S) (i : I) (eq : key i = U) : q.run (W i) = q.run U := by
    rw [← eq]; exact (trace_fold hq initial (W i)).symm
  have bU q (hq : q ∈ B) : q.run U = q.run V :=
    (sameRun q (subB hq) _ key₀).symm.trans (checks₀ q hq)
  let pool := objs.filter (fun i => trimmed S (W i) ∧ key i = U)
  have selectedGaps :
    ∑
        i ∈
          pool.filter
            (fun i => ∀ j ∈ J, (times i (slot (j + 1)) - times i (slot j)) % modulus j = want j),
        w i ≠
      0 := by
    convert hist using 2
    ext i
    simp only [pool, passing, base, mem_filter]
    by_cases eq : key i = U
    · have allB q (hq : q ∈ B) := (sameRun q (subB hq) i eq).trans (bU q hq)
      simp [eq, transfers i eq, and_assoc]
      exact fun _ _ _ => allB
    · simp [eq]
  have sj j (hj : j ∈ K) : slot j < U.length := by
    have lt := (atName j hj).1
    rw [← select_end A initial U]
    exact select_strict A initial U (show f j < (trace id A U).length by rwa [aU])
  have order i (hi : i ∈ K) j (hj : j ∈ K) (lt : i < j) : slot i < slot j :=
    select_strict A initial U
      (mono.lt_iff_lt.mp
        (by simpa only [(atName i hi).2, (atName j hj).2] using lt :
          select A initial V (f i) < select A initial V (f j)))
  have dis i (hi : i ∈ J) j (hj : j ∈ J) e (a : slot i ≤ e) (b : e < slot (i + 1)) (c : slot j ≤ e)
    (d : e < slot (j + 1)) : i = j := by
    have ordered i (h : i ∈ J) j (h' : j ∈ J) (lt : i < j) : slot (i + 1) ≤ slot j := by
      rcases (show i + 1 ≤ j from lt).eq_or_lt with same | less
      · rw [same]
      · exact (order _ (ends i h).2 _ (ends j h').1 less).le
    rcases lt_trichotomy i j with l | eq | l
    · have := ordered _ hi _ hj l; omega
    · exact eq
    · have := ordered _ hj _ hi l; omega
  -- The ordered spans use disjoint edges, so a single modulus per trace edge suffices.
  obtain ⟨Q, v, moduli, final⟩ :=
    adjacent_duration_class pool J times w slot (fun j => slot (j + 1)) modulus want (U.length - 1)
      T ht (fun j hj => bound j (mem_range.mp (sub hj)))
      (fun j hj =>
        ⟨(order _ (ends j hj).1 _ (ends j hj).2 (by omega)).le, by
          have := sj _ (ends j hj).2; omega⟩)
      dis selectedGaps
  have cap := card_insert_le 0 (insert (V.length - 1) (J ∪ J.image (· + 1)))
  have ks : K.card ≤ 2 + 2 * J.card := by
    have a := card_insert_le (V.length - 1) (J ∪ J.image (· + 1))
    have b := card_union_le J (J.image (· + 1))
    have c := card_image_le (s := J) (f := (· + 1))
    dsimp [K]; omega
  have cheap q (hq : q ∈ S) : Cheap q V r (3 * (V.length.log2 + 1) + 1) :=
    (mem_union.mp hq).elim (cheapA q) (cheapB q)
  have massU q (hq : q ∈ S) : q.mass (q.run U) ≤ r * (3 * (V.length.log2 + 1) + 1) := by
    rcases mem_union.mp hq with h | h
    · have e : q.run U = q.run V :=
        calc
          _ = q.run (trace id A U) := (trace_fold h initial U).symm
          _ = q.run V := by
            rw [aU]; exact trace_fold h initial V
      exact e ▸ (cheap q hq).2
    · exact bU q h ▸ (cheap q hq).2
  have lengthU : U.length ≤ S.card * (r * (3 * (V.length.log2 + 1) + 1)) := by
    have h := trace_cost S initial (W i₀)
    change (key i₀).length + _ ≤ _ at h
    rw [key₀] at h
    apply (Nat.le_add_right ..).trans (h.trans ?_)
    calc
      _ ≤ ∑ _q ∈ S, (r * (3 * (V.length.log2 + 1) + 1)) :=
        sum_le_sum
          (fun q hq => by
            rw [fold_history]; change q.mass (q.run (W i₀)) ≤ _
            rw [sameRun q hq i₀ key₀]; exact massU q hq)
      _ = _ := by simp
  refine
    ⟨S, U, Q, v, J.card, B.card, jSmall.trans (card_filter_le ..), cardB.trans (card_filter_le ..),
      posU, (card_union_le ..).trans (by omega), fun q h => (cheap q h).1, lengthU, moduli, ?_, ?_⟩
  · rw [← key₀]; exact trace_nested id (Subset.rfl : S ⊆ S) initial _
  convert final using 2
  ext i
  have labs : (trace Prod.snd S (z i)).map Prod.snd = key i := trace_map Prod.snd id S initial _
  constructor
  · intro h
    obtain ⟨obj, tr, words, gaps⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨obj, tr, labs.symm.trans words⟩, funext gaps⟩
  · intro h
    obtain ⟨poolMem, gaps⟩ := mem_filter.mp h
    obtain ⟨obj, tr, words⟩ := mem_filter.mp poolMem
    exact mem_filter.mpr ⟨obj, tr, labs.trans words, congrFun gaps⟩

end SeparatingWords.Quarter
