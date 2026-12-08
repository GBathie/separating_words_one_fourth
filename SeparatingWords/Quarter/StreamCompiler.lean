module

public import SeparatingWords.Quarter.Compiler
public import SeparatingWords.Quarter.FactorCount

@[expose] public section

namespace SeparatingWords.Quarter

open Finset Classical
variable {α : Type*} [DecidableEq α] [Inhabited α] [Fintype α]

noncomputable def hits (P : List (Timed α) → Prop) (s : List (Timed α)) :=
  ((spans s univ).filter (fun k => P (segment s k.1 k.2))).card

theorem hits_bound (P : List (Timed α) → Prop) (s : List (Timed α)) : hits P s ≤ s.length ^ 2 := by
  calc
    _ ≤ (spans s univ).card := card_filter_le ..
    _ ≤ (range s.length ×ˢ range s.length).card := card_filter_le ..
    _ = _ := by simp [sq]

theorem compile_streams (X Y : List (Timed α)) (N r T : ℕ) (bx : X.length ≤ N) (by_ : Y.length ≤ N)
    (V : List α) (pos : 0 < V.length) (q : ℕ → ℕ) (want : ℕ → ℤ) (hT : 0 < T)
    (bounds : ∀ j < V.length - 1, 0 < q j ∧ q j ≤ T) (split : Splittable V r)
    (diff :
      (starts X V.length (fullTest V q want)).card ≠ (starts Y V.length (fullTest V q want)).card) :
    ∃ (S : Finset (Probe α)) (U : List α) (Q : ℕ → ℕ) (v : Fin (U.length - 1) → ℤ) (b e : ℕ),
      2 ^ b ≤ 2 * N ^ 2 ∧
        2 ^ e ≤ 2 * N ^ 2 ∧
        0 < U.length ∧
        S.card ≤ 2 + 2 * b + e ∧
        (∀ z ∈ S, z.depth ≤ 3 * (V.length.log2 + 1) + 1) ∧
        U.length ≤ S.card * (r * (3 * (V.length.log2 + 1) + 1)) ∧
        (∀ j, 0 < Q j ∧ Q j ≤ T) ∧
        trace id S U = U ∧ hits (traceTest S U Q v) X ≠ hits (traceTest S U Q v) Y := by
  classical
  let A := spans X univ
  let B := spans Y univ
  let objects := (({false} : Finset Bool) ×ˢ A) ∪ (({true} : Finset Bool) ×ˢ B)
  let stream (i : Bool × ℕ × ℕ) := segment (if i.1 then Y else X) i.2.1 i.2.2
  let weight (i : Bool × ℕ × ℕ) : ℤ := if i.1 then -1 else 1
  have signed (P : List (Timed α) → Prop) :
    ∑ i ∈ objects.filter (fun i => P (stream i)), weight i ≠ 0 ↔ hits P X ≠ hits P Y := by
    change (∑ i ∈ objects.filter _, (if i.1 then (-1 : ℤ) else 1)) ≠ 0 ↔ _
    rw [signed_pairs A B (fun i => P (stream i)), sub_ne_zero]
    simp [hits, stream, A, B]
  have fixed (Z : List (Timed α)) :
    hits (fullTest V q want) Z = (starts Z V.length (fullTest V q want)).card := by
    unfold hits
    convert
      fixed_span_count Z univ _ pos (fullTest V q want)
        (fun z hz => by simpa using congrArg List.length hz.1) (by simp) using
      2
  have disc := (signed (fullTest V q want)).mpr (by rwa [fixed, fixed])
  obtain ⟨S, U, Q, v, b, e, hb, he, hu, hs, dep, len, moduli, strict, out⟩ :=
    compile objects stream weight V r T q want pos split hT bounds disc
  have spanBound (s : List (Timed α)) (bs : s.length ≤ N) : (spans s univ).card ≤ N ^ 2 := by
    calc
      _ ≤ (range s.length ×ˢ range s.length).card := card_filter_le ..
      _ ≤ N ^ 2 := by
        simp [sq]; gcongr
  have total : objects.card ≤ 2 * N ^ 2 := by
    have le := card_union_le (({false} : Finset Bool) ×ˢ A) (({true} : Finset Bool) ×ˢ B)
    simp only [card_product, card_singleton, one_mul] at le
    change objects.card ≤ A.card + B.card at le
    have hx : A.card ≤ _ := spanBound X bx
    have hy : B.card ≤ _ := spanBound Y by_
    omega
  exact
    ⟨S, U, Q, v, b, e, hb.trans total, he.trans total, hu, hs, dep, len, moduli, strict,
      (signed _).mp out⟩

theorem hits_eq_total {σ : Type*} [DecidableEq σ] (M : FactorMachine (Timed α) σ)
    (s : List (Timed α)) : hits (fun z => M.walk z = some M.finish) s = M.total s := by
  classical
  let H := (spans s univ).filter (fun k => M.walk (segment s k.1 k.2) = some M.finish)
  have hH : hits (fun z => M.walk z = some M.finish) s = H.card := by
    unfold hits H; congr 1; exact filter_congr_decidable ..
  rw [hH]
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := range s.length)
      (by
        intro k hk; exact mem_range.mpr (mem_spans.mp (mem_filter.mp hk).1).2.1)]
  apply sum_congr rfl
  intro b hb
  have lt := mem_range.mp hb
  have l : (s.take (b + 1)).length = b + 1 := by
    simp; omega
  unfold FactorMachine.ways
  rw [l]
  apply card_bij (fun k _ => k.1)
  · rintro ⟨a, j⟩ hh
    obtain ⟨h, rfl⟩ := mem_filter.mp hh
    obtain ⟨bound, ok⟩ := mem_filter.mp h
    obtain ⟨_, _, ab, _⟩ := mem_spans.mp bound
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), by simpa [List.drop_take, segment] using ok⟩
  · rintro ⟨a, j⟩ h ⟨a', j'⟩ h' e
    exact Prod.ext e ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm)
  · intro a ha
    obtain ⟨range_, ok⟩ := mem_filter.mp ha
    have ab : a ≤ b := by
      by_contra! h
      rw [List.drop_eq_nil_of_le (by omega)] at ok
      exact M.distinct (Option.some.inj ok)
    exact
      ⟨(a, b),
        mem_filter.mpr
          ⟨mem_filter.mpr
              ⟨mem_spans.mpr ⟨by omega, lt, ab, mem_univ _, mem_univ _⟩, by
                simpa [List.drop_take, segment] using ok⟩,
            rfl⟩,
        rfl⟩

end SeparatingWords.Quarter
