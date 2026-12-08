module

public import Mathlib.Data.Int.ModEq
public import SeparatingWords.Sparse

@[expose] public section

namespace SeparatingWords

open Finset
variable {J I : Type*}

/-- Every checked interval assigns its modulus to the edges it traverses.
When two checks share an endpoint they still use disjoint edges. -/
theorem edge_moduli (s : Finset J) (left right q : J → ℕ) {T : ℕ} (ht : 0 < T)
    (bounds : ∀ j ∈ s, 0 < q j ∧ q j ≤ T)
    (disjoint :
      ∀ i ∈ s, ∀ j ∈ s, ∀ e, left i ≤ e → e < right i → left j ≤ e → e < right j → i = j) :
    ∃ Q : ℕ → ℕ, (∀ e, 0 < Q e ∧ Q e ≤ T) ∧ ∀ j ∈ s, ∀ e, left j ≤ e → e < right j → Q e = q j := by
  classical
  let covers e j := j ∈ s ∧ left j ≤ e ∧ e < right j
  let Q e := if h : ∃ j, covers e j then q h.choose else 1
  refine ⟨Q, fun e => ?_, fun j hj e lo hi => ?_⟩
  · dsimp [Q]
    split
    · rename_i h
      exact bounds _ h.choose_spec.1
    · omega
  · have h : ∃ j, covers e j := ⟨j, hj, lo, hi⟩
    have eq := disjoint h.choose h.choose_spec.1 j hj e h.choose_spec.2.1 h.choose_spec.2.2 lo hi
    simp [Q, h, eq]

theorem modEq_duration (a b : ℕ → ℤ) (q : ℤ) {lo hi : ℕ} (h : lo ≤ hi)
    (gap : ∀ e, lo ≤ e → e < hi → a (e + 1) - a e ≡ b (e + 1) - b e [ZMOD q]) :
    a hi - a lo ≡ b hi - b lo [ZMOD q] := by
  induction hi, h using Nat.le_induction with
  | base => simp
  | succ hi le ih =>
    have prev := ih (fun e he lt => gap e he (by omega))
    simpa only [sub_add_sub_cancel] using (gap hi le (by omega)).add prev

/-- Refine passing counts by all adjacent gap residues. The resulting
class automatically passes the original longer duration tests. -/
theorem adjacent_duration_class (objects : Finset I) (s : Finset J) (time : I → ℕ → ℤ)
    (weight : I → ℤ) (left right q : J → ℕ) (res : J → ℤ) (L T : ℕ) (ht : 0 < T)
    (bounds : ∀ j ∈ s, 0 < q j ∧ q j ≤ T) (slots : ∀ j ∈ s, left j ≤ right j ∧ right j ≤ L)
    (disjoint : ∀ i ∈ s, ∀ j ∈ s, ∀ e, left i ≤ e → e < right i → left j ≤ e → e < right j → i = j)
    (diff :
      ∑ i ∈ objects.filter (fun i => ∀ j ∈ s, (time i (right j) - time i (left j)) % q j = res j),
          weight i ≠
        0) :
    ∃ (Q : ℕ → ℕ) (v : Fin L → ℤ),
      (∀ e, 0 < Q e ∧ Q e ≤ T) ∧
        ∑
            i ∈
              objects.filter
                (fun i => (fun e : Fin L => (time i (e.val + 1) - time i e.val) % Q e.val) = v),
            weight i ≠
          0 := by
  classical
  obtain ⟨Q, hQ, h⟩ := edge_moduli s left right q ht bounds disjoint
  let ok i := ∀ j ∈ s, (time i (right j) - time i (left j)) % q j = res j
  let signature i (e : Fin L) := (time i (e.val + 1) - time i e.val) % Q e.val
  obtain ⟨v, hv, hd⟩ := discrepant_fiber (objects.filter ok) signature weight diff
  obtain ⟨i, hi, he⟩ := mem_image.mp hv
  have good := (mem_filter.mp hi).2
  refine ⟨Q, v, hQ, ?_⟩
  have eq :
    (objects.filter ok).filter (fun i => signature i = v) =
      objects.filter (fun i => signature i = v) := by
    ext z
    simp only [mem_filter]
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun hh => ⟨⟨hh.1, ?_⟩, hh.2⟩⟩
    intro j hj
    have take (e : ℕ) (lo : left j ≤ e) (hi : e < right j) :
      time z (e + 1) - time z e ≡ time i (e + 1) - time i e [ZMOD q j] := by
      have index : e < L := hi.trans_le (slots j hj).2
      have comp := congrFun (hh.2.trans he.symm) ⟨e, index⟩
      change _ % (Q e : ℤ) = _ % (Q e : ℤ) at comp
      rwa [h j hj e lo hi] at comp
    exact Eq.trans (modEq_duration _ _ _ (slots j hj).1 take) (good j hj)
  rwa [eq] at hd

end SeparatingWords
