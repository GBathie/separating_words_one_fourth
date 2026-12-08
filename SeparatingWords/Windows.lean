module

public import SeparatingWords.SpanCounts

@[expose] public section

namespace SeparatingWords

open Finset
variable {α : Type*} [DecidableEq α] [Inhabited α]

def window (s : List α) (a L : ℕ) :=
  (s.drop a).take L

def starts (s : List α) (L : ℕ) (P : List α → Prop) [DecidablePred P] :=
  (range s.length).filter (fun a => a + L ≤ s.length ∧ P (window s a L))

/-- The bijection between inclusive intervals and fixed-length windows.
A test that fixes a nonempty target word also fixes the endpoint letters. -/
theorem fixed_span_count (s : List (Timed α)) (base : Finset α) (L : ℕ) (hL : 0 < L)
    (P : List (Timed α) → Prop) [DecidablePred P] (len : ∀ z, P z → z.length = L)
    (anchors :
      ∀ z, P z → letterAt (z.map Prod.snd) 0 ∈ base ∧ letterAt (z.map Prod.snd) (L - 1) ∈ base) :
    ((spans s base).filter (fun k => P (segment s k.1 k.2))).card = (starts s L P).card := by
  apply card_bij (fun k _ => k.1)
  · rintro ⟨i, j⟩ h
    obtain ⟨inS, pass⟩ := mem_filter.mp h
    obtain ⟨hi, hj, ij, _, _⟩ := mem_spans.mp inS
    have length_ := len _ pass
    simp only [segment, List.length_take, List.length_drop] at length_
    have eq : j + 1 - i = L := by omega
    exact mem_filter.mpr ⟨mem_range.mpr hi, by omega, by simpa [window, segment, eq] using pass⟩
  · rintro ⟨i, j⟩ h₁ ⟨a, b⟩ h₂ e
    obtain ⟨hi, p₁⟩ := mem_filter.mp h₁
    obtain ⟨ha, p₂⟩ := mem_filter.mp h₂
    obtain ⟨_, hj, ij, _⟩ := mem_spans.mp hi
    obtain ⟨_, hb, ab, _⟩ := mem_spans.mp ha
    have l₁ := len _ p₁
    have l₂ := len _ p₂
    simp only [segment, List.length_take, List.length_drop] at l₁ l₂
    exact
      Prod.ext e
        (by
          dsimp at *; omega)
  · intro i h
    obtain ⟨hi, room, pass⟩ := mem_filter.mp h
    have bound := mem_range.mp hi
    let j := i + L - 1
    have ij : i ≤ j := by
      dsimp [j]; omega
    have hj : j < s.length := by
      dsimp [j]; omega
    have size : j + 1 - i = L := by
      dsimp [j]; omega
    have eq : segment s i j = window s i L := by simp [segment, window, size]
    obtain ⟨first, last⟩ := anchors _ pass
    have get (b : ℕ) (hb : b < L) :
      letterAt ((window s i L).map Prod.snd) b = letterAt (s.map Prod.snd) (i + b) := by
      have l : b < ((window s i L).map Prod.snd).length := by
        simp [window]; omega
      rw [letterAt_eq l,
        letterAt_eq
          (by
            simp; omega)]
      simp [window]
    rw [get 0 hL, Nat.add_zero] at first
    rw [get (L - 1) (by omega)] at last
    have je : i + (L - 1) = j := by
      dsimp [j]; omega
    rw [je] at last
    exact ⟨(i, j), mem_filter.mpr ⟨mem_spans.mpr ⟨bound, hj, ij, first, last⟩, eq ▸ pass⟩, rfl⟩

/-- Two-sided signed object counts are ordinary count differences. -/
theorem signed_pairs {I : Type*} [DecidableEq I] (A B : Finset I) (P : Bool × I → Prop)
    [DecidablePred P] :
    ∑ i ∈ ((({false} : Finset Bool) ×ˢ A) ∪ (({true} : Finset Bool) ×ˢ B)).filter P,
        (if i.1 then (-1 : ℤ) else 1) =
      ((A.filter (fun i => P (false, i))).card : ℤ) - (B.filter (fun i => P (true, i))).card := by
  classical
  rw [filter_union,
    sum_union
      (by
        apply disjoint_left.mpr
        rintro ⟨side, i⟩ h₁ h₂
        obtain ⟨hb, _⟩ := mem_product.mp (mem_filter.mp h₁).1
        obtain ⟨hc, _⟩ := mem_product.mp (mem_filter.mp h₂).1
        simp_all)]
  have side (b : Bool) (S : Finset I) :
    ∑ i ∈ (({b} : Finset Bool) ×ˢ S).filter P, (if i.1 then (-1 : ℤ) else 1) =
      (S.filter (fun i => P (b, i))).card • (if b then (-1 : ℤ) else 1) := by
    rw [← sum_const]
    apply sum_bij (fun i _ => i.2)
    · rintro ⟨d, i⟩ h
      simp at h ⊢
      exact ⟨h.1.1, h.1.2 ▸ h.2⟩
    · rintro ⟨d, i⟩ h₁ ⟨e, j⟩ h₂ eq
      simp at h₁ h₂
      exact Prod.ext (h₁.1.2.symm.trans h₂.1.2) eq
    · intro i hi
      exact ⟨(b, i), by simpa using hi, rfl⟩
    · rintro ⟨d, i⟩ hi
      simp at hi
      simp [hi.1.2]
  rw [side, side]
  simp [sub_eq_add_neg]

end SeparatingWords
