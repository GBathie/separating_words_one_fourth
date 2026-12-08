module

public import SeparatingWords.Multiplicity
public import SeparatingWords.Quarter.Clock

@[expose] public section

namespace SeparatingWords.Quarter

open Finset

/-- All but at most twice the number of exceptions have low multiplicity. -/
theorem heavy_bound {α β : Type*} [DecidableEq α] [DecidableEq β] (S G : Finset α) (label : α → β)
    (r : ℕ) (sub : G ⊆ S) (low : ∀ c, (G.filter (fun i => label i = c)).card ≤ r) :
    (S.filter (fun i => 2 * r < (S.filter (fun j => label j = label i)).card)).card ≤
      2 * (S \ G).card := by
  classical
  let B := S \ G
  let fiber (c : β) := S.filter (fun i => label i = c)
  let heavy := (S.image label).filter (fun c => 2 * r < (fiber c).card)
  have one c (hc : c ∈ heavy) : (fiber c).card ≤ 2 * (B.filter (fun i => label i = c)).card := by
    have e : fiber c = (G.filter (fun i => label i = c)) ∪ (B.filter (fun i => label i = c)) := by
      ext i
      simp only [fiber, B, mem_filter, mem_union, mem_sdiff]
      have := @sub i
      tauto
    have sum := card_union_le (G.filter (fun i => label i = c)) (B.filter (fun i => label i = c))
    rw [← e] at sum
    have := low c
    have := (mem_filter.mp hc).2
    omega
  have partition (T : Finset α) :
    ∑ c ∈ heavy, (T.filter (fun i => label i = c)).card =
      (T.filter (fun i => label i ∈ heavy)).card := by
    simpa using sum_fiberwise_eq_sum_filter T heavy label (fun _ => (1 : ℕ))
  have e :
    S.filter (fun i => 2 * r < (fiber (label i)).card) = S.filter (fun i => label i ∈ heavy) := by
    ext i
    simp only [heavy, mem_filter]
    grind [mem_image_of_mem]
  change (S.filter (fun i => 2 * r < (fiber (label i)).card)).card ≤ _
  rw [e, ← partition S]
  calc
    _ ≤ ∑ c ∈ heavy, 2 * (B.filter (fun i => label i = c)).card := sum_le_sum one
    _ ≤ _ := by
      rw [← mul_sum, partition]; exact Nat.mul_le_mul_left 2 (card_filter_le ..)

/-- The clock and the cut set give a low-frequency descriptor in the middle
half of every index interval. Both sides of this split have length at most
three quarters of the old length, up to rounding. -/
theorem central_splitter {β : Type*} [DecidableEq β] (t actual : ℕ → ℕ) (letter : ℕ → β) (p m : ℕ)
    (cuts : Finset ℕ) (mono : ∀ i j, i < j → j < m → t i < t j)
    (clock : ∀ a l, 0 < l → a + l ≤ m → 8 * (collisions t p a l).card < l)
    (step :
      ∀ i, i + 1 < m → i ∉ cuts → (actual (i + 1) : ZMod p) - t (i + 1) = (actual i : ZMod p) - t i)
    (phase : ∀ i j, letter i = letter j → (actual i : ZMod p) = actual j) (a l : ℕ) (hl : 0 < l)
    (room : a + l ≤ m) :
    ∃ i ∈ Ico (a + l / 4) (a + l - l / 4),
      ((Ico a (a + l)).filter (fun j => letter j = letter i)).card ≤ 2 * (cuts.card + 1) := by
  classical
  let S := Ico a (a + l)
  let bad := (collisions t p a l).image Prod.fst
  let G := S \ bad
  have sub : G ⊆ S := sdiff_subset
  have inj : Set.InjOn (fun i : ℕ => (t i : ZMod p)) (↑G : Set ℕ) := by
    have distinct (i j : ℕ) (hi : i ∈ G) (hj : j ∈ G) (lt : i < j) (eq : (t i : ZMod p) = t j) :
      False := by
      obtain ⟨si, clean⟩ := mem_sdiff.mp hi
      obtain ⟨_, jend⟩ := mem_Ico.mp (sub hj)
      let d := j - i - 1
      have add : i + (d + 1) = j := by
        dsimp [d]; omega
      have dl : d < l := by
        have := (mem_Ico.mp si).1; dsimp [d]; omega
      have dvd : p ∣ t j - t i := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (mono i j lt (by omega)).le, eq, sub_self]
      apply clean
      apply mem_image.mpr
      refine ⟨(i, d), mem_filter.mpr ⟨mem_product.mpr ⟨si, mem_range.mpr dl⟩, ?_⟩, rfl⟩
      change i + (d + 1) < a + l ∧ p ∣ t (i + (d + 1)) - t i
      rw [add]
      exact ⟨jend, dvd⟩
    intro i hi j hj eq
    rcases lt_trichotomy i j with h | h | h
    · exact (distinct i j hi hj h eq).elim
    · exact h
    · exact (distinct j i hj hi h eq.symm).elim
  have gsub : G ⊆ range m := fun i hi => mem_range.mpr ((mem_Ico.mp (sub hi)).2.trans_le room)
  have low c : (G.filter (fun i => letter i = c)).card ≤ cuts.card + 1 := by
    by_cases h : (G.filter (fun i => letter i = c)).Nonempty
    · obtain ⟨j, hj⟩ := h
      apply
        le_trans _
          (phase_multiplicity_on (fun i => (t i : ZMod p)) (fun i => (actual i : ZMod p)) m cuts G
            gsub inj step (actual j))
      apply card_le_card
      intro i hi
      exact
        mem_filter.mpr
          ⟨(mem_filter.mp hi).1, phase i j ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)⟩
    · simp [not_nonempty_iff_eq_empty.mp h]
  have heavy := heavy_bound S G letter (cuts.card + 1) sub low
  have exc : S \ G ⊆ bad := by
    intro i hi
    obtain ⟨si, ng⟩ := mem_sdiff.mp hi
    by_contra nb
    exact ng (mem_sdiff.mpr ⟨si, nb⟩)
  have excSize := (card_le_card exc).trans (card_image_le (s := collisions t p a l) (f := Prod.fst))
  have count := clock a l hl room
  by_contra! h
  have middle :
    Ico (a + l / 4) (a + l - l / 4) ⊆
      S.filter (fun i => 2 * (cuts.card + 1) < (S.filter (fun j => letter j = letter i)).card) := by
    intro i hi
    have := mem_Ico.mp hi
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, h i hi⟩
  have := card_le_card middle
  rw [Nat.card_Ico] at this
  omega

end SeparatingWords.Quarter
