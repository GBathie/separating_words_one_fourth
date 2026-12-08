module

public import Mathlib.Tactic

@[expose] public section

namespace SeparatingWords

variable {α : Type*}

/-- Values outside the first `n` positions are irrelevant. -/
def PeriodOn (w : ℕ → α) (n p : ℕ) : Prop :=
  0 < p ∧ ∀ i, i + p < n → w i = w (i + p)

/-- Following two candidate periods backwards from the last letter forces
both extensions to agree at that letter. This uses only the length
condition needed here, bypassing the full Fine–Wilf theorem. -/
theorem incompatible_short_periods {x y : ℕ → α} {l p q : ℕ} (common : ∀ i < l, x i = y i)
    (last : x l ≠ y l) (room : p + q ≤ l) (px : PeriodOn x (l + 1) p) (qy : PeriodOn y (l + 1) q) :
    False := by
  obtain ⟨hp, px⟩ := px
  obtain ⟨hq, qy⟩ := qy
  let i := l - (p + q)
  have he : i + p + q = l := by
    dsimp [i]; omega
  apply last
  calc
    x l = x (i + q) := by
      simpa only [show i + q + p = l by omega] using (px (i + q) (by omega)).symm
    _ = y (i + q) := common _ (by omega)
    _ = y i := (qy i (by omega)).symm
    _ = x i := (common _ (by omega)).symm
    _ = x (i + p) := px i (by omega)
    _ = y (i + p) := common _ (by omega)
    _ = y l := he ▸ qy (i + p) (by omega)

theorem high_period_extension {x y : ℕ → α} {k : ℕ} (hk : 0 < k)
    (common : ∀ i < 2 * k - 1, x i = y i) (last : x (2 * k - 1) ≠ y (2 * k - 1)) :
    (∀ p < k, ¬PeriodOn x (2 * k) p) ∨ (∀ p < k, ¬PeriodOn y (2 * k) p) := by
  by_contra! h
  obtain ⟨⟨p, hp, px⟩, q, hq, qy⟩ := h
  have he : 2 * k - 1 + 1 = 2 * k := by omega
  exact
    incompatible_short_periods common last (p := p) (q := q) (by omega) (he.symm ▸ px)
      (he.symm ▸ qy)

def OccursAt (s w : ℕ → α) (m a : ℕ) : Prop :=
  ∀ j < m, s (a + j) = w j

theorem occurrences_separated {s w : ℕ → α} {m k a b : ℕ} (periods : ∀ p < k, ¬PeriodOn w m p)
    (ha : OccursAt s w m a) (hb : OccursAt s w m b) (hlt : a < b) : a + k ≤ b := by
  by_contra! h
  apply periods (b - a) (by omega)
  refine ⟨by omega, fun j hj => ?_⟩
  rw [← hb j (by omega), ← ha _ hj]
  congr 1
  omega

end SeparatingWords
