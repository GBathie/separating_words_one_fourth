module

public import Mathlib.Tactic

@[expose] public section

namespace SeparatingWords

open Finset
variable {I A Q : Type*} [DecidableEq I]

/-- At each coordinate the choices are equally weighted. A changed gap that
passes doubles its weight, and a failed gap kills the copy. -/
def factor (changed : I → A → Bool) (passes : I → A → Q → Bool) (i : I) (a : A) (q : Q) : ℕ :=
  if passes i a q then (if changed i a then 2 else 1) else 0

/-- Finite conditional-expectation form of the simultaneous gap filter. -/
theorem choose_filter (copies : Finset A) (coords : Finset I) (choices : Finset Q)
    (nonempty : choices.Nonempty) (changed : I → A → Bool) (passes : I → A → Q → Bool)
    (half :
      ∀ i ∈ coords,
        ∀ a ∈ copies,
          changed i a = true → 2 * (choices.filter (fun q => passes i a q)).card ≤ choices.card)
    (weight : A → ℕ) :
    ∃ choice : I → Q,
      (∀ i ∈ coords, choice i ∈ choices) ∧
        ∑ a ∈ copies, weight a * ∏ i ∈ coords, factor changed passes i a (choice i) ≤
          ∑ a ∈ copies, weight a := by
  classical
    induction coords using Finset.induction_on generalizing weight with
  | empty =>
    obtain ⟨q, _⟩ := nonempty
    exact ⟨fun _ => q, by simp, by simp⟩
  | @insert i s hi ih =>
    let F (a : A) (q : Q) := factor changed passes i a q
    have localBound (a) (ha : a ∈ copies) : ∑ q ∈ choices, F a q ≤ choices.card := by
      by_cases hc : changed i a
      · simpa [F, factor, hc, ← sum_filter, Nat.mul_comm] using half i (mem_insert_self ..) a ha hc
      · simpa [F, factor, hc, ← sum_filter] using (card_filter_le choices (fun q => passes i a q))
    have avg :
      ∑ q ∈ choices, ∑ a ∈ copies, weight a * F a q ≤ choices.card * ∑ a ∈ copies, weight a := by
      rw [sum_comm, mul_sum]
      apply sum_le_sum
      intro a ha
      rw [← mul_sum, Nat.mul_comm choices.card]
      exact Nat.mul_le_mul_left _ (localBound a ha)
    have good : ∃ q ∈ choices, ∑ a ∈ copies, weight a * F a q ≤ ∑ a ∈ copies, weight a := by
      by_contra! h
      have hh := sum_lt_sum_of_nonempty nonempty h
      simp only [sum_const, nsmul_eq_mul] at hh
      exact (not_lt_of_ge avg) hh
    obtain ⟨q, hq, hq'⟩ := good
    obtain ⟨f, hf, hf'⟩ :=
      ih (fun j hj => half j (mem_insert_of_mem hj)) (fun a => weight a * F a q)
    refine ⟨Function.update f i q, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simpa using hq
      · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)] using hf j hj
    · calc
        _ = ∑ a ∈ copies, weight a * F a q * ∏ j ∈ s, factor changed passes j a (f j) := by
          apply sum_congr rfl
          intro a _
          rw [prod_insert hi, Function.update_self, ← mul_assoc]
          congr 1
          apply prod_congr rfl
          intro j hj
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
        _ ≤ _ := hf'.trans hq'

/-- The selected assignment simultaneously bounds the number of changed
coordinates in every passing copy, while keeping every all-moduli match. -/
theorem few_changed_gaps (copies : Finset A) (coords : Finset I) (choices : Finset Q)
    (nonempty : choices.Nonempty) (changed : I → A → Bool) (passes : I → A → Q → Bool)
    (half :
      ∀ i ∈ coords,
        ∀ a ∈ copies,
          changed i a = true → 2 * (choices.filter (fun q => passes i a q)).card ≤ choices.card) :
    ∃ f : I → Q,
      (∀ i ∈ coords, f i ∈ choices) ∧
        ∀ a ∈ copies,
          (∀ i ∈ coords, passes i a (f i) = true) →
            2 ^ (coords.filter (fun i => changed i a)).card ≤ copies.card := by
  classical
  obtain ⟨f, hf, bound⟩ :=
    choose_filter copies coords choices nonempty changed passes half (fun _ => 1)
  simp only [one_mul, sum_const, smul_eq_mul, Nat.mul_one] at bound
  refine ⟨f, hf, fun a ha pass => ?_⟩
  have one :=
    single_le_sum (f := fun b => ∏ i ∈ coords, factor changed passes i b (f i))
      (fun b _ => Nat.zero_le _) ha
  have e :
    ∏ i ∈ coords, factor changed passes i a (f i) =
      2 ^ (coords.filter (fun i => changed i a)).card := by
    calc
      _ = ∏ i ∈ coords, if changed i a then 2 else 1 := by
        apply prod_congr rfl
        intro i hi
        simp [factor, pass i hi]
      _ = _ := by
        rw [← prod_filter]; simp
  rw [← e]
  exact one.trans bound

end SeparatingWords
