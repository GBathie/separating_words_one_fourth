module

public import SeparatingWords.Preparation
public import SeparatingWords.Quarter.Binary
public import SeparatingWords.Quarter.Resources
public import SeparatingWords.Quarter.Statement

@[expose] public section

/-! Combine the marker construction, trace compiler, and binary reader to prove the quarter-power bound. -/

namespace SeparatingWords

private theorem length_pos_of_distinct {x y : List Bool} {n : ℕ} (hx : x.length = n)
    (hy : y.length = n) (distinct : x ≠ y) : 0 < n := by
  cases n with
  | zero => simp_all
  | succ => omega

namespace Quarter

open Filter Finset Real Classical

private theorem prepared_quarter (C₀ : ℝ) :
    ∃ K : ℕ,
      0 < K ∧
        ∀ (n : ℕ),
          0 < n →
            ∀ x y : List Bool,
              Prepared x y n (radius n) (radius n) C₀ →
                SeparatesWithin x y ((K * radius n * (logBudget n) ^ 8 : ℕ) : ℝ) := by
  obtain ⟨C₁, h₁, literal⟩ := report_word
  obtain ⟨C₂, h₂, binary⟩ := binary_of_trace
  let B := 1 + poolThreshold + ⌈C₀⌉₊ + ⌈C₁⌉₊ + ⌈C₂⌉₊
  have big : 1 ≤ B := by
    dsimp [B]; omega
  have poolB : poolThreshold ≤ B := by
    dsimp [B]; omega
  have maxC (z : ℝ) (hz : ⌈z⌉₊ ≤ B) : z ≤ B := (Nat.le_ceil z).trans (by exact_mod_cast hz)
  have hc₀ : C₀ ≤ B :=
    maxC _
      (by
        dsimp [B]; omega)
  have hc₁ : C₁ ≤ B :=
    maxC _
      (by
        dsimp [B]; omega)
  have hc₂ : C₂ ≤ B :=
    maxC _
      (by
        dsimp [B]; omega)
  refine
    ⟨coefficient B, by
      dsimp [coefficient]; positivity, fun n hn => ?_⟩
  let s := radius n
  let l := logBudget n
  let t := poolThreshold + l
  have sl : 1 ≤ s := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
  have threshold : poolThreshold ≤ t := Nat.le_add_right ..
  have logt : Real.log n ≤ Real.log 2 * t :=
    (log_envelope n (N := n) (by omega)).2.2.trans
      (mul_le_mul_of_nonneg_left
        (by
          exact_mod_cast
            (show l ≤ t by
              dsimp [t]; omega))
        (by positivity))
  have oriented (x y : List Bool) (Z : Prepared x y n s s C₀)
    (left : Z.a ∈ copies (tag Z.q ∘ Z.X.time) Z.Q Z.N Z.m) :
    SeparatesWithin x y ((coefficient B * s * l ^ 8 : ℕ) : ℝ) := by
    obtain ⟨f, p, V, want, prime, cut, size, gaps, len, split, hits⟩ :=
      literal Z.X Z.Y Z.Q t s (2 * l) Z.q sl hn Z.mpos (radius_degree n) (amplification_bound n)
        threshold logt Z.common left (Z.designated.mp left) Z.sepX Z.sepY
    have tv : 0 < 16 * t := by
      dsimp [t, l, logBudget]; omega
    let : NeZero Z.q := ⟨Z.prime.ne_zero⟩
    let : NeZero p := ⟨prime.ne_zero⟩
    rw [← len] at hits
    obtain ⟨S, U, Q, v, a, b, ba, bb, hU, sc, dep, ls, moduli, fixed, discr⟩ :=
      compile_streams (streamWord Z.X Z.q p) (streamWord Z.Y Z.q p) Z.N (2 * ((2 * Z.N).log2 + 1))
        (16 * t) (by simp [streamWord]) (by simp [streamWord]) V (len ▸ Z.mpos) f want tv
        (fun j hj => ⟨(gaps _ (len ▸ hj)).1.pos, (gaps _ (len ▸ hj)).2.2⟩) split hits
    have marker : Z.marker ≠ [] := by
      intro empty
      have length := Z.marker_length
      simp [empty] at length
      omega
    obtain ⟨P, hP, pSize, sep⟩ :=
      binary Z.X Z.Y sl Z.marker x y S U Q v (16 * t)
        ((Nat.coprime_primes Z.prime prime).mpr cut.ne) Z.prime.pos prime.pos marker hU moduli fixed
        Z.xEnds Z.yEnds discr
    have logn : 0 ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have logN : 0 ≤ Real.log ((Z.N : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) Z.N])
    have logm : 0 ≤ Real.log Z.m := Real.log_nonneg (by exact_mod_cast Z.mpos)
    have qsz := Z.small.trans (mul_le_mul_of_nonneg_right hc₀ (by positivity))
    have psz := size.trans (mul_le_mul_of_nonneg_right hc₁ (by positivity))
    have tally := pSize.trans (mul_le_mul_of_nonneg_right hc₂ (by positivity))
    have ds := letters_bound S _ dep
    rw [len] at ds ls
    push_cast at psz
    apply sep.mono
    apply (Nat.cast_le (α := ℝ)).mpr
    rw [Z.marker_length]
    exact
      resource big sl (Z.length_bound sl) poolB qsz Z.msize Z.mpos
        (by
          have := Z.room; omega)
        psz tally ba bb sc ds ls
  intro x y Z
  by_cases left : Z.a ∈ copies (tag Z.q ∘ Z.X.time) Z.Q Z.N Z.m
  · exact oriented x y Z left
  · exact
      (oriented y x Z.swap
          (by
            change Z.a ∈ copies (tag Z.q ∘ Z.Y.time) Z.Q Z.N Z.m; have := Z.designated; tauto)).symm

/-- An integer-scale budget at every length. This includes the early
separation branches of the marker construction. -/
theorem integer_bound :
    ∃ K : ℝ,
      0 < K ∧
        ∀ (n : ℕ) (x y : List Bool),
          x.length = n →
            y.length = n →
            x ≠ y → SeparatesWithin x y (K * ((radius n : ℝ) * (logBudget n : ℝ) ^ 8)) := by
  obtain ⟨C, hC, prep⟩ := prepare
  obtain ⟨K, hK, hard⟩ := prepared_quarter C
  refine ⟨max (4 * C) K, lt_max_of_lt_left (by positivity), fun n x y hx hy ne => ?_⟩
  have hn := length_pos_of_distinct hx hy ne
  let s := radius n
  let l := logBudget n
  have sp : 0 < s := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
  rcases prep x y n s s hx hy ne sp sp with easy | prepared
  · apply easy.mono
    have log := (log_envelope n (N := n) (by omega)).1
    have sr : (1 : ℝ) ≤ s := by exact_mod_cast sp
    have lr : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by simp [l, logBudget])
    have h₁ : 1 + (s : ℝ) ≤ 2 * s := by linarith
    have h₂ : 1 + Real.log (n + 1) ≤ 2 * (l : ℝ) := by
      change _ ≤ (l : ℝ) at log; linarith
    have h₃ : (l : ℝ) ≤ (l : ℝ) ^ 8 := by simpa using pow_le_pow_right₀ lr (show 1 ≤ 8 by decide)
    calc
      _ ≤ C * (2 * (s : ℝ)) * (2 * (l : ℝ)) := by
        gcongr
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ n + 1 by linarith [Nat.cast_nonneg (α := ℝ) n])]
      _ = (4 * C) * ((s : ℝ) * l) := by ring
      _ ≤ _ :=
        mul_le_mul (le_max_left ..) (mul_le_mul_of_nonneg_left h₃ (by positivity)) (by positivity)
          (le_trans (by positivity : 0 ≤ 4 * C) (le_max_left ..))
  · obtain ⟨Z⟩ := prepared
    apply (hard n hn x y Z).mono
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

end Quarter

open Filter Real

/-- The paper's quarter-power theorem, with a single absolute constant for
every length and both inputs. The logarithm is natural. -/
theorem quarter_separator_for_every_length :
    ∃ C : ℝ,
      0 < C ∧
        ∀ (n : ℕ) (x y : List Bool),
          x.length = n →
            y.length = n →
            x ≠ y →
            ∃ (s : ℕ) (d : DFA Bool (Fin s)),
              (s : ℝ) ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) * (Real.log (2 * (n : ℝ) + 2)) ^ 8 ∧
                (x ∈ d.accepts ↔ y ∉ d.accepts) := by
  obtain ⟨K, hK, bound⟩ := Quarter.integer_bound
  refine ⟨K * 2 * (1 / Real.log 2) ^ 8, by positivity, fun n x y hx hy ne => ?_⟩
  have hn := length_pos_of_distinct hx hy ne
  apply (bound n x y hx hy ne).mono
  have rad := Quarter.radius_le n hn
  have log := Quarter.logBudget_all n
  calc
    _ ≤ K * ((2 * (n : ℝ) ^ (1 / 4 : ℝ)) * ((1 / Real.log 2) * Real.log (2 * (n : ℝ) + 2)) ^ 8) :=
      by gcongr
    _ = _ := by ring

/-- The same theorem in the vocabulary of the standalone statement file. -/
theorem quarter_power_separator_bound : QuarterPowerSeparatorBound := by
  obtain ⟨C, positive, bound⟩ := quarter_separator_for_every_length
  refine ⟨C, positive, fun n x y hx hy distinct => ?_⟩
  obtain ⟨s, M, size, separates⟩ := bound n x y hx hy distinct
  refine ⟨s, M, size, ?_⟩
  change BinaryDFA.Accepts M x ↔ ¬BinaryDFA.Accepts M y at separates
  unfold BinaryDFA.Separates
  tauto

/-- Asymptotic form with the ordinary logarithm of n. -/
theorem one_quarter : WorstCaseBound (fun n => (n : ℝ) ^ (1 / 4 : ℝ) * (Real.log n) ^ 8) := by
  obtain ⟨K, hK, bound⟩ := Quarter.integer_bound
  refine ⟨K * 2 * (3 / Real.log 2) ^ 8, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  intro x y hx hy ne
  apply (bound n x y hx hy ne).mono
  have rad := Quarter.radius_le n (by omega)
  have log := logBudget_le n hn
  calc
    _ ≤ K * ((2 * (n : ℝ) ^ (1 / 4 : ℝ)) * ((3 / Real.log 2) * Real.log n) ^ 8) := by gcongr
    _ = _ := by ring

end SeparatingWords
