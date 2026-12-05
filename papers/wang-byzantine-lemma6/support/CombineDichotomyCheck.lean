/-
Transfers upper-bound solutions to the finite-set representation used in LowerBoundProof and combines the bounds to characterize solvability in b + 2 and b + 3 rounds.
-/

import ExactThresholdProof
import LowerBoundProof

namespace RefereeDichotomyCheck

universe u v

/-- Exact transport of `FinEnum` from `LowerBoundProof` to `ExactThresholdProof`. -/
@[instance_reducible]
def toExactFinEnum {P : Type u} (inst : LowerBoundProof.FinEnum P) : ExactThresholdProof.FinEnum P where
  elems := inst.elems
  nodup := inst.nodup
  complete := inst.complete

theorem exact_solvesBA_to_lb {P : Type u} {V : Type v}
    [inst : LowerBoundProof.FinEnum P] {p₀ : P} {m d b k : Nat}
    {F : LowerBoundProof.Algorithm P V k}
    (h : @ExactThresholdProof.SolvesBA P V (toExactFinEnum inst) p₀ m d b k F) :
    LowerBoundProof.SolvesBA p₀ m d b k F := by
  letI : ExactThresholdProof.FinEnum P := toExactFinEnum inst
  exact {
    validity := fun σ B D hσ hp₀ p hp =>
      h.validity σ B D
        ⟨hσ.disjoint, hσ.card_B, hσ.card_D, hσ.correct_honest, hσ.partial_honest⟩ hp₀ p hp
    agreement := fun σ B D hσ p hp q hq =>
      h.agreement σ B D
        ⟨hσ.disjoint, hσ.card_B, hσ.card_D, hσ.correct_honest, hσ.partial_honest⟩ p hp q hq
  }

/-- **COMPLETE UNIVERSAL `(b + 2)`-ROUND CHARACTERIZATION (ALL `b ≥ 0, m ≥ 1, d ≥ 1, n ≥ 2`)**:
Combining `ExactThresholdProof.solvesBA_exactFastBA_tight` and
`LowerBoundProof.not_solvesBA_b_add_two_of_lt_two_m_add_two_d_add_b` (+ Lemmas 3, 4, `n ≤ 3b`). -/
theorem universal_b_add_two_iff {P : Type u} {V : Type v}
    [inst : LowerBoundProof.FinEnum P] [DecidableEq P] [DecidableEq V]
    {p₀ : P} {m d b : Nat} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hn2 : 2 ≤ LowerBoundProof.FinEnum.card P)
    {v₀ v₁ : V} (hne : v₀ ≠ v₁) :
    LowerBoundProof.SolvableBAIn P V p₀ m d b (b + 2) ↔
      LowerBoundProof.resilienceBound m d b < LowerBoundProof.FinEnum.card P ∧
      2 * m + 2 * d + b ≤ LowerBoundProof.FinEnum.card P := by
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨?_, ?_⟩
    · rw [LowerBoundProof.resilienceBound_lt_iff]
      refine ⟨?_, ?_, ?_⟩
      · by_cases h : 2 * m + d + 2 * b < LowerBoundProof.FinEnum.card P
        · exact h
        · exfalso; exact LowerBoundProof.not_solvesBA_of_le_two_m_add_d_add_two_b hm hd hn2 (by omega) hne F hF
      · by_cases h : 2 * d + m + 2 * b < LowerBoundProof.FinEnum.card P
        · exact h
        · exfalso; exact LowerBoundProof.not_solvesBA_of_le_two_d_add_m_add_two_b hm hd hn2 (by omega) hne F hF
      · by_cases h : 3 * b < LowerBoundProof.FinEnum.card P
        · exact h
        · exfalso
          by_cases hn3 : 3 ≤ LowerBoundProof.FinEnum.card P
          · exact LowerBoundProof.not_solvesBA_of_le_three_b hn3 (by omega) hne F hF
          · exact LowerBoundProof.not_solvesBA_of_le_two_m_add_d_add_two_b hm hd hn2 (by omega) hne F hF
    · by_cases h : 2 * m + 2 * d + b ≤ LowerBoundProof.FinEnum.card P
      · exact h
      · exfalso
        exact LowerBoundProof.not_solvesBA_b_add_two_of_lt_two_m_add_two_d_add_b hm hd hn2 (by omega) hne F hF
  · rintro ⟨hres, h2m2db⟩
    letI : ExactThresholdProof.FinEnum P := toExactFinEnum inst
    exact ⟨ExactThresholdProof.exactFastBAAlg v₀ p₀ m d b,
      exact_solvesBA_to_lb (ExactThresholdProof.solvesBA_exactFastBA_tight v₀ p₀ m d b hres h2m2db)⟩

/-- **COMPLETE UNIVERSAL `(b + 3)`-ROUND & GENERAL SOLVABILITY CHARACTERIZATION
(ALL `b ≥ 0, m ≥ 1, d ≥ 1, n ≥ 2`)**:
Combining `ExactThresholdProof.solvesBA_theorem1` and `LowerBoundProof`'s resilience lower bounds. -/
theorem universal_b_add_three_and_solvable_iff {P : Type u} {V : Type v}
    [inst : LowerBoundProof.FinEnum P] [DecidableEq P] [DecidableEq V]
    {p₀ : P} {m d b : Nat} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hn2 : 2 ≤ LowerBoundProof.FinEnum.card P)
    {v₀ v₁ : V} (hne : v₀ ≠ v₁) :
    (LowerBoundProof.SolvableBAIn P V p₀ m d b (b + 3) ↔
      LowerBoundProof.resilienceBound m d b < LowerBoundProof.FinEnum.card P) ∧
    ((∃ k, LowerBoundProof.SolvableBAIn P V p₀ m d b k) ↔
      LowerBoundProof.resilienceBound m d b < LowerBoundProof.FinEnum.card P) := by
  have hnec : ∀ k, LowerBoundProof.SolvableBAIn P V p₀ m d b k →
      LowerBoundProof.resilienceBound m d b < LowerBoundProof.FinEnum.card P := by
    rintro k ⟨F, hF⟩
    rw [LowerBoundProof.resilienceBound_lt_iff]
    refine ⟨?_, ?_, ?_⟩
    · by_cases h : 2 * m + d + 2 * b < LowerBoundProof.FinEnum.card P
      · exact h
      · exfalso; exact LowerBoundProof.not_solvesBA_of_le_two_m_add_d_add_two_b hm hd hn2 (by omega) hne F hF
    · by_cases h : 2 * d + m + 2 * b < LowerBoundProof.FinEnum.card P
      · exact h
      · exfalso; exact LowerBoundProof.not_solvesBA_of_le_two_d_add_m_add_two_b hm hd hn2 (by omega) hne F hF
    · by_cases h : 3 * b < LowerBoundProof.FinEnum.card P
      · exact h
      · exfalso
        by_cases hn3 : 3 ≤ LowerBoundProof.FinEnum.card P
        · exact LowerBoundProof.not_solvesBA_of_le_three_b hn3 (by omega) hne F hF
        · exact LowerBoundProof.not_solvesBA_of_le_two_m_add_d_add_two_b hm hd hn2 (by omega) hne F hF
  have hsuf : LowerBoundProof.resilienceBound m d b < LowerBoundProof.FinEnum.card P →
      LowerBoundProof.SolvableBAIn P V p₀ m d b (b + 3) := by
    intro hres
    letI : ExactThresholdProof.FinEnum P := toExactFinEnum inst
    exact ⟨ExactThresholdProof.theorem1BAAlg v₀ p₀ m d b,
      exact_solvesBA_to_lb (ExactThresholdProof.solvesBA_theorem1 v₀ p₀ m d b hres)⟩
  exact ⟨⟨hnec (b + 3), hsuf⟩, ⟨fun ⟨k, hk⟩ => hnec k hk, fun hres => ⟨b + 3, hsuf hres⟩⟩⟩

#print axioms universal_b_add_two_iff
#print axioms universal_b_add_three_and_solvable_iff

end RefereeDichotomyCheck
