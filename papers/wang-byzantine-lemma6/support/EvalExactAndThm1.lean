import ExactThresholdProof

open ExactThresholdProof

namespace RefereeExactCheck

/-- Exact counterexample witnessing the minor hypothesis gap:
`fastRoundBound m d b ≤ n` does NOT imply `resilienceBound m d b < n` when
`m = 0, d ≥ 1` (or `d = 0, m ≥ 1`) at equality `n = 2d + 2b` (resp. `n = 2m + 2b`). -/
theorem fastRoundBound_not_implies_resilienceBound_lt_degen :
    fastRoundBound 0 1 0 ≤ 2 ∧ ¬ (resilienceBound 0 1 0 < 2) ∧
    fastRoundBound 1 0 0 ≤ 2 ∧ ¬ (resilienceBound 1 0 0 < 2) ∧
    fastRoundBound 0 2 1 ≤ 6 ∧ ¬ (resilienceBound 0 2 1 < 6) := by
  decide

/-- However, `exactFastBAAlg` ITSELF solves BA unconditionally under `fastRoundBound m d b ≤ n`
for ALL `m, d, b : Nat` (even violating Wang et al.'s `m = 0 ↔ d = 0` convention)! -/
theorem solvesBA_exactFastBA_of_fastRoundBound {P : Type u} {V : Type v}
    [FinEnum P] [DecidableEq P] [DecidableEq V]
    (bot : V) (p₀ : P) (m d b : Nat)
    (hn : fastRoundBound m d b ≤ FinEnum.card P) :
    SolvesBA p₀ m d b (b + 2) (exactFastBAAlg bot p₀ m d b) := by
  have h2m2d2b : 2 * m + 2 * d + 2 * b ≤ FinEnum.card P := by
    unfold fastRoundBound at hn; omega
  have h3b1 : 3 * b + 1 ≤ FinEnum.card P := by
    unfold fastRoundBound at hn; omega
  by_cases hmd : m = 0 ∨ d = 0
  · unfold exactFastBAAlg
    simp only [hmd, ↓reduceIte]
    exact solvesBA_om_of_m0_or_d0 (by omega) hmd (by omega)
  · have hn_res : resilienceBound m d b < FinEnum.card P := by
      rw [resilienceBound_lt_iff]; omega
    exact solvesBA_exactFastBA_tight bot p₀ m d b hn_res (by omega)

/-- The process threshold in a concrete example:
`(16, 2, 3, 4)` does NOT satisfy `resilienceBound 2 3 4 < 16` (since `resilienceBound 2 3 4 = 16`);
the tight sub-`fastRoundBound` instance is `(17, 2, 3, 4)`. -/
theorem note_typo_16_2_3_4 :
    resilienceBound 2 3 4 = 16 ∧
    resilienceBound 2 3 4 < 17 ∧
    2 * 2 + 2 * 3 + 4 ≤ 17 ∧
    17 < fastRoundBound 2 3 4 := by
  decide

/-! ### Executable Lean `#eval` check on DeepMind's exact refuted `(12, 3, 3, 1)` `bappCounterScenario` -/

private def bappR1 (q₁ : Fin 12) : Option Bool :=
  if q₁ = 2 ∨ q₁ = 8 ∨ q₁ = 9 ∨ q₁ = 10 ∨ q₁ = 11 then some true else some false

private def bappR2 (q₁ q₂ : Fin 12) : Option Bool :=
  if q₁ = 0 then some false
  else if q₁ = 1 then if q₂ = 8 ∨ q₂ = 9 ∨ q₂ = 10 then some true else some false
  else if q₁ = 2 then if q₂ = 4 ∨ q₂ = 5 ∨ q₂ = 6 then some false else some true
  else if q₁ = 3 then if q₂ = 8 ∨ q₂ = 9 ∨ q₂ = 10 then some true else some false
  else bappR1 q₁

private def bappR3 (q₁ q₂ q₃ : Fin 12) : Option Bool :=
  if q₂ = 0 then if q₃ = 8 ∨ q₃ = 9 ∨ q₃ = 10 then some true else some false
  else if q₂ = 1 then if q₃ = 4 ∨ q₃ = 5 ∨ q₃ = 6 then some false else bappR2 q₁ 1
  else if q₂ = 2 then if q₃ = 8 ∨ q₃ = 9 ∨ q₃ = 10 then some true else bappR2 q₁ 2
  else if q₂ = 3 then if q₃ = 8 ∨ q₃ = 9 ∨ q₃ = 10 then some true else bappR2 q₁ 3
  else bappR2 q₁ q₂

private def bappR4 (q₁ q₂ q₃ q₄ : Fin 12) : Option Bool :=
  if q₃ = 0 then some false
  else if q₃ = 1 ∨ q₃ = 2 ∨ q₃ = 3 then
    if q₄ = 4 then some false else if q₄ = 8 then some true else bappR3 q₁ q₂ q₃
  else bappR3 q₁ q₂ q₃

private def bappCounterScenario : Scenario (Fin 12) (Option Bool)
  | [] => some false
  | [q₁] => bappR1 q₁
  | [q₁, q₂] => bappR2 q₁ q₂
  | [q₁, q₂, q₃] => bappR3 q₁ q₂ q₃
  | [q₁, q₂, q₃, q₄] => bappR4 q₁ q₂ q₃ q₄
  | _ => some false

#eval (List.finRange 12).map fun p =>
  theorem1BAAlg (none : Option Bool) (0 : Fin 12) 3 3 1 p (viewOf bappCounterScenario 4 p)

/-! ### Executable Lean `#eval` check on sub-`fastRoundBound` `(9, 2, 2, 1)` (`k = b = 1`, `p₀ ∈ D`) -/

private def scen9 : Scenario (Fin 9) Nat
  | [] => 0
  | [q₁] => if q₁ = 2 ∨ q₁ = 3 then 1 else 0  -- p₀=0 ∈ D={0,1} lies to T={2,3}
  | [q₁, q₂] =>
    if q₁ = 8 then 1                          -- B={8} sends 1
    else if q₁ = 0 ∨ q₁ = 1 then
      if q₂ = 2 ∨ q₂ = 3 then 1 else scen9 [q₁]
    else scen9 [q₁]
  | [q₁, q₂, q₃] =>
    if q₂ = 8 then (if q₃.val % 2 = 0 then 1 else 2)  -- B={8} equivocates!
    else if q₂ = 0 ∨ q₂ = 1 then
      if q₃ = 2 ∨ q₃ = 3 then 1 else scen9 [q₁, q₂]
    else scen9 [q₁, q₂]
  | _ => 0

#eval (List.finRange 9).map fun p =>
  exactFastBAAlg (99 : Nat) (0 : Fin 9) 2 2 1 p (viewOf scen9 3 p)

#print axioms solvesBA_exactFastBA_of_fastRoundBound

end RefereeExactCheck
