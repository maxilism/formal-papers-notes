/-
Transports solutions between the standalone finite-set representation and the upstream Wang formalization, then characterizes solvability for every round budget. See README.md for the pinned upstream package and replay commands.
-/

import CombineDichotomyCheck
import Papers.arxiv_1511_08232.TimeOptimality

namespace WangRoundCheck

open LowerBoundProof

variable {P V : Type*} [FinEnum P] [DecidableEq P]

private def member (S : Finset P) (p : P) : Bool := decide (p ∈ S)

private theorem card_member (S : Finset P) : PSet.card (member S) = S.card := by
  let xs := (FinEnum.elems (P := P)).filter (member S)
  have heq : xs.toFinset = S := by
    ext p
    simp [xs, member, FinEnum.complete]
  calc
    PSet.card (member S) = xs.length := List.countP_eq_length_filter
    _ = xs.toFinset.card := (List.toFinset_card_of_nodup (FinEnum.nodup.filter _)).symm
    _ = S.card := congrArg Finset.card heq

private theorem translate {p₀ : P} {m d b k : Nat} {B D : Finset P} {σ : Scenario P V}
    (h : Papers.arxiv_1511_08232.IsScenarioWith p₀ m d b k B D σ) :
    IsScenarioWith p₀ m d b k (member B) (member D) σ := by
  refine ⟨?_, (card_member B).trans_le h.card_B, (card_member D).trans_le h.card_D, ?_, ?_⟩
  · intro x hx
    have hb : x ∈ B := by simpa [member] using hx
    simpa [member] using (Finset.disjoint_left.mp h.disjoint hb)
  · intro u hu hb hd q
    exact h.correct_honest u hu (by simpa [member, lastProc, Papers.arxiv_1511_08232.lastProc] using hb) (by simpa [member, lastProc, Papers.arxiv_1511_08232.lastProc] using hd) q
  · intro p hp l hl
    obtain ⟨T, ht, honest⟩ := h.partial_honest p (by simpa [member] using hp) l hl
    exact ⟨member T, (card_member T).trans_le ht, fun u hu hlast q hq =>
      honest u hu hlast q (by simpa [member] using hq)⟩

private theorem toUpstream {p₀ : P} {m d b k : Nat} {F : Algorithm P V k}
    (h : SolvesBA p₀ m d b k F) : Papers.arxiv_1511_08232.SolvesBA p₀ m d b k F where
  validity σ B D hs hp₀ p hp :=
    h.validity σ (member B) (member D) (translate hs) (by simpa [member] using hp₀) p
      (by simpa [member] using hp)
  agreement σ B D hs p hp q hq :=
    h.agreement σ (member B) (member D) (translate hs) p (by simpa [member] using hp) q
      (by simpa [member] using hq)

theorem no_b_add_one {p₀ : P} {m d b : Nat} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hn : 2 ≤ FinEnum.card P) {v₀ v₁ : V} (hne : v₀ ≠ v₁) :
    ¬ SolvableBAIn P V p₀ m d b (b+1) := by
  let : Fintype P := ⟨(FinEnum.elems (P := P)).toFinset, fun p => List.mem_toFinset.mpr (FinEnum.complete p)⟩
  let : Nontrivial V := ⟨⟨v₀, v₁, hne⟩⟩
  have hc : 2 ≤ Fintype.card P := by
    change 2 ≤ (FinEnum.elems (P := P)).toFinset.card
    rwa [List.toFinset_card_of_nodup FinEnum.nodup]
  rintro ⟨F, hF⟩
  exact Papers.arxiv_1511_08232.not_solvesBA_b_add_one_rounds hm hd hc F (toUpstream hF)

omit [DecidableEq P] in
private theorem pad {p₀ : P} {m d b k k' : Nat} (hk : k ≤ k')
    (h : SolvableBAIn P V p₀ m d b k) : SolvableBAIn P V p₀ m d b k' := by
  obtain ⟨F, hF⟩ := h
  refine ⟨fun p v => F p (fun u hu => v u (Nat.lt_of_lt_of_le hu hk)), ?_⟩
  have restrict {σ : Scenario P V} {B D : PSet P} (hs : IsScenarioWith p₀ m d b k' B D σ) :
      IsScenarioWith p₀ m d b k B D σ := {
    disjoint := hs.disjoint
    card_B := hs.card_B
    card_D := hs.card_D
    correct_honest := fun u hu => hs.correct_honest u (Nat.lt_of_lt_of_le hu hk)
    partial_honest := fun p hp l hl => hs.partial_honest p hp l (Nat.lt_of_lt_of_le hl hk)
  }
  exact ⟨fun σ B D hs => hF.validity σ B D (restrict hs),
         fun σ B D hs => hF.agreement σ B D (restrict hs)⟩

/-- Solvability for any round budget, in the local model, using the upstream short-round
lower bound and the standalone exact-threshold theorems. -/
theorem solvable_in_k_iff [DecidableEq V] {p₀ : P} {m d b k : Nat}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hn : 2 ≤ FinEnum.card P) {v₀ v₁ : V} (hne : v₀ ≠ v₁) :
    SolvableBAIn P V p₀ m d b k ↔
      resilienceBound m d b < FinEnum.card P ∧
      (b + 3 ≤ k ∨ (2*m + 2*d + b ≤ FinEnum.card P ∧ b + 2 ≤ k)) := by
  have fast := RefereeDichotomyCheck.universal_b_add_two_iff (p₀ := p₀) (b := b) hm hd hn hne
  obtain ⟨slow, anyRounds⟩ := RefereeDichotomyCheck.universal_b_add_three_and_solvable_iff
    (p₀ := p₀) (b := b) hm hd hn hne
  constructor
  · intro h
    refine ⟨anyRounds.mp ⟨k, h⟩, ?_⟩
    by_cases hs : b + 3 ≤ k
    · exact Or.inl hs
    · refine Or.inr ⟨(fast.mp (pad (by omega) h)).2, ?_⟩
      by_contra hshort
      exact no_b_add_one hm hd hn hne (pad (by omega) h)
  · rintro ⟨hres, hs | ⟨ht, hk⟩⟩
    · exact pad hs (slow.mpr hres)
    · exact pad hk (fast.mpr ⟨hres, ht⟩)

#print axioms solvable_in_k_iff
end WangRoundCheck
