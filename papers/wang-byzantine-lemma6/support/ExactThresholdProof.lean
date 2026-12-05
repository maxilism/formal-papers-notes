/-
The alternating tree resolver attains the process threshold for b + 2 rounds and the resilience threshold for b + 3 rounds in the dynamic partial-Byzantine agreement model of Wang et al.
-/

namespace ExactThresholdProof

universe u v

/-! ### Minimal Finite Enumeration & Decidable Finite Subsets (`PSet`) -/

class FinEnum (P : Type u) where
  elems : List P
  nodup : elems.Nodup
  complete : ∀ x : P, x ∈ elems

def FinEnum.card (P : Type u) [FinEnum P] : Nat :=
  (FinEnum.elems (P := P)).length

instance instFinEnumFin (n : Nat) : FinEnum (Fin n) where
  elems := List.finRange n
  nodup := List.nodup_finRange n
  complete := List.mem_finRange

abbrev PSet (P : Type u) := P → Bool

section PSetOps
variable {P : Type u} [FinEnum P]

def PSet.card (A : PSet P) : Nat := (FinEnum.elems (P := P)).countP A
def PSet.empty : PSet P := fun _ => false
def PSet.univ : PSet P := fun _ => true
def PSet.union (A B : PSet P) : PSet P := fun x => A x || B x
def PSet.inter (A B : PSet P) : PSet P := fun x => A x && B x
def PSet.sdiff (A B : PSet P) : PSet P := fun x => A x && !(B x)
def PSet.erase [DecidableEq P] (A : PSet P) (y : P) : PSet P := fun x => A x && decide (x ≠ y)
def PSet.insert [DecidableEq P] (y : P) (A : PSet P) : PSet P := fun x => decide (x = y) || A x
def PSet.ofList [DecidableEq P] (w : List P) : PSet P := fun x => decide (x ∈ w)
def PSet.Disjoint (A B : PSet P) : Prop := ∀ x : P, A x = true → B x = false

private theorem countP_mono {α : Type u} (l : List α) {p q : α → Bool}
    (h : ∀ x ∈ l, p x = true → q x = true) : l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.countP_cons]
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    have ha := h a (List.mem_cons_self ..)
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

private theorem countP_congr {α : Type u} (l : List α) {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.countP p = l.countP q := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.countP_cons, h a (List.mem_cons_self ..)]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem countP_partition {α : Type u} (l : List α) (A Q : α → Bool) :
    l.countP A = l.countP (fun x => A x && Q x) + l.countP (fun x => A x && !(Q x)) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.countP_cons]
    cases A a <;> cases Q a <;> simp <;> omega

private theorem countP_union_le {α : Type u} (l : List α) (A B : α → Bool) :
    l.countP (fun x => A x || B x) ≤ l.countP A + l.countP B := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.countP_cons]
    cases A a <;> cases B a <;> simp <;> omega

private theorem countP_disj_add {α : Type u} (l : List α) (A B : α → Bool)
    (hdisj : ∀ x ∈ l, A x = true → B x = false) :
    l.countP (fun x => A x || B x) = l.countP A + l.countP B := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.countP_cons]
    have htl := ih (fun x hx => hdisj x (List.mem_cons_of_mem a hx))
    have ha := hdisj a (List.mem_cons_self ..)
    cases hA : A a <;> cases hB : B a <;> simp_all <;> omega

private theorem countP_eq_zero {α : Type u} (l : List α) (p : α → Bool)
    (h : ∀ x ∈ l, p x = false) : l.countP p = 0 := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.countP_cons, h a (List.mem_cons_self ..)]
    simp [ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem countP_eq_one_of_mem {α : Type u} [DecidableEq α] (l : List α) (y : α)
    (hnd : l.Nodup) (hmem : y ∈ l) : l.countP (fun x => decide (x = y)) = 1 := by
  induction l with
  | nil => cases hmem
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.countP_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · have h0 : tl.countP (fun x => decide (x = y)) = 0 :=
        countP_eq_zero tl _ (fun x hx => by
          simp only [decide_eq_false_iff_not]
          exact fun he => hnd.1 (he ▸ hx))
      simp [h0]
    · have hne : a ≠ y := fun he => hnd.1 (he ▸ htl)
      simp [hne, ih hnd.2 htl]

private theorem exists_of_countP_pos {α : Type u} (l : List α) (p : α → Bool)
    (h : 0 < l.countP p) : ∃ x ∈ l, p x = true :=
  List.countP_pos_iff.mp h

theorem PSet.card_univ : PSet.card (PSet.univ (P := P)) = FinEnum.card P := by
  unfold PSet.card PSet.univ FinEnum.card; simp

theorem PSet.card_empty : PSet.card (PSet.empty (P := P)) = 0 := by
  unfold PSet.card PSet.empty; simp

theorem PSet.card_mono {A B : PSet P} (h : ∀ x, A x = true → B x = true) :
    PSet.card A ≤ PSet.card B := countP_mono _ (fun x _ => h x)

theorem PSet.card_congr {A B : PSet P} (h : ∀ x, A x = B x) :
    PSet.card A = PSet.card B := countP_congr _ (fun x _ => h x)

theorem PSet.card_partition (A Q : PSet P) :
    PSet.card A = PSet.card (PSet.inter A Q) + PSet.card (PSet.sdiff A Q) :=
  countP_partition _ A Q

theorem PSet.card_union_le (A B : PSet P) :
    PSet.card (PSet.union A B) ≤ PSet.card A + PSet.card B :=
  countP_union_le _ A B

theorem PSet.card_disj_union {A B : PSet P} (h : PSet.Disjoint A B) :
    PSet.card (PSet.union A B) = PSet.card A + PSet.card B :=
  countP_disj_add _ A B (fun x _ => h x)

theorem PSet.card_singleton [DecidableEq P] (y : P) : PSet.card (fun x : P => decide (x = y)) = 1 :=
  countP_eq_one_of_mem FinEnum.elems y FinEnum.nodup (FinEnum.complete y)

theorem PSet.card_erase [DecidableEq P] {A : PSet P} {y : P} (hy : A y = true) :
    PSet.card (PSet.erase A y) + 1 = PSet.card A := by
  have hpart := PSet.card_partition A (fun x => decide (x = y))
  have h1 : PSet.card (PSet.inter A (fun x => decide (x = y))) = 1 := by
    have heq : ∀ x, PSet.inter A (fun z => decide (z = y)) x = decide (x = y) := fun x => by
      unfold PSet.inter
      by_cases hxy : x = y
      · subst hxy; simp [hy]
      · simp [hxy]
    rw [PSet.card_congr heq, PSet.card_singleton]
  have h2 : PSet.card (PSet.sdiff A (fun x => decide (x = y))) = PSet.card (PSet.erase A y) :=
    PSet.card_congr fun x => by unfold PSet.sdiff PSet.erase; by_cases hxy : x = y <;> simp [hxy]
  omega

theorem PSet.card_insert_of_false [DecidableEq P] {A : PSet P} {y : P} (hy : A y = false) :
    PSet.card (PSet.insert y A) = PSet.card A + 1 := by
  have hdisj : PSet.Disjoint (fun x => decide (x = y)) A := fun x hx => by
    have : x = y := of_decide_eq_true hx; subst this; exact hy
  have h := PSet.card_disj_union hdisj
  rw [PSet.card_singleton] at h
  change PSet.card (PSet.union (fun x => decide (x = y)) A) = PSet.card A + 1
  omega

theorem PSet.card_ofList_nodup [DecidableEq P] (w : List P) (hnd : w.Nodup) :
    PSet.card (PSet.ofList w) = w.length := by
  induction w with
  | nil =>
    have heq : ∀ x : P, PSet.ofList [] x = PSet.empty x := fun _ => by simp [PSet.ofList, PSet.empty]
    rw [PSet.card_congr heq, PSet.card_empty]; rfl
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    have hnot : PSet.ofList tl a = false := by simp [PSet.ofList, hnd.1]
    have heq : ∀ x, PSet.ofList (a :: tl) x = PSet.insert a (PSet.ofList tl) x := fun x => by
      unfold PSet.ofList PSet.insert
      by_cases hxa : x = a <;> simp [hxa]
    rw [PSet.card_congr heq, PSet.card_insert_of_false hnot, ih hnd.2]; simp

theorem PSet.card_sdiff_sub {A B : PSet P} (hsub : ∀ x, B x = true → A x = true) :
    PSet.card (PSet.sdiff A B) + PSet.card B = PSet.card A := by
  have hpart := PSet.card_partition A B
  have hinter : PSet.card (PSet.inter A B) = PSet.card B :=
    PSet.card_congr fun x => by
      unfold PSet.inter
      cases hBx : B x
      · simp
      · simp [hsub x hBx]
  omega

theorem PSet.card_sdiff_le_sub (A B : PSet P) :
    PSet.card A ≤ PSet.card (PSet.sdiff A B) + PSet.card B := by
  have hpart := PSet.card_partition A B
  have hle : PSet.card (PSet.inter A B) ≤ PSet.card B :=
    PSet.card_mono fun x hx => (Bool.and_eq_true .. |>.mp hx).2
  omega

theorem PSet.card_sdiff_ofList_nodup [DecidableEq P] (w : List P) (hnd : w.Nodup) :
    PSet.card (PSet.sdiff PSet.univ (PSet.ofList w)) + w.length = FinEnum.card P := by
  have h := PSet.card_sdiff_sub (A := PSet.univ (P := P)) (B := PSet.ofList w) (fun _ _ => rfl)
  rw [PSet.card_univ, PSet.card_ofList_nodup w hnd] at h
  exact h

end PSetOps

/-! ### Exact Model Definitions (matching `Defs.lean`) -/

def resilienceBound (m d b : Nat) : Nat :=
  max (max (2 * m + d) (2 * d + m)) b + 2 * b

theorem resilienceBound_lt_iff {n m d b : Nat} :
    resilienceBound m d b < n ↔
      2 * m + d + 2 * b < n ∧ 2 * d + m + 2 * b < n ∧ 3 * b < n := by
  unfold resilienceBound; omega

def fastRoundBound (m d b : Nat) : Nat :=
  max (2 * m + 2 * d) (b + 1) + 2 * b

def lastProc {P : Type u} (p₀ : P) (u : List P) : P := u.getLastD p₀

@[simp] theorem lastProc_nil {P : Type u} (p₀ : P) : lastProc p₀ [] = p₀ := rfl
@[simp] theorem lastProc_append_singleton {P : Type u} (p₀ : P) (u : List P) (q : P) :
    lastProc p₀ (u ++ [q]) = q := by simp [lastProc]

/-- Strict ancestors of `lastProc p₀ w` in the path `p₀ :: w`: all elements of `p₀ :: w` except
its last element. Always has length `w.length`. -/
def strictAnc {P : Type u} (p₀ : P) (w : List P) : List P :=
  (p₀ :: w).dropLast

theorem strictAnc_length {P : Type u} (p₀ : P) (w : List P) :
    (strictAnc p₀ w).length = w.length := by
  unfold strictAnc; simp

theorem strictAnc_append_singleton {P : Type u} (p₀ : P) (w : List P) (l : P) :
    strictAnc p₀ (w ++ [l]) = p₀ :: w := by
  unfold strictAnc
  have h : p₀ :: (w ++ [l]) = (p₀ :: w) ++ [l] := rfl
  rw [h, List.dropLast_concat]

theorem strictAnc_concat_lastProc {P : Type u} (p₀ : P) (w : List P) :
    strictAnc p₀ w ++ [lastProc p₀ w] = p₀ :: w := by
  induction w generalizing p₀ with
  | nil => simp [strictAnc, lastProc]
  | cons a tl ih =>
    cases tl with
    | nil => simp [strictAnc, lastProc]
    | cons b rest =>
      have hsub := ih a
      unfold strictAnc at hsub ⊢
      have hl : lastProc p₀ (a :: b :: rest) = lastProc a (b :: rest) := by
        unfold lastProc
        have hne : (b :: rest) ≠ [] := List.cons_ne_nil b rest
        simp only [List.getLastD]
        cases hget : (b :: rest).getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hget) hne
        | some y => rfl
      rw [hl]
      change (p₀ :: (a :: b :: rest).dropLast) ++ [lastProc a (b :: rest)] = p₀ :: a :: b :: rest
      rw [List.cons_append, hsub]

theorem mem_cons_iff_mem_strictAnc_or_eq_lastProc {P : Type u} (p₀ : P) (w : List P) (y : P) :
    y ∈ p₀ :: w ↔ y ∈ strictAnc p₀ w ∨ y = lastProc p₀ w := by
  rw [← strictAnc_concat_lastProc p₀ w]
  simp

theorem lastProc_not_mem_strictAnc {P : Type u} {p₀ : P} {w : List P} (hnd : (p₀ :: w).Nodup) :
    lastProc p₀ w ∉ strictAnc p₀ w := by
  rw [← strictAnc_concat_lastProc p₀ w] at hnd
  intro hmem
  have h1 := List.nodup_append.mp hnd
  exact h1.2.2 (lastProc p₀ w) hmem (lastProc p₀ w) (List.mem_singleton_self _) rfl

theorem strictAnc_nodup {P : Type u} {p₀ : P} {w : List P} (hnd : (p₀ :: w).Nodup) :
    (strictAnc p₀ w).Nodup := by
  rw [← strictAnc_concat_lastProc p₀ w] at hnd
  exact (List.nodup_append.mp hnd).1

abbrev Scenario (P : Type u) (V : Type v) := List P → V
abbrev View (P : Type u) (V : Type v) (k : Nat) := (u : List P) → u.length < k → V
def viewOf {P : Type u} {V : Type v} (σ : Scenario P V) (k : Nat) (p : P) : View P V k :=
  fun u _ => σ (u ++ [p])
abbrev Algorithm (P : Type u) (V : Type v) (k : Nat) := P → View P V k → V

structure IsScenarioWith {P : Type u} {V : Type v} [FinEnum P] (p₀ : P) (m d b k : Nat)
    (B D : PSet P) (σ : Scenario P V) : Prop where
  disjoint : PSet.Disjoint B D
  card_B : PSet.card B ≤ b
  card_D : PSet.card D ≤ m
  correct_honest : ∀ (u : List P), u.length < k →
    B (lastProc p₀ u) = false → D (lastProc p₀ u) = false →
    ∀ q : P, σ (u ++ [q]) = σ u
  partial_honest : ∀ p : P, D p = true → ∀ l < k,
    ∃ T : PSet P, PSet.card T ≤ d ∧
      ∀ (u : List P), u.length = l → lastProc p₀ u = p →
        ∀ q : P, T q = false → σ (u ++ [q]) = σ u

structure SolvesBA {P : Type u} {V : Type v} [FinEnum P] (p₀ : P) (m d b k : Nat)
    (F : Algorithm P V k) : Prop where
  validity : ∀ (σ : Scenario P V) (B D : PSet P),
    IsScenarioWith p₀ m d b k B D σ → B p₀ = false →
    ∀ p : P, B p = false → F p (viewOf σ k p) = σ []
  agreement : ∀ (σ : Scenario P V) (B D : PSet P),
    IsScenarioWith p₀ m d b k B D σ →
    ∀ p : P, B p = false → ∀ q : P, B q = false →
      F p (viewOf σ k p) = F q (viewOf σ k q)

/-! ### Computable Voting Primitives (`strictMajorityOn`, `optVote`, `uniqueAtLeastOn`, `lm3Step`) -/

section ComputableVoting
variable {P : Type u} {V : Type v} [FinEnum P] [DecidableEq V]

def strictMajorityOn (bot : V) (S : PSet P) (f : P → V) : V :=
  match (FinEnum.elems (P := P)).find? (fun x =>
    S x && decide (PSet.card S < 2 * PSet.card (fun y => S y && decide (f y = f x)))) with
  | some x => f x
  | none => bot

theorem strictMajority_unique {S : PSet P} {f : P → V} {v₁ v₂ : V}
    (h₁ : PSet.card S < 2 * PSet.card (fun x => S x && decide (f x = v₁)))
    (h₂ : PSet.card S < 2 * PSet.card (fun x => S x && decide (f x = v₂))) : v₁ = v₂ := by
  by_cases hEq : v₁ = v₂
  · exact hEq
  · exfalso
    have hdisj : PSet.Disjoint (fun x => S x && decide (f x = v₁))
        (fun x => S x && decide (f x = v₂)) := fun x hx => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
      simp [hx.1, show f x ≠ v₂ from fun he => hEq (hx.2.symm.trans he)]
    have hsub : PSet.card (PSet.union (fun x => S x && decide (f x = v₁))
        (fun x => S x && decide (f x = v₂))) ≤ PSet.card S :=
      PSet.card_mono fun x hx => by
        unfold PSet.union at hx; cases hSx : S x <;> simp [hSx] at hx ⊢
    rw [PSet.card_disj_union hdisj] at hsub
    omega

theorem strictMajorityOn_eq_of_lt {bot : V} {S : PSet P} {f : P → V} {v : V}
    (hv : PSet.card S < 2 * PSet.card (fun x => S x && decide (f x = v))) :
    strictMajorityOn bot S f = v := by
  unfold strictMajorityOn
  cases hfind : (FinEnum.elems (P := P)).find? (fun x =>
    S x && decide (PSet.card S < 2 * PSet.card (fun y => S y && decide (f y = f x)))) with
  | some x =>
    have hp := List.find?_some hfind
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact strictMajority_unique hp.2 hv
  | none =>
    exfalso
    have hpos : 0 < PSet.card (fun y => S y && decide (f y = v)) := by omega
    obtain ⟨x, hxmem, hxp⟩ := exists_of_countP_pos FinEnum.elems _ hpos
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hxp
    have hnone := List.find?_eq_none.mp hfind x hxmem
    simp [hxp.1, hxp.2, hv] at hnone

theorem strictMajorityOn_eq_of_bad {bot : V} {S bad : PSet P} {f : P → V} {v : V}
    (hgood : ∀ x, S x = true → bad x = false → f x = v)
    (hcard : 2 * PSet.card (PSet.inter S bad) < PSet.card S) :
    strictMajorityOn bot S f = v := by
  refine strictMajorityOn_eq_of_lt ?_
  have hsub : PSet.card (PSet.sdiff S bad) ≤ PSet.card (fun x => S x && decide (f x = v)) :=
    PSet.card_mono fun x hx => by
      unfold PSet.sdiff at hx
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx
      simp [hx.1, hgood x hx.1 hx.2]
  have hpart := PSet.card_partition S bad
  omega

theorem strictMajorityOn_congr {bot : V} {S : PSet P} {f₁ f₂ : P → V}
    (h : ∀ x, S x = true → f₁ x = f₂ x) :
    strictMajorityOn bot S f₁ = strictMajorityOn bot S f₂ := by
  have hcnt : ∀ v : V, PSet.card (fun y => S y && decide (f₁ y = v)) =
      PSet.card (fun y => S y && decide (f₂ y = v)) := fun v =>
    PSet.card_congr fun y => by cases hSy : S y <;> simp [hSy, h]
  have hpred : ∀ x, (S x && decide (PSet.card S < 2 * PSet.card (fun y => S y && decide (f₁ y = f₁ x)))) =
      (S x && decide (PSet.card S < 2 * PSet.card (fun y => S y && decide (f₂ y = f₂ x)))) := fun x => by
    cases hSx : S x
    · simp
    · simp [h x hSx, hcnt]
  unfold strictMajorityOn
  have hfind_eq :
      (FinEnum.elems (P := P)).find? (fun x => S x && decide (PSet.card S < 2 * PSet.card (fun y => S y && decide (f₁ y = f₁ x)))) =
      (FinEnum.elems (P := P)).find? (fun x => S x && decide (PSet.card S < 2 * PSet.card (fun y => S y && decide (f₂ y = f₂ x)))) := by
    congr 1; funext x; exact hpred x
  rw [hfind_eq]
  cases hf : (FinEnum.elems (P := P)).find? (fun x =>
      S x && decide (PSet.card S < 2 * PSet.card (fun y => S y && decide (f₂ y = f₂ x)))) with
  | none => rfl
  | some x =>
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true] at hp
    exact h x hp.1

def optVote (S : PSet P) (g : P → Option V) (thresh : Nat) : Option V :=
  let act : PSet P := fun x => S x && (g x).isSome
  match (FinEnum.elems (P := P)).find? (fun x =>
    match g x with
    | none => false
    | some v =>
      let cnt := PSet.card (fun y => S y && decide (g y = some v))
      S x && decide (PSet.card act < 2 * cnt) && decide (thresh ≤ cnt)) with
  | some x => g x
  | none => none

theorem optVote_unique {S : PSet P} {g : P → Option V} {v₁ v₂ : V}
    (h₁ : PSet.card (fun x => S x && (g x).isSome) <
      2 * PSet.card (fun x => S x && decide (g x = some v₁)))
    (h₂ : PSet.card (fun x => S x && (g x).isSome) <
      2 * PSet.card (fun x => S x && decide (g x = some v₂))) : v₁ = v₂ := by
  by_cases hEq : v₁ = v₂
  · exact hEq
  · exfalso
    have hdisj : PSet.Disjoint (fun x => S x && decide (g x = some v₁))
        (fun x => S x && decide (g x = some v₂)) := fun x hx => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
      simp [hx.1, show g x ≠ some v₂ from fun he => hEq (Option.some.inj (hx.2.symm.trans he))]
    have hsub : PSet.card (PSet.union (fun x => S x && decide (g x = some v₁))
        (fun x => S x && decide (g x = some v₂))) ≤ PSet.card (fun x => S x && (g x).isSome) :=
      PSet.card_mono fun x hx => by
        unfold PSet.union at hx
        rcases Bool.or_eq_true .. |>.mp hx with h | h <;>
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; simp [h.1, h.2]
    rw [PSet.card_disj_union hdisj] at hsub
    omega

theorem optVote_eq_some {S : PSet P} {g : P → Option V} {thresh : Nat} {v : V}
    (hmaj : PSet.card (fun x => S x && (g x).isSome) <
      2 * PSet.card (fun x => S x && decide (g x = some v)))
    (hth : thresh ≤ PSet.card (fun x => S x && decide (g x = some v))) :
    optVote S g thresh = some v := by
  unfold optVote; dsimp only
  cases hfind : (FinEnum.elems (P := P)).find? (fun x =>
    match g x with
    | none => false
    | some w =>
      let cnt := PSet.card (fun y => S y && decide (g y = some w))
      S x && decide (PSet.card (fun z => S z && (g z).isSome) < 2 * cnt) && decide (thresh ≤ cnt)) with
  | some x =>
    dsimp only
    have hp := List.find?_some hfind
    cases hgx : g x with
    | none => simp [hgx] at hp
    | some w =>
      simp only [hgx, Bool.and_eq_true, decide_eq_true_eq] at hp
      exact congrArg some (optVote_unique hp.1.2 hmaj)
  | none =>
    exfalso
    have hpos : 0 < PSet.card (fun y => S y && decide (g y = some v)) := by omega
    obtain ⟨x, hxmem, hxp⟩ := exists_of_countP_pos FinEnum.elems _ hpos
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hxp
    have hnone := List.find?_eq_none.mp hfind x hxmem
    simp [hxp.1, hxp.2, hmaj, hth] at hnone

theorem optVote_eq_some_of_good_gt_bad {S : PSet P} {g : P → Option V} {thresh : Nat} {v : V}
    (hgt : PSet.card (fun x => S x && (g x).isSome && decide (g x ≠ some v)) <
      PSet.card (fun x => S x && decide (g x = some v)))
    (hth : thresh ≤ PSet.card (fun x => S x && decide (g x = some v))) :
    optVote S g thresh = some v := by
  refine optVote_eq_some ?_ hth
  have hpart := PSet.card_partition (fun x => S x && (g x).isSome) (fun x => decide (g x = some v))
  have h1 : PSet.card (PSet.inter (fun x => S x && (g x).isSome) (fun x => decide (g x = some v))) =
      PSet.card (fun x => S x && decide (g x = some v)) :=
    PSet.card_congr fun x => by
      unfold PSet.inter; cases hSx : S x <;> cases hgx : g x <;> simp [hSx, hgx]
  have h2 : PSet.card (PSet.sdiff (fun x => S x && (g x).isSome) (fun x => decide (g x = some v))) =
      PSet.card (fun x => S x && (g x).isSome && decide (g x ≠ some v)) :=
    PSet.card_congr fun x => by
      unfold PSet.sdiff; cases hSx : S x <;> cases hgx : g x <;> simp [hSx, hgx]
  omega

theorem optVote_eq_some_or_none {S : PSet P} {g : P → Option V} {thresh : Nat} {v : V}
    (hbad : ∀ w : V, w ≠ v → PSet.card (fun x => S x && decide (g x = some w)) < thresh) :
    optVote S g thresh = some v ∨ optVote S g thresh = none := by
  unfold optVote; dsimp only
  cases hfind : (FinEnum.elems (P := P)).find? (fun x =>
    match g x with
    | none => false
    | some w =>
      let cnt := PSet.card (fun y => S y && decide (g y = some w))
      S x && decide (PSet.card (fun z => S z && (g z).isSome) < 2 * cnt) && decide (thresh ≤ cnt)) with
  | none => exact Or.inr rfl
  | some x =>
    have hp := List.find?_some hfind
    cases hgx : g x with
    | none => simp [hgx] at hp
    | some w =>
      simp only [hgx, Bool.and_eq_true, decide_eq_true_eq] at hp
      by_cases hEq : w = v
      · exact Or.inl (by dsimp only; rw [hgx, hEq])
      · exfalso; have := hbad w hEq; omega

theorem optVote_congr {S : PSet P} {g₁ g₂ : P → Option V} {thresh : Nat}
    (h : ∀ x, S x = true → g₁ x = g₂ x) :
    optVote S g₁ thresh = optVote S g₂ thresh := by
  have hact : PSet.card (fun x => S x && (g₁ x).isSome) =
      PSet.card (fun x => S x && (g₂ x).isSome) :=
    PSet.card_congr fun x => by cases hSx : S x <;> simp [hSx, h]
  have hcnt : ∀ v : V, PSet.card (fun x => S x && decide (g₁ x = some v)) =
      PSet.card (fun x => S x && decide (g₂ x = some v)) := fun v =>
    PSet.card_congr fun x => by cases hSx : S x <;> simp [hSx, h]
  have hpred : ∀ x,
      (match g₁ x with
        | none => false
        | some w =>
          let cnt := PSet.card (fun y => S y && decide (g₁ y = some w))
          S x && decide (PSet.card (fun z => S z && (g₁ z).isSome) < 2 * cnt) && decide (thresh ≤ cnt)) =
      (match g₂ x with
        | none => false
        | some w =>
          let cnt := PSet.card (fun y => S y && decide (g₂ y = some w))
          S x && decide (PSet.card (fun z => S z && (g₂ z).isSome) < 2 * cnt) && decide (thresh ≤ cnt)) := fun x => by
    cases hSx : S x
    · cases g₁ x <;> cases g₂ x <;> simp
    · rw [h x hSx]; cases g₂ x <;> simp [hact, hcnt]
  unfold optVote; dsimp only
  have hfeq :
      (FinEnum.elems (P := P)).find? (fun x =>
        match g₁ x with
        | none => false
        | some w =>
          let cnt := PSet.card (fun y => S y && decide (g₁ y = some w))
          S x && decide (PSet.card (fun z => S z && (g₁ z).isSome) < 2 * cnt) && decide (thresh ≤ cnt)) =
      (FinEnum.elems (P := P)).find? (fun x =>
        match g₂ x with
        | none => false
        | some w =>
          let cnt := PSet.card (fun y => S y && decide (g₂ y = some w))
          S x && decide (PSet.card (fun z => S z && (g₂ z).isSome) < 2 * cnt) && decide (thresh ≤ cnt)) := by
    congr 1; funext x; exact hpred x
  rw [hfeq]
  cases hf : (FinEnum.elems (P := P)).find? (fun x =>
      match g₂ x with
      | none => false
      | some w =>
        let cnt := PSet.card (fun y => S y && decide (g₂ y = some w))
        S x && decide (PSet.card (fun z => S z && (g₂ z).isSome) < 2 * cnt) && decide (thresh ≤ cnt)) with
  | none => rfl
  | some x =>
    have hp := List.find?_some hf
    cases hg2 : g₂ x with
    | none => simp [hg2] at hp
    | some w =>
      simp only [hg2, Bool.and_eq_true] at hp
      dsimp only; rw [h x hp.1.1, hg2]

/-- Computable `uniqueAtLeastOn`: returns `some v` iff `v` is the unique value occurring at least
`thresh` times on `S`. -/
def uniqueAtLeastOn (S : PSet P) (f : P → V) (thresh : Nat) : Option V :=
  match (FinEnum.elems (P := P)).find? (fun x =>
    S x && decide (thresh ≤ PSet.card (fun y => S y && decide (f y = f x)))) with
  | none => none
  | some x =>
    if (FinEnum.elems (P := P)).any (fun z =>
        S z && decide (f z ≠ f x) &&
        decide (thresh ≤ PSet.card (fun y => S y && decide (f y = f z))))
    then none
    else some (f x)

theorem uniqueAtLeastOn_eq_some_of_gt_half {S : PSet P} {f : P → V} {thresh : Nat} {v : V}
    (hhalf : PSet.card S < 2 * thresh)
    (hcnt : thresh ≤ PSet.card (fun y => S y && decide (f y = v))) :
    uniqueAtLeastOn S f thresh = some v := by
  have huniq : ∀ w : V, thresh ≤ PSet.card (fun y => S y && decide (f y = w)) → w = v := fun w hw => by
    exact strictMajority_unique (S := S) (f := f) (by omega) (by omega)
  unfold uniqueAtLeastOn
  cases hfind : (FinEnum.elems (P := P)).find? (fun x =>
      S x && decide (thresh ≤ PSet.card (fun y => S y && decide (f y = f x)))) with
  | none =>
    exfalso
    have hpos : 0 < PSet.card (fun y => S y && decide (f y = v)) := by omega
    obtain ⟨x, hxmem, hxp⟩ := exists_of_countP_pos FinEnum.elems _ hpos
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hxp
    have hnone := List.find?_eq_none.mp hfind x hxmem
    simp [hxp.1, hxp.2, hcnt] at hnone
  | some x =>
    have hp := List.find?_some hfind
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    have hfxv : f x = v := huniq (f x) hp.2
    have hany : (FinEnum.elems (P := P)).any (fun z =>
        S z && decide (f z ≠ f x) &&
        decide (thresh ≤ PSet.card (fun y => S y && decide (f y = f z)))) = false := by
      cases ha : (FinEnum.elems (P := P)).any (fun z =>
          S z && decide (f z ≠ f x) &&
          decide (thresh ≤ PSet.card (fun y => S y && decide (f y = f z))))
      · rfl
      · exfalso
        obtain ⟨z, _, hz⟩ := List.any_eq_true.mp ha
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
        exact hz.1.2 ((huniq (f z) hz.2).trans hfxv.symm)
    dsimp only; rw [hany]; simp [hfxv]

theorem le_card_of_uniqueAtLeastOn_eq_some {S : PSet P} {f : P → V} {thresh : Nat} {w : V}
    (hw : uniqueAtLeastOn S f thresh = some w) :
    thresh ≤ PSet.card (fun y => S y && decide (f y = w)) := by
  unfold uniqueAtLeastOn at hw
  cases hfind : (FinEnum.elems (P := P)).find? (fun x =>
      S x && decide (thresh ≤ PSet.card (fun y => S y && decide (f y = f x)))) with
  | none => simp [hfind] at hw
  | some x =>
    simp only [hfind] at hw
    split at hw
    · cases hw
    · have hfx : f x = w := Option.some.inj hw
      have hp := List.find?_some hfind
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      exact hfx ▸ hp.2

/-- Computable 3-round Local-Majority (`LM₃`, Algorithm 1 of Wang et al.). -/
def lm3Step [DecidableEq P] (bot : V) (m b : Nat) (x : P) (g : P → P → V) : V :=
  let thresh := FinEnum.card P - m - b - 1
  (optVote (PSet.erase PSet.univ x) (fun p₁ =>
    uniqueAtLeastOn (PSet.erase PSet.univ p₁) (fun p₂ => g p₁ p₂) thresh) 0).getD bot

private theorem lm3_inner_correct [DecidableEq P] {p₀ : P} {m d b k : Nat} {B D : PSet P}
    {σ : Scenario P V} {pref : List P} (hσ : IsScenarioWith p₀ m d b k B D σ)
    (hn : resilienceBound m d b < FinEnum.card P) (hdpos : 1 ≤ d)
    (hlen : pref.length + 3 ≤ k) (p : P) {p₁ : P} (hp₁B : B p₁ = false) (hp₁D : D p₁ = false) :
    uniqueAtLeastOn (PSet.erase PSet.univ p₁) (fun p₂ => σ (pref ++ [p₁, p₂, p]))
      (FinEnum.card P - m - b - 1) = some (σ (pref ++ [p₁])) := by
  have ⟨h2md, _, _⟩ := resilienceBound_lt_iff.mp hn
  have her : PSet.card (PSet.erase PSet.univ p₁) + 1 = FinEnum.card P := by
    have h := PSet.card_erase (A := PSet.univ (P := P)) (y := p₁) rfl
    rwa [PSet.card_univ] at h
  refine uniqueAtLeastOn_eq_some_of_gt_half (by omega) ?_
  have hgood : PSet.card (PSet.sdiff (PSet.erase PSet.univ p₁) (PSet.union B D)) ≤
      PSet.card (fun p₂ => PSet.erase PSet.univ p₁ p₂ &&
        decide (σ (pref ++ [p₁, p₂, p]) = σ (pref ++ [p₁]))) := by
    refine PSet.card_mono fun p₂ hp₂ => ?_
    unfold PSet.sdiff PSet.union at hp₂
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hp₂
    have hs1 : σ (pref ++ [p₁, p₂]) = σ (pref ++ [p₁]) := by
      have h1 := hσ.correct_honest (pref ++ [p₁]) (by simp; omega)
        (by simp [hp₁B]) (by simp [hp₁D]) p₂
      simpa [List.append_assoc] using h1
    have hs2 : σ (pref ++ [p₁, p₂, p]) = σ (pref ++ [p₁, p₂]) := by
      have h2 := hσ.correct_honest ((pref ++ [p₁]) ++ [p₂]) (by simp; omega)
        (by rw [lastProc_append_singleton]; exact hp₂.2.1)
        (by rw [lastProc_append_singleton]; exact hp₂.2.2) p
      simpa [List.append_assoc] using h2
    simp [hp₂.1, hs2.trans hs1]
  have hsd := PSet.card_sdiff_le_sub (PSet.erase PSet.univ p₁) (PSet.union B D)
  have hu := PSet.card_union_le B D
  have hB := hσ.card_B; have hD := hσ.card_D
  omega

private theorem lm3_inner_dfaulty [DecidableEq P] {p₀ : P} {m d b k : Nat} {B D : PSet P}
    {σ : Scenario P V} {pref : List P} (hσ : IsScenarioWith p₀ m d b k B D σ)
    (hn : resilienceBound m d b < FinEnum.card P) (hlen : pref.length + 3 ≤ k) (p : P)
    {p₁ : P} (hp₁D : D p₁ = true) {w : V}
    (hw : uniqueAtLeastOn (PSet.erase PSet.univ p₁) (fun p₂ => σ (pref ++ [p₁, p₂, p]))
      (FinEnum.card P - m - b - 1) = some w) :
    w = σ (pref ++ [p₁]) := by
  have ⟨h2md, _, _⟩ := resilienceBound_lt_iff.mp hn
  have hcardw := le_card_of_uniqueAtLeastOn_eq_some hw
  obtain ⟨T, hT, hrel⟩ := hσ.partial_honest p₁ hp₁D (pref.length + 1) (by omega)
  by_cases hEq : w = σ (pref ++ [p₁])
  · exact hEq
  · exfalso
    have hsub : PSet.card (fun p₂ => PSet.erase PSet.univ p₁ p₂ &&
        decide (σ (pref ++ [p₁, p₂, p]) = w)) ≤
        PSet.card (PSet.union (PSet.union B (PSet.erase D p₁)) T) := by
      refine PSet.card_mono fun p₂ hp₂ => ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp₂
      have hp₂ne : p₂ ≠ p₁ := by
        unfold PSet.erase PSet.univ at hp₂; simpa using hp₂.1
      unfold PSet.union PSet.erase
      cases hB : B p₂
      · cases hD : D p₂
        · cases hT2 : T p₂
          · exfalso
            have hs1 : σ (pref ++ [p₁, p₂]) = σ (pref ++ [p₁]) := by
              have h1 := hrel (pref ++ [p₁]) (by simp) (by simp) p₂ hT2
              simpa [List.append_assoc] using h1
            have hs2 : σ (pref ++ [p₁, p₂, p]) = σ (pref ++ [p₁, p₂]) := by
              have h2 := hσ.correct_honest ((pref ++ [p₁]) ++ [p₂]) (by simp; omega)
                (by rw [lastProc_append_singleton]; exact hB)
                (by rw [lastProc_append_singleton]; exact hD) p
              simpa [List.append_assoc] using h2
            exact hEq (hp₂.2.symm.trans (hs2.trans hs1))
          · simp
        · simp [hp₂ne]
      · simp
    have hu1 := PSet.card_union_le (PSet.union B (PSet.erase D p₁)) T
    have hu2 := PSet.card_union_le B (PSet.erase D p₁)
    have hDer := PSet.card_erase hp₁D
    have hB := hσ.card_B; have hD := hσ.card_D
    omega

theorem lemma_lm3_step_valid [DecidableEq P] {bot : V} {p₀ : P} {m d b k : Nat} {B D : PSet P}
    {σ : Scenario P V} {pref : List P} (hσ : IsScenarioWith p₀ m d b k B D σ)
    (hn : resilienceBound m d b < FinEnum.card P) (hdpos : 1 ≤ d)
    (hlen : pref.length + 3 ≤ k) (hpB : B (lastProc p₀ pref) = false) (p : P) :
    lm3Step bot m b (lastProc p₀ pref) (fun p₁ p₂ => σ (pref ++ [p₁, p₂, p])) = σ pref := by
  have ⟨h2md, h2dm, h3b⟩ := resilienceBound_lt_iff.mp hn
  let x := lastProc p₀ pref
  let g : P → Option V := fun p₁ =>
    uniqueAtLeastOn (PSet.erase PSet.univ p₁) (fun p₂ => σ (pref ++ [p₁, p₂, p]))
      (FinEnum.card P - m - b - 1)
  change (optVote (PSet.erase PSet.univ x) g 0).getD bot = σ pref
  suffices hopt : optVote (PSet.erase PSet.univ x) g 0 = some (σ pref) by rw [hopt]; rfl
  refine optVote_eq_some_of_good_gt_bad ?_ (Nat.zero_le _)
  cases hxD : D x
  · -- x ∉ B ∪ D
    have hgood : PSet.card (PSet.sdiff (PSet.erase PSet.univ x) (PSet.union B D)) ≤
        PSet.card (fun p₁ => PSet.erase PSet.univ x p₁ && decide (g p₁ = some (σ pref))) := by
      refine PSet.card_mono fun p₁ hp₁ => ?_
      unfold PSet.sdiff PSet.union at hp₁
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hp₁
      have hg : g p₁ = some (σ (pref ++ [p₁])) :=
        lm3_inner_correct hσ hn hdpos hlen p hp₁.2.1 hp₁.2.2
      have hr : σ (pref ++ [p₁]) = σ pref := hσ.correct_honest pref (by omega) hpB hxD p₁
      simp [hp₁.1, hg, hr]
    have hbad : PSet.card (fun p₁ => PSet.erase PSet.univ x p₁ && (g p₁).isSome &&
        decide (g p₁ ≠ some (σ pref))) ≤ PSet.card B := by
      refine PSet.card_mono fun p₁ hp₁ => ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp₁
      cases hB : B p₁
      · exfalso
        have hr : σ (pref ++ [p₁]) = σ pref := hσ.correct_honest pref (by omega) hpB hxD p₁
        cases hg : g p₁ with
        | none => simp [hg] at hp₁
        | some w =>
          cases hD : D p₁
          · have heq := lm3_inner_correct hσ hn hdpos hlen p hB hD
            rw [hr] at heq; exact hp₁.2 heq
          · have heq := (lm3_inner_dfaulty hσ hn hlen p hD hg).trans hr
            exact hp₁.2 (by rw [hg, heq])
      · rfl
    have her : PSet.card (PSet.erase PSet.univ x) + 1 = FinEnum.card P := by
      have h := PSet.card_erase (A := PSet.univ (P := P)) (y := x) rfl
      rwa [PSet.card_univ] at h
    have hsd := PSet.card_sdiff_le_sub (PSet.erase PSet.univ x) (PSet.union B D)
    have hu := PSet.card_union_le B D
    have hB := hσ.card_B; have hD := hσ.card_D
    omega
  · -- x ∈ D
    obtain ⟨T₀, hT₀, hrel₀⟩ := hσ.partial_honest x hxD pref.length (by omega)
    have hgood : PSet.card (PSet.sdiff PSet.univ (PSet.union (PSet.union B D) T₀)) ≤
        PSet.card (fun p₁ => PSet.erase PSet.univ x p₁ && decide (g p₁ = some (σ pref))) := by
      refine PSet.card_mono fun p₁ hp₁ => ?_
      unfold PSet.sdiff PSet.union at hp₁
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hp₁
      have hne : p₁ ≠ x := fun heq => by rw [heq, hxD] at hp₁; cases hp₁.2.1.2
      have hg : g p₁ = some (σ (pref ++ [p₁])) :=
        lm3_inner_correct hσ hn hdpos hlen p hp₁.2.1.1 hp₁.2.1.2
      have hr : σ (pref ++ [p₁]) = σ pref := hrel₀ pref rfl rfl p₁ hp₁.2.2
      simp [PSet.erase, PSet.univ, hne, hg, hr]
    have hbad : PSet.card (fun p₁ => PSet.erase PSet.univ x p₁ && (g p₁).isSome &&
        decide (g p₁ ≠ some (σ pref))) ≤ PSet.card (PSet.union B T₀) := by
      refine PSet.card_mono fun p₁ hp₁ => ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp₁
      unfold PSet.union
      cases hB : B p₁
      · cases hT : T₀ p₁
        · exfalso
          have hr : σ (pref ++ [p₁]) = σ pref := hrel₀ pref rfl rfl p₁ hT
          cases hg : g p₁ with
          | none => simp [hg] at hp₁
          | some w =>
            cases hD : D p₁
            · have heq := lm3_inner_correct hσ hn hdpos hlen p hB hD
              rw [hr] at heq; exact hp₁.2 heq
            · have heq := (lm3_inner_dfaulty hσ hn hlen p hD hg).trans hr
              exact hp₁.2 (by rw [hg, heq])
        · simp
      · simp
    have hsd := PSet.card_sdiff_le_sub (PSet.univ (P := P)) (PSet.union (PSet.union B D) T₀)
    rw [PSet.card_univ] at hsd
    have hu1 := PSet.card_union_le (PSet.union B D) T₀
    have hu2 := PSet.card_union_le B D
    have hu3 := PSet.card_union_le B T₀
    have hB := hσ.card_B; have hD := hσ.card_D
    omega

end ComputableVoting

/-! ### Degenerate Case `m = 0 ∨ d = 0`: Standard Lamport `OM(b)` in `k ≥ b + 1` rounds -/

section PureOM
variable {P : Type u} {V : Type v} [FinEnum P] [DecidableEq P] [DecidableEq V]

def omResolve (bot : V) (p₀ : P) {k : Nat} (v : View P V k) :
    (h : Nat) → (w : List P) → w.length + h < k → V
  | 0, w, hw => v w hw
  | h + 1, w, hw =>
    let S := PSet.sdiff PSet.univ (PSet.ofList (p₀ :: w))
    strictMajorityOn bot S fun l =>
      omResolve bot p₀ v h (w ++ [l]) (by simp; omega)

def omAlg (bot : V) (p₀ : P) (b k : Nat) (hk : b < k) : Algorithm P V k :=
  fun _ v => omResolve bot p₀ v b [] (by simp [hk])

omit [DecidableEq V] in
private theorem honest_all_of_m0_or_d0 {p₀ : P} {m d b k : Nat} {B D : PSet P}
    {σ : Scenario P V} (hσ : IsScenarioWith p₀ m d b k B D σ) (hmd : m = 0 ∨ d = 0)
    (u : List P) (hu : u.length < k) (hB : B (lastProc p₀ u) = false) (q : P) :
    σ (u ++ [q]) = σ u := by
  cases hD : D (lastProc p₀ u)
  · exact hσ.correct_honest u hu hB hD q
  · rcases hmd with rfl | rfl
    · exfalso
      have h1 : PSet.card (fun z => decide (z = lastProc p₀ u)) ≤ PSet.card D :=
        PSet.card_mono fun z hz => by rw [of_decide_eq_true hz]; exact hD
      rw [PSet.card_singleton] at h1; have := hσ.card_D; omega
    · obtain ⟨T, hT, hrel⟩ := hσ.partial_honest (lastProc p₀ u) hD u.length hu
      have hTq : T q = false := by
        cases hq : T q
        · rfl
        · exfalso
          have h1 : PSet.card (fun z => decide (z = q)) ≤ PSet.card T :=
            PSet.card_mono fun z hz => by rw [of_decide_eq_true hz]; exact hq
          rw [PSet.card_singleton] at h1; omega
      exact hrel u rfl rfl q hTq

private theorem omResolve_valid {bot : V} {p₀ : P} {m d b k : Nat} {B D : PSet P}
    {σ : Scenario P V} (hσ : IsScenarioWith p₀ m d b k B D σ) (hmd : m = 0 ∨ d = 0)
    (h3b : 3 * b < FinEnum.card P) (p : P) :
    ∀ (h : Nat) (w : List P) (hw : w.length + h < k),
      w.length + h ≤ b → (p₀ :: w).Nodup → B (lastProc p₀ w) = false →
      omResolve bot p₀ (viewOf σ k p) h w hw = σ w := by
  intro h
  induction h with
  | zero =>
    intro w hw _ _ hB
    exact honest_all_of_m0_or_d0 hσ hmd w hw hB p
  | succ h ih =>
    intro w hw hlen hnd hB
    unfold omResolve
    dsimp only
    let S := PSet.sdiff PSet.univ (PSet.ofList (p₀ :: w))
    refine strictMajorityOn_eq_of_bad (bad := B) (fun l hlS hlB => ?_) ?_
    · have hlnot : l ∉ p₀ :: w := by
        unfold S PSet.sdiff PSet.univ PSet.ofList at hlS
        simpa using hlS
      have hnd' : (p₀ :: (w ++ [l])).Nodup := by
        have h1 : p₀ :: (w ++ [l]) = (p₀ :: w) ++ [l] := rfl
        rw [h1, List.nodup_append]
        refine ⟨hnd, by simp, fun a ha b' hb' => ?_⟩
        rw [List.mem_singleton.mp hb']
        exact fun heq => hlnot (heq ▸ ha)
      have hrec := ih (w ++ [l]) (by simp; omega) (by simp; omega) hnd' (by simp [hlB])
      rw [hrec]
      exact honest_all_of_m0_or_d0 hσ hmd w (by omega) hB l
    · change 2 * PSet.card (PSet.inter S B) < PSet.card S
      have hScard : PSet.card S + w.length + 1 = FinEnum.card P := by
        have h1 := PSet.card_sdiff_ofList_nodup (p₀ :: w) hnd
        simp only [List.length_cons] at h1; exact h1
      have hinter : PSet.card (PSet.inter S B) ≤ PSet.card B :=
        PSet.card_mono fun x hx => (Bool.and_eq_true .. |>.mp hx).2
      have hBcard := hσ.card_B
      omega

private theorem omResolve_agree {bot : V} {p₀ : P} {m d b k : Nat} {B D : PSet P}
    {σ : Scenario P V} (hσ : IsScenarioWith p₀ m d b k B D σ) (hmd : m = 0 ∨ d = 0)
    (h3b : 3 * b < FinEnum.card P) (p q : P) :
    ∀ (h : Nat) (w : List P) (hw : w.length + h < k),
      w.length + h = b → (p₀ :: w).Nodup → (∀ a ∈ strictAnc p₀ w, B a = true) →
      omResolve bot p₀ (viewOf σ k p) h w hw = omResolve bot p₀ (viewOf σ k q) h w hw := by
  intro h
  induction h with
  | zero =>
    intro w hw hlen hnd hanc
    have hB : B (lastProc p₀ w) = false := by
      cases hx : B (lastProc p₀ w)
      · rfl
      · exfalso
        have hsub : PSet.card (PSet.ofList (p₀ :: w)) ≤ PSet.card B :=
          PSet.card_mono fun z hz => by
            have hzm : z ∈ p₀ :: w := of_decide_eq_true hz
            rcases (mem_cons_iff_mem_strictAnc_or_eq_lastProc p₀ w z).mp hzm with ha | rfl
            · exact hanc z ha
            · exact hx
        rw [PSet.card_ofList_nodup (p₀ :: w) hnd] at hsub
        simp only [List.length_cons] at hsub
        have := hσ.card_B; omega
    rw [omResolve_valid hσ hmd h3b p 0 w hw (by omega) hnd hB,
        omResolve_valid hσ hmd h3b q 0 w hw (by omega) hnd hB]
  | succ h ih =>
    intro w hw hlen hnd hanc
    cases hx : B (lastProc p₀ w)
    · rw [omResolve_valid hσ hmd h3b p (h + 1) w hw (by omega) hnd hx,
          omResolve_valid hσ hmd h3b q (h + 1) w hw (by omega) hnd hx]
    · unfold omResolve; dsimp only
      refine strictMajorityOn_congr fun l hlS => ?_
      have hlnot : l ∉ p₀ :: w := by
        unfold PSet.sdiff PSet.univ PSet.ofList at hlS; simpa using hlS
      have hnd' : (p₀ :: (w ++ [l])).Nodup := by
        have h1 : p₀ :: (w ++ [l]) = (p₀ :: w) ++ [l] := rfl
        rw [h1, List.nodup_append]
        refine ⟨hnd, by simp, fun a ha b' hb' => ?_⟩
        rw [List.mem_singleton.mp hb']; exact fun heq => hlnot (heq ▸ ha)
      have hanc' : ∀ a ∈ strictAnc p₀ (w ++ [l]), B a = true := fun a ha => by
        rw [strictAnc_append_singleton] at ha
        rcases (mem_cons_iff_mem_strictAnc_or_eq_lastProc p₀ w a).mp ha with h1 | rfl
        · exact hanc a h1
        · exact hx
      exact ih (w ++ [l]) (by simp; omega) (by simp; omega) hnd' hanc'

theorem solvesBA_om_of_m0_or_d0 {bot : V} {p₀ : P} {m d b k : Nat} (hk : b < k)
    (hmd : m = 0 ∨ d = 0) (h3b : 3 * b < FinEnum.card P) :
    SolvesBA p₀ m d b k (omAlg bot p₀ b k hk) where
  validity σ B D hσ hp₀ p _ :=
    omResolve_valid hσ hmd h3b p b [] (by simp [hk]) (by simp) (by simp) hp₀
  agreement σ B D hσ p _ q _ :=
    omResolve_agree hσ hmd h3b p q b [] (by simp [hk]) (by simp) (by simp)
      (fun _ ha => by simp [strictAnc] at ha)

end PureOM

/-! ### Unified Alternating Abstention-and-Fallback EIG (`altResolve`) -/

section AltResolve
variable {P : Type u} {V : Type v} [FinEnum P] [DecidableEq P] [DecidableEq V]

/-- Core alternating EIG resolver parameterized by:
- `leaf w hw`: depth-`b` (`h = 0`) leaf oracle returning `V`
- `fb w hw`: internal (`1 ≤ h ≤ b`, `|w| < b`) fallback oracle returning `V` (`LM₃`)

At height `h ≥ 1`:
- If `Z ≥ h` children abstain (`none`), return `some (fb w)`.
- Else if `h < b` and `h` is ODD, run `optVote` with threshold `b + m + d`.
- Else (`h < b` EVEN, or root `h = b`), run `optVote` with threshold `0` (strict option-majority). -/
def altResolve (p₀ : P) (m d b : Nat)
    (leaf : (w : List P) → w.length = b → V)
    (fb : (w : List P) → w.length < b → V) :
    (h : Nat) → (w : List P) → w.length + h = b → Option V
  | 0, w, hw => some (leaf w (by omega))
  | h + 1, w, hw =>
    let S := PSet.sdiff PSet.univ (PSet.ofList (p₀ :: w))
    let g : P → Option V := fun l => altResolve p₀ m d b leaf fb h (w ++ [l]) (by simp; omega)
    let Z := PSet.card (fun l => S l && (g l).isNone)
    if h + 1 ≤ Z then
      some (fb w (by omega))
    else if h + 1 < b ∧ (h + 1) % 2 = 1 then
      optVote S g (b + m + d)
    else
      optVote S g 0

/-- The 4-line parity invariant `AltInv` on `altResolve` for heights `0 ≤ h ≤ b`:
- Even `h` (`h % 2 = 0`):
  - `(E1)` `x ∉ B ∪ D → res = some (σ w)`
  - `(E2)` `x ∈ D ∧ strictAnc p₀ w ⊆ B ∪ D → res = some (σ w)`
- Odd `h < b` (`h % 2 = 1 ∧ h < b`):
  - `(O1)` `x ∉ B → res = some (σ w) ∨ res = none`
  - `(O2)` `x ∉ B ∪ D ∧ strictAnc p₀ w ⊆ B ∪ D → res = some (σ w)`
  - `(O3)` `x ∈ D ∧ strictAnc p₀ w ⊆ B → res = some (σ w)`
- Odd root `h = b`:
  - `(R)` `x ∉ B → res = some (σ w)`. -/
private def AltInv (p₀ : P) (m d b : Nat) (B D : PSet P) (σ : Scenario P V)
    (leaf : (w : List P) → w.length = b → V) (fb : (w : List P) → w.length < b → V)
    (h : Nat) : Prop :=
  ∀ (w : List P) (hw : w.length + h = b), (p₀ :: w).Nodup →
    let x := lastProc p₀ w
    let res := altResolve p₀ m d b leaf fb h w hw
    if h % 2 = 0 then
      (B x = false → D x = false → res = some (σ w)) ∧
      (D x = true → (∀ a ∈ strictAnc p₀ w, B a = true ∨ D a = true) → res = some (σ w))
    else if h < b then
      (B x = false → res = some (σ w) ∨ res = none) ∧
      (B x = false → D x = false →
        (∀ a ∈ strictAnc p₀ w, B a = true ∨ D a = true) → res = some (σ w)) ∧
      (D x = true → (∀ a ∈ strictAnc p₀ w, B a = true) → res = some (σ w))
    else
      (B x = false → res = some (σ w))

omit [FinEnum P] in
private theorem nodup_cons_append {p₀ : P} {w : List P} {l : P}
    (hnd : (p₀ :: w).Nodup) (hl : PSet.sdiff PSet.univ (PSet.ofList (p₀ :: w)) l = true) :
    (p₀ :: (w ++ [l])).Nodup := by
  have hlnot : l ∉ p₀ :: w := by unfold PSet.sdiff PSet.univ PSet.ofList at hl; simpa using hl
  have h1 : p₀ :: (w ++ [l]) = (p₀ :: w) ++ [l] := rfl
  rw [h1, List.nodup_append]
  refine ⟨hnd, by simp, fun a ha b' hb' => ?_⟩
  rw [List.mem_singleton.mp hb']
  exact fun heq => hlnot (heq ▸ ha)

private theorem altResolve_inv {p₀ : P} {m d b k : Nat} {B D : PSet P} {σ : Scenario P V}
    (hσ : IsScenarioWith p₀ m d b k B D σ)
    (hk : b ≤ k) (hn : resilienceBound m d b < FinEnum.card P)
    (hmpos : 1 ≤ m) (hdpos : 1 ≤ d)
    (leaf : (w : List P) → w.length = b → V)
    (fb : (w : List P) → w.length < b → V)
    (hleafC : ∀ (w : List P) (hw : w.length = b), (p₀ :: w).Nodup →
      B (lastProc p₀ w) = false → D (lastProc p₀ w) = false → leaf w hw = σ w)
    (hleafD : ∀ (w : List P) (hw : w.length = b), (p₀ :: w).Nodup →
      D (lastProc p₀ w) = true → (∀ a ∈ strictAnc p₀ w, B a = true ∨ D a = true) →
      leaf w hw = σ w)
    (hfb : ∀ (w : List P) (hw : w.length < b), (p₀ :: w).Nodup →
      B (lastProc p₀ w) = false → fb w hw = σ w) :
    ∀ h : Nat, h ≤ b → AltInv p₀ m d b B D σ leaf fb h := by
  have ⟨h2md, h2dm, h3b⟩ := resilienceBound_lt_iff.mp hn
  intro h
  induction h with
  | zero =>
    intro _ w hw hnd
    simp only [Nat.zero_mod, ↓reduceIte, altResolve]
    exact ⟨fun hB hD => congrArg some (hleafC w (by omega) hnd hB hD),
           fun hD hanc => congrArg some (hleafD w (by omega) hnd hD hanc)⟩
  | succ h ih =>
    intro hle w hw hnd
    have ih' := ih (by omega)
    let x := lastProc p₀ w
    let S := PSet.sdiff PSet.univ (PSet.ofList (p₀ :: w))
    let g : P → Option V := fun l => altResolve p₀ m d b leaf fb h (w ++ [l]) (by simp; omega)
    let Z := PSet.card (fun l => S l && (g l).isNone)
    have hres_def : altResolve p₀ m d b leaf fb (h + 1) w hw =
        if h + 1 ≤ Z then some (fb w (by omega))
        else if h + 1 < b ∧ (h + 1) % 2 = 1 then optVote S g (b + m + d)
        else optVote S g 0 := rfl
    have hScard : PSet.card S + w.length + 1 = FinEnum.card P := by
      have h1 := PSet.card_sdiff_ofList_nodup (p₀ :: w) hnd
      simp only [List.length_cons] at h1; exact h1
    have hBcard := hσ.card_B; have hDcard := hσ.card_D
    -- Helper: child relation for `l ∈ S`
    have hchild : ∀ l, S l = true →
        (p₀ :: (w ++ [l])).Nodup ∧ lastProc p₀ (w ++ [l]) = l ∧ strictAnc p₀ (w ++ [l]) = p₀ :: w :=
      fun l hlS => ⟨nodup_cons_append hnd hlS, by simp, strictAnc_append_singleton p₀ w l⟩
    -- Helper: fallback returns `some (σ w)` whenever `B x = false`
    have hfb_ok : B x = false → h + 1 ≤ Z → altResolve p₀ m d b leaf fb (h + 1) w hw = some (σ w) := by
      intro hxB hZ; rw [hres_def]; simp only [hZ, ↓reduceIte]; exact congrArg some (hfb w (by omega) hnd hxB)
    -- Split by parity of `h + 1`
    by_cases heven : (h + 1) % 2 = 0
    · -- EVEN `h + 1` (so `h < b` is ODD!)
      have hodd : h % 2 = 1 := by omega
      have hlt : h < b := by omega
      simp only [heven, ↓reduceIte]
      constructor
      · -- (E1): x ∉ B ∪ D
        intro hxB hxD
        by_cases hZ : h + 1 ≤ Z
        · exact hfb_ok hxB hZ
        · rw [hres_def]; simp only [hZ, show ¬(h + 1 < b ∧ (h + 1) % 2 = 1) by omega, ↓reduceIte]
          refine optVote_eq_some_of_good_gt_bad ?_ (Nat.zero_le _)
          -- Every l ∈ S \ B outputs either `some (σ w)` or `none` (by O1 at odd h)
          have hclean : ∀ l, S l = true → B l = false → g l = some (σ w) ∨ g l = none := by
            intro l hlS hlB
            obtain ⟨hnd', hlp, _⟩ := hchild l hlS
            have hih := ih' (w ++ [l]) (by simp; omega) hnd'
            simp only [show h % 2 ≠ 0 by omega, ↓reduceIte, hlt, hlp] at hih
            have hr : σ (w ++ [l]) = σ w := hσ.correct_honest w (by omega) hxB hxD l
            rw [hr] at hih; exact hih.1 hlB
          have hbad : PSet.card (fun l => S l && (g l).isSome && decide (g l ≠ some (σ w))) ≤
              PSet.card B :=
            PSet.card_mono fun l hl => by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
              cases hBl : B l
              · exfalso
                rcases hclean l hl.1.1 hBl with hg | hg
                · exact hl.2 hg
                · rw [hg] at hl; simp at hl
              · rfl
          have hcov : PSet.card (PSet.sdiff S B) ≤
              PSet.card (fun l => S l && decide (g l = some (σ w))) + Z := by
            have hsub : PSet.card (PSet.sdiff S B) ≤
                PSet.card (PSet.union (fun l => S l && decide (g l = some (σ w)))
                  (fun l => S l && (g l).isNone)) :=
              PSet.card_mono fun l hl => by
                unfold PSet.sdiff at hl
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hl
                unfold PSet.union
                rcases hclean l hl.1 hl.2 with hg | hg <;> simp [hl.1, hg]
            have hu := PSet.card_union_le (fun l => S l && decide (g l = some (σ w)))
              (fun l => S l && (g l).isNone)
            omega
          have hsd := PSet.card_sdiff_le_sub S B
          omega
      · -- (E2): x ∈ D ∧ strictAnc p₀ w ⊆ B ∪ D
        intro hxD hanc
        have hxB : B x = false := by
          cases hBx : B x
          · rfl
          · exfalso; have := hσ.disjoint x hBx; rw [hxD] at this; cases this
        by_cases hZ : h + 1 ≤ Z
        · exact hfb_ok hxB hZ
        · rw [hres_def]; simp only [hZ, show ¬(h + 1 < b ∧ (h + 1) % 2 = 1) by omega, ↓reduceIte]
          refine optVote_eq_some_of_good_gt_bad ?_ (Nat.zero_le _)
          obtain ⟨T, hT, hrel⟩ := hσ.partial_honest x hxD w.length (by omega)
          -- Every l ∈ S \ (B ∪ T) outputs `some (σ w)` or `none` (by O1)
          have hbad : PSet.card (fun l => S l && (g l).isSome && decide (g l ≠ some (σ w))) ≤
              PSet.card (PSet.union B T) :=
            PSet.card_mono fun l hl => by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
              unfold PSet.union
              cases hBl : B l
              · cases hTl : T l
                · exfalso
                  obtain ⟨hnd', hlp, _⟩ := hchild l hl.1.1
                  have hih := ih' (w ++ [l]) (by simp; omega) hnd'
                  simp only [show h % 2 ≠ 0 by omega, ↓reduceIte, hlt, hlp] at hih
                  have hr : σ (w ++ [l]) = σ w := hrel w rfl rfl l hTl
                  rw [hr] at hih
                  rcases hih.1 hBl with hg | hg
                  · exact hl.2 hg
                  · change g l = none at hg; rw [hg] at hl; simp at hl
                · simp
              · simp
          -- Every l ∈ univ \ (B ∪ D ∪ T) is in S (since p₀ :: w ⊆ B ∪ D!) and outputs `some (σ w)` (by O2!)
          have hgood : PSet.card (PSet.sdiff PSet.univ (PSet.union (PSet.union B D) T)) ≤
              PSet.card (fun l => S l && decide (g l = some (σ w))) :=
            PSet.card_mono fun l hl => by
              unfold PSet.sdiff PSet.union at hl
              simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hl
              have hlS : S l = true := by
                unfold S PSet.sdiff PSet.ofList PSet.univ
                simp only [Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not]
                intro hmem
                rcases (mem_cons_iff_mem_strictAnc_or_eq_lastProc p₀ w l).mp hmem with ha | rfl
                · rcases hanc l ha with h1 | h1
                  · rw [h1] at hl; cases hl.2.1.1
                  · rw [h1] at hl; cases hl.2.1.2
                · rw [hxD] at hl; cases hl.2.1.2
              obtain ⟨hnd', hlp, hanc_eq⟩ := hchild l hlS
              have hih := ih' (w ++ [l]) (by simp; omega) hnd'
              simp only [show h % 2 ≠ 0 by omega, ↓reduceIte, hlt, hlp] at hih
              have hanc' : ∀ a ∈ strictAnc p₀ (w ++ [l]), B a = true ∨ D a = true := fun a ha => by
                rw [hanc_eq] at ha
                rcases (mem_cons_iff_mem_strictAnc_or_eq_lastProc p₀ w a).mp ha with h1 | rfl
                · exact hanc a h1
                · exact Or.inr hxD
              have hr : σ (w ++ [l]) = σ w := hrel w rfl rfl l hl.2.2
              have hg : g l = some (σ w) := by rw [← hr]; exact hih.2.1 hl.2.1.1 hl.2.1.2 hanc'
              simp [hlS, hg]
          have hsd := PSet.card_sdiff_le_sub (PSet.univ (P := P)) (PSet.union (PSet.union B D) T)
          rw [PSet.card_univ] at hsd
          have hu1 := PSet.card_union_le (PSet.union B D) T
          have hu2 := PSet.card_union_le B D
          have hu3 := PSet.card_union_le B T
          omega
    · -- ODD `h + 1` (so `h` is EVEN!)
      have hev_prev : h % 2 = 0 := by omega
      have hodd_cur : (h + 1) % 2 = 1 := by omega
      simp only [heven, ↓reduceIte]
      by_cases hltb : h + 1 < b
      · -- ODD internal `h + 1 < b` (`tau = b + m + d`)
        simp only [hltb, ↓reduceIte]
        -- First establish the shared wrong-vote upper bound (< b + m + d) for all `B x = false`
        have hbad_lt : ∀ (hxB : B x = false) (v' : V), v' ≠ σ w →
            PSet.card (fun l => S l && decide (g l = some v')) < b + m + d := by
          intro hxB v' hv'
          cases hxD : D x
          · have hsub : PSet.card (fun l => S l && decide (g l = some v')) ≤
                PSet.card (PSet.union B D) :=
              PSet.card_mono fun l hl => by
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
                unfold PSet.union
                cases hBl : B l
                · cases hDl : D l
                  · exfalso
                    obtain ⟨hnd', hlp, _⟩ := hchild l hl.1
                    have hih := ih' (w ++ [l]) (by simp; omega) hnd'
                    simp only [hev_prev, ↓reduceIte, hlp] at hih
                    have hr : σ (w ++ [l]) = σ w := hσ.correct_honest w (by omega) hxB hxD l
                    have hg : g l = some (σ w) := hr ▸ hih.1 hBl hDl
                    exact hv' (Option.some.inj (hl.2.symm.trans hg))
                  · simp
                · simp
            have hu := PSet.card_union_le B D; omega
          · obtain ⟨T, hT, hrel⟩ := hσ.partial_honest x hxD w.length (by omega)
            have hsub : PSet.card (fun l => S l && decide (g l = some v')) ≤
                PSet.card (PSet.union (PSet.union B (PSet.erase D x)) T) :=
              PSet.card_mono fun l hl => by
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
                have hlx : l ≠ x := by
                  unfold S PSet.sdiff PSet.ofList at hl
                  simp only [PSet.univ, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not] at hl
                  intro heq; apply hl.1
                  rw [heq, mem_cons_iff_mem_strictAnc_or_eq_lastProc]; exact Or.inr rfl
                unfold PSet.union PSet.erase
                cases hBl : B l
                · cases hDl : D l
                  · cases hTl : T l
                    · exfalso
                      obtain ⟨hnd', hlp, _⟩ := hchild l hl.1
                      have hih := ih' (w ++ [l]) (by simp; omega) hnd'
                      simp only [hev_prev, ↓reduceIte, hlp] at hih
                      have hr : σ (w ++ [l]) = σ w := hrel w rfl rfl l hTl
                      have hg : g l = some (σ w) := hr ▸ hih.1 hBl hDl
                      exact hv' (Option.some.inj (hl.2.symm.trans hg))
                    · simp
                  · simp [hlx]
                · simp
            have hu1 := PSet.card_union_le (PSet.union B (PSet.erase D x)) T
            have hu2 := PSet.card_union_le B (PSet.erase D x)
            have hDer := PSet.card_erase hxD
            omega
        refine ⟨?_, ?_, ?_⟩
        · -- (O1): B x = false → res = some (σ w) ∨ res = none
          intro hxB
          by_cases hZ : h + 1 ≤ Z
          · exact Or.inl (hfb_ok hxB hZ)
          · rw [hres_def]; simp only [hZ, hltb, hodd_cur, and_self, ↓reduceIte]
            exact optVote_eq_some_or_none (hbad_lt hxB)
        · -- (O2): x ∉ B ∪ D ∧ strictAnc p₀ w ⊆ B ∪ D → res = some (σ w)
          intro hxB hxD hanc
          by_cases hZ : h + 1 ≤ Z
          · exact hfb_ok hxB hZ
          · rw [hres_def]; simp only [hZ, hltb, hodd_cur, and_self, ↓reduceIte]
            have hgood : PSet.card (PSet.erase (PSet.sdiff PSet.univ (PSet.union B D)) x) ≤
                PSet.card (fun l => S l && decide (g l = some (σ w))) :=
              PSet.card_mono fun l hl => by
                unfold PSet.erase PSet.sdiff PSet.union at hl
                simp only [PSet.univ, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
                  Bool.or_eq_false_iff, decide_eq_true_eq] at hl
                have hlS : S l = true := by
                  unfold S PSet.sdiff PSet.ofList PSet.univ
                  simp only [Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not]
                  intro hmem
                  rcases (mem_cons_iff_mem_strictAnc_or_eq_lastProc p₀ w l).mp hmem with ha | rfl
                  · rcases hanc l ha with h1 | h1
                    · rw [h1] at hl; cases hl.1.1
                    · rw [h1] at hl; cases hl.1.2
                  · exact hl.2 rfl
                obtain ⟨hnd', hlp, _⟩ := hchild l hlS
                have hih := ih' (w ++ [l]) (by simp; omega) hnd'
                simp only [hev_prev, ↓reduceIte, hlp] at hih
                have hr : σ (w ++ [l]) = σ w := hσ.correct_honest w (by omega) hxB hxD l
                have hg : g l = some (σ w) := hr ▸ hih.1 hl.1.1 hl.1.2
                simp [hlS, hg]
            have hbad_tot : PSet.card (fun l => S l && (g l).isSome && decide (g l ≠ some (σ w))) ≤
                PSet.card (PSet.union B D) :=
              PSet.card_mono fun l hl => by
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
                unfold PSet.union
                cases hBl : B l
                · cases hDl : D l
                  · exfalso
                    obtain ⟨hnd', hlp, _⟩ := hchild l hl.1.1
                    have hih := ih' (w ++ [l]) (by simp; omega) hnd'
                    simp only [hev_prev, ↓reduceIte, hlp] at hih
                    have hr : σ (w ++ [l]) = σ w := hσ.correct_honest w (by omega) hxB hxD l
                    have hg : g l = some (σ w) := hr ▸ hih.1 hBl hDl
                    exact hl.2 hg
                  · simp
                · simp
            have hx_in : PSet.sdiff PSet.univ (PSet.union B D) x = true := by
              unfold PSet.sdiff PSet.univ PSet.union
              change true && !(B x || D x) = true
              rw [hxB, hxD]; rfl
            have her := PSet.card_erase hx_in
            have hsd := PSet.card_sdiff_le_sub (PSet.univ (P := P)) (PSet.union B D)
            rw [PSet.card_univ] at hsd
            have hu := PSet.card_union_le B D
            exact optVote_eq_some_of_good_gt_bad (by omega) (by omega)
        · -- (O3): x ∈ D ∧ strictAnc p₀ w ⊆ B → res = some (σ w)
          intro hxD hancB
          have hxB : B x = false := by
            cases hBx : B x
            · rfl
            · exfalso; have := hσ.disjoint x hBx; rw [hxD] at this; cases this
          by_cases hZ : h + 1 ≤ Z
          · exact hfb_ok hxB hZ
          · rw [hres_def]; simp only [hZ, hltb, hodd_cur, and_self, ↓reduceIte]
            obtain ⟨T, hT, hrel⟩ := hσ.partial_honest x hxD w.length (by omega)
            have hgood : PSet.card (PSet.sdiff (PSet.erase PSet.univ x) (PSet.union B T)) ≤
                PSet.card (fun l => S l && decide (g l = some (σ w))) :=
              PSet.card_mono fun l hl => by
                unfold PSet.sdiff PSet.erase PSet.union at hl
                simp only [PSet.univ, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
                  Bool.or_eq_false_iff, decide_eq_true_eq] at hl
                have hlS : S l = true := by
                  unfold S PSet.sdiff PSet.ofList PSet.univ
                  simp only [Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not]
                  intro hmem
                  rcases (mem_cons_iff_mem_strictAnc_or_eq_lastProc p₀ w l).mp hmem with ha | rfl
                  · have := hancB l ha; rw [this] at hl; cases hl.2.1
                  · exact hl.1 rfl
                obtain ⟨hnd', hlp, hanc_eq⟩ := hchild l hlS
                have hih := ih' (w ++ [l]) (by simp; omega) hnd'
                simp only [hev_prev, ↓reduceIte, hlp] at hih
                have hr : σ (w ++ [l]) = σ w := hrel w rfl rfl l hl.2.2
                have hg : g l = some (σ w) := by
                  cases hDl : D l
                  · exact hr ▸ hih.1 hl.2.1 hDl
                  · have hanc' : ∀ a ∈ strictAnc p₀ (w ++ [l]), B a = true ∨ D a = true := fun a ha => by
                      rw [hanc_eq] at ha
                      rcases (mem_cons_iff_mem_strictAnc_or_eq_lastProc p₀ w a).mp ha with h1 | rfl
                      · exact Or.inl (hancB a h1)
                      · exact Or.inr hxD
                    exact hr ▸ hih.2 hDl hanc'
                simp [hlS, hg]
            have hbad_tot : PSet.card (fun l => S l && (g l).isSome && decide (g l ≠ some (σ w))) ≤
                PSet.card (PSet.union B T) :=
              PSet.card_mono fun l hl => by
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
                unfold PSet.union
                cases hBl : B l
                · cases hTl : T l
                  · exfalso
                    obtain ⟨hnd', hlp, hanc_eq⟩ := hchild l hl.1.1
                    have hih := ih' (w ++ [l]) (by simp; omega) hnd'
                    simp only [hev_prev, ↓reduceIte, hlp] at hih
                    have hr : σ (w ++ [l]) = σ w := hrel w rfl rfl l hTl
                    cases hDl : D l
                    · exact hl.2 (hr ▸ hih.1 hBl hDl)
                    · have hanc' : ∀ a ∈ strictAnc p₀ (w ++ [l]), B a = true ∨ D a = true := fun a ha => by
                        rw [hanc_eq] at ha
                        rcases (mem_cons_iff_mem_strictAnc_or_eq_lastProc p₀ w a).mp ha with h1 | rfl
                        · exact Or.inl (hancB a h1)
                        · exact Or.inr hxD
                      exact hl.2 (hr ▸ hih.2 hDl hanc')
                  · simp
                · simp
            have her : PSet.card (PSet.erase PSet.univ x) + 1 = FinEnum.card P := by
              have h := PSet.card_erase (A := PSet.univ (P := P)) (y := x) rfl
              rwa [PSet.card_univ] at h
            have hsd := PSet.card_sdiff_le_sub (PSet.erase PSet.univ x) (PSet.union B T)
            have hu := PSet.card_union_le B T
            exact optVote_eq_some_of_good_gt_bad (by omega) (by omega)
      · -- ODD root `h + 1 = b` (`w = []`, `tau = 0`)
        simp only [hltb, ↓reduceIte]
        intro hxB
        have hwnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hwnil
        have hx_eq : x = p₀ := rfl
        by_cases hZ : h + 1 ≤ Z
        · exact hfb_ok hxB hZ
        · rw [hres_def]; simp only [hZ, hltb, false_and, ↓reduceIte]
          refine optVote_eq_some_of_good_gt_bad ?_ (Nat.zero_le _)
          cases hxD : D p₀
          · -- p₀ ∉ B ∪ D
            have hgood : PSet.card (PSet.sdiff (PSet.erase PSet.univ p₀) (PSet.union B D)) ≤
                PSet.card (fun l => S l && decide (g l = some (σ []))) :=
              PSet.card_mono fun l hl => by
                unfold PSet.sdiff PSet.erase PSet.union at hl
                simp only [PSet.univ, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
                  Bool.or_eq_false_iff, decide_eq_true_eq] at hl
                have hlS : S l = true := by
                  simp [S, PSet.sdiff, PSet.ofList, PSet.univ, hl.1]
                obtain ⟨hnd', _, _⟩ := hchild l hlS
                have hih := ih' [l] (by simp; omega) hnd'
                simp only [hev_prev, ↓reduceIte] at hih
                have hr : σ [l] = σ [] := hσ.correct_honest [] (by omega) hxB hxD l
                have hg : g l = some (σ []) := hr ▸ hih.1 hl.2.1 hl.2.2
                simp [hlS, hg]
            have hbad : PSet.card (fun l => S l && (g l).isSome && decide (g l ≠ some (σ []))) ≤
                PSet.card (PSet.union B D) :=
              PSet.card_mono fun l hl => by
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
                unfold PSet.union
                cases hBl : B l
                · cases hDl : D l
                  · exfalso
                    obtain ⟨hnd', _, _⟩ := hchild l hl.1.1
                    have hih := ih' [l] (by simp; omega) hnd'
                    simp only [hev_prev, ↓reduceIte] at hih
                    have hr : σ [l] = σ [] := hσ.correct_honest [] (by omega) hxB hxD l
                    exact hl.2 (hr ▸ hih.1 hBl hDl)
                  · simp
                · simp
            have her : PSet.card (PSet.erase PSet.univ p₀) + 1 = FinEnum.card P := by
              have h := PSet.card_erase (A := PSet.univ (P := P)) (y := p₀) rfl
              rwa [PSet.card_univ] at h
            have hsd := PSet.card_sdiff_le_sub (PSet.erase PSet.univ p₀) (PSet.union B D)
            have hu := PSet.card_union_le B D
            omega
          · -- p₀ ∈ D
            obtain ⟨T, hT, hrel⟩ := hσ.partial_honest p₀ hxD 0 (by omega)
            have hgood : PSet.card (PSet.sdiff (PSet.erase PSet.univ p₀) (PSet.union B T)) ≤
                PSet.card (fun l => S l && decide (g l = some (σ []))) :=
              PSet.card_mono fun l hl => by
                unfold PSet.sdiff PSet.erase PSet.union at hl
                simp only [PSet.univ, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
                  Bool.or_eq_false_iff, decide_eq_true_eq] at hl
                have hlS : S l = true := by
                  simp [S, PSet.sdiff, PSet.ofList, PSet.univ, hl.1]
                obtain ⟨hnd', _, _⟩ := hchild l hlS
                have hih := ih' [l] (by simp; omega) hnd'
                simp only [hev_prev, ↓reduceIte] at hih
                have hr : σ [l] = σ [] := hrel [] rfl rfl l hl.2.2
                have hg : g l = some (σ []) := by
                  cases hDl : D l
                  · exact hr ▸ hih.1 hl.2.1 hDl
                  · have hanc' : ∀ a ∈ strictAnc p₀ [l], B a = true ∨ D a = true := fun a ha => by
                      have hap : a = p₀ := by simpa [strictAnc] using ha
                      rw [hap]; exact Or.inr hxD
                    exact hr ▸ hih.2 hDl hanc'
                simp [hlS, hg]
            have hbad : PSet.card (fun l => S l && (g l).isSome && decide (g l ≠ some (σ []))) ≤
                PSet.card (PSet.union B T) :=
              PSet.card_mono fun l hl => by
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
                unfold PSet.union
                cases hBl : B l
                · cases hTl : T l
                  · exfalso
                    obtain ⟨hnd', _, _⟩ := hchild l hl.1.1
                    have hih := ih' [l] (by simp; omega) hnd'
                    simp only [hev_prev, ↓reduceIte] at hih
                    have hr : σ [l] = σ [] := hrel [] rfl rfl l hTl
                    cases hDl : D l
                    · exact hl.2 (hr ▸ hih.1 hBl hDl)
                    · have hanc' : ∀ a ∈ strictAnc p₀ [l], B a = true ∨ D a = true := fun a ha => by
                        have hap : a = p₀ := by simpa [strictAnc] using ha
                        rw [hap]; exact Or.inr hxD
                      exact hl.2 (hr ▸ hih.2 hDl hanc')
                  · simp
                · simp
            have her : PSet.card (PSet.erase PSet.univ p₀) + 1 = FinEnum.card P := by
              have h := PSet.card_erase (A := PSet.univ (P := P)) (y := p₀) rfl
              rwa [PSet.card_univ] at h
            have hsd := PSet.card_sdiff_le_sub (PSet.erase PSet.univ p₀) (PSet.union B T)
            have hu := PSet.card_union_le B T
            omega

/-- From `AltInv`, any non-Byzantine node whose strict ancestors are all in `B` resolves to
`some (σ w)` (for ALL `0 ≤ h ≤ b`). -/
private theorem altResolve_nonByz_of_ancB {p₀ : P} {m d b : Nat} {B D : PSet P} {σ : Scenario P V}
    {leaf : (w : List P) → w.length = b → V} {fb : (w : List P) → w.length < b → V}
    (hinv : ∀ h ≤ b, AltInv p₀ m d b B D σ leaf fb h)
    {h : Nat} {w : List P} (hw : w.length + h = b) (hnd : (p₀ :: w).Nodup)
    (hancB : ∀ a ∈ strictAnc p₀ w, B a = true) (hxB : B (lastProc p₀ w) = false) :
    altResolve p₀ m d b leaf fb h w hw = some (σ w) := by
  have hi := hinv h (by omega) w hw hnd
  by_cases hev : h % 2 = 0
  · simp only [hev, ↓reduceIte] at hi
    cases hxD : D (lastProc p₀ w)
    · exact hi.1 hxB hxD
    · exact hi.2 hxD (fun a ha => Or.inl (hancB a ha))
  · simp only [hev, ↓reduceIte] at hi
    by_cases hlt : h < b
    · simp only [hlt, ↓reduceIte] at hi
      cases hxD : D (lastProc p₀ w)
      · exact hi.2.1 hxB hxD (fun a ha => Or.inl (hancB a ha))
      · exact hi.2.2 hxD hancB
    · simp only [hlt, ↓reduceIte] at hi
      exact hi hxB

/-- Agreement for `altResolve`: for any two oracle pairs `(leaf₁, fb₁)` and `(leaf₂, fb₂)` both
satisfying `AltInv`, every node with `strictAnc p₀ w ⊆ B` evaluates identically. -/
private theorem altResolve_agree {p₀ : P} {m d b : Nat} {B D : PSet P} {σ : Scenario P V}
    (hBcard : PSet.card B ≤ b)
    {leaf₁ leaf₂ : (w : List P) → w.length = b → V}
    {fb₁ fb₂ : (w : List P) → w.length < b → V}
    (hinv₁ : ∀ h ≤ b, AltInv p₀ m d b B D σ leaf₁ fb₁ h)
    (hinv₂ : ∀ h ≤ b, AltInv p₀ m d b B D σ leaf₂ fb₂ h) :
    ∀ (h : Nat) (w : List P) (hw : w.length + h = b),
      (p₀ :: w).Nodup → (∀ a ∈ strictAnc p₀ w, B a = true) →
      altResolve p₀ m d b leaf₁ fb₁ h w hw = altResolve p₀ m d b leaf₂ fb₂ h w hw := by
  intro h
  induction h with
  | zero =>
    intro w hw hnd hancB
    have hxB : B (lastProc p₀ w) = false := by
      cases hx : B (lastProc p₀ w)
      · rfl
      · exfalso
        have hsub : PSet.card (PSet.ofList (p₀ :: w)) ≤ PSet.card B :=
          PSet.card_mono fun z hz => by
            rcases (mem_cons_iff_mem_strictAnc_or_eq_lastProc p₀ w z).mp (of_decide_eq_true hz) with ha | rfl
            · exact hancB z ha
            · exact hx
        rw [PSet.card_ofList_nodup (p₀ :: w) hnd] at hsub
        simp only [List.length_cons] at hsub; omega
    rw [altResolve_nonByz_of_ancB hinv₁ hw hnd hancB hxB,
        altResolve_nonByz_of_ancB hinv₂ hw hnd hancB hxB]
  | succ h ih =>
    intro w hw hnd hancB
    cases hx : B (lastProc p₀ w)
    · rw [altResolve_nonByz_of_ancB hinv₁ hw hnd hancB hx,
          altResolve_nonByz_of_ancB hinv₂ hw hnd hancB hx]
    · let S := PSet.sdiff PSet.univ (PSet.ofList (p₀ :: w))
      let g₁ : P → Option V := fun l => altResolve p₀ m d b leaf₁ fb₁ h (w ++ [l]) (by simp; omega)
      let g₂ : P → Option V := fun l => altResolve p₀ m d b leaf₂ fb₂ h (w ++ [l]) (by simp; omega)
      have hanc' : ∀ l, ∀ a ∈ strictAnc p₀ (w ++ [l]), B a = true := fun l a ha => by
        rw [strictAnc_append_singleton] at ha
        rcases (mem_cons_iff_mem_strictAnc_or_eq_lastProc p₀ w a).mp ha with h1 | rfl
        · exact hancB a h1
        · exact hx
      have hg_eq : ∀ l, S l = true → g₁ l = g₂ l := fun l hlS =>
        ih (w ++ [l]) (by simp; omega) (nodup_cons_append hnd hlS) (hanc' l)
      have hZ_eq : PSet.card (fun l => S l && (g₁ l).isNone) =
          PSet.card (fun l => S l && (g₂ l).isNone) :=
        PSet.card_congr fun l => by cases hSl : S l <;> simp [hSl, hg_eq]
      -- Bound Z₁ ≤ |B \ (p₀ :: w)| ≤ b - (w.length + 1) = h < h + 1!
      have hZ_lt : PSet.card (fun l => S l && (g₁ l).isNone) < h + 1 := by
        have hsub : PSet.card (fun l => S l && (g₁ l).isNone) ≤
            PSet.card (PSet.sdiff B (PSet.ofList (p₀ :: w))) :=
          PSet.card_mono fun l hl => by
            simp only [Bool.and_eq_true] at hl
            have hlnot : PSet.ofList (p₀ :: w) l = false := by
              unfold S PSet.sdiff PSet.univ at hl; simpa using hl.1
            unfold PSet.sdiff
            cases hBl : B l
            · exfalso
              have hval := altResolve_nonByz_of_ancB hinv₁ (w := w ++ [l]) (h := h) (by simp; omega)
                (nodup_cons_append hnd hl.1) (hanc' l) (by simp [hBl])
              change g₁ l = some (σ (w ++ [l])) at hval
              rw [hval] at hl; simp at hl
            · simp [hlnot]
        have hpw_sub : ∀ z, PSet.ofList (p₀ :: w) z = true → B z = true := fun z hz => by
          rcases (mem_cons_iff_mem_strictAnc_or_eq_lastProc p₀ w z).mp (of_decide_eq_true hz) with ha | rfl
          · exact hancB z ha
          · exact hx
        have hsd := PSet.card_sdiff_sub hpw_sub
        rw [PSet.card_ofList_nodup (p₀ :: w) hnd] at hsd
        simp only [List.length_cons] at hsd
        omega
      have hZ2_lt : PSet.card (fun l => S l && (g₂ l).isNone) < h + 1 := by omega
      unfold altResolve; dsimp only
      change (if h + 1 ≤ PSet.card (fun l => S l && (g₁ l).isNone) then some (fb₁ w (by omega))
        else if h + 1 < b ∧ (h + 1) % 2 = 1 then optVote S g₁ (b + m + d) else optVote S g₁ 0) =
        (if h + 1 ≤ PSet.card (fun l => S l && (g₂ l).isNone) then some (fb₂ w (by omega))
        else if h + 1 < b ∧ (h + 1) % 2 = 1 then optVote S g₂ (b + m + d) else optVote S g₂ 0)
      simp only [Nat.not_le_of_lt hZ_lt, Nat.not_le_of_lt hZ2_lt, ↓reduceIte]
      split
      · exact optVote_congr hg_eq
      · exact optVote_congr hg_eq

end AltResolve

/-! ### Main Theorem 1: Exact Tight `(b + 2)`-Round Protocol (`exactFastBAAlg`) -/

section ExactFastBA
variable {P : Type u} {V : Type v} [FinEnum P] [DecidableEq P] [DecidableEq V]

/-- `k`-prefix-excluding `LM₂` leaf oracle (`Q_k(w)`): excludes `(p₀ :: w).take k` and
`lastProc p₀ w` from the round-`(b + 2)` strict-majority vote, where `k = (2m + 2d + 2b) - n`. -/
def qkLeaf (bot : V) (p₀ : P) (m d b : Nat) (v : View P V (b + 2))
    (w : List P) (hw : w.length = b) : V :=
  let k := (2 * m + 2 * d + 2 * b) - FinEnum.card P
  let Q := PSet.erase (PSet.sdiff PSet.univ (PSet.ofList ((strictAnc p₀ w).take k))) (lastProc p₀ w)
  strictMajorityOn bot Q fun q => v (w ++ [q]) (by simp [hw])

private theorem qkLeaf_valid_C {bot : V} {p₀ : P} {m d b : Nat} {B D : PSet P}
    {σ : Scenario P V} (hσ : IsScenarioWith p₀ m d b (b + 2) B D σ)
    (hn : resilienceBound m d b < FinEnum.card P) (h2 : 2 * m + 2 * d + b ≤ FinEnum.card P)
    (hdpos : 1 ≤ d) (p : P) (w : List P) (hw : w.length = b) (hnd : (p₀ :: w).Nodup)
    (hxB : B (lastProc p₀ w) = false) (hxD : D (lastProc p₀ w) = false) :
    qkLeaf bot p₀ m d b (viewOf σ (b + 2) p) w hw = σ w := by
  have ⟨h2md, _, _⟩ := resilienceBound_lt_iff.mp hn
  let k := (2 * m + 2 * d + 2 * b) - FinEnum.card P
  let pref := (strictAnc p₀ w).take k
  let Q := PSet.erase (PSet.sdiff PSet.univ (PSet.ofList pref)) (lastProc p₀ w)
  change strictMajorityOn bot Q (fun q => σ ((w ++ [q]) ++ [p])) = σ w
  have hk_le : k ≤ b := by omega
  have hpref_len : pref.length = k := by
    simp [pref, List.length_take, strictAnc_length, hw]; omega
  have hpref_nd : pref.Nodup := (strictAnc_nodup hnd).take
  have hx_not_pref : lastProc p₀ w ∉ pref := fun hm =>
    lastProc_not_mem_strictAnc hnd (List.mem_of_mem_take hm)
  have hQcard : PSet.card Q + k + 1 = FinEnum.card P := by
    have h1 := PSet.card_sdiff_ofList_nodup pref hpref_nd
    have hx_in : PSet.sdiff PSet.univ (PSet.ofList pref) (lastProc p₀ w) = true := by
      simp [PSet.sdiff, PSet.univ, PSet.ofList, hx_not_pref]
    have h2' : PSet.card Q + 1 = PSet.card (PSet.sdiff PSet.univ (PSet.ofList pref)) :=
      PSet.card_erase hx_in
    omega
  refine strictMajorityOn_eq_of_bad (bad := PSet.union B D) (fun q _ hq => ?_) ?_
  · unfold PSet.union at hq
    simp only [Bool.or_eq_false_iff] at hq
    have hs1 : σ (w ++ [q]) = σ w := hσ.correct_honest w (by omega) hxB hxD q
    have hs2 : σ ((w ++ [q]) ++ [p]) = σ (w ++ [q]) :=
      hσ.correct_honest (w ++ [q]) (by simp [hw]) (by simp [hq.1]) (by simp [hq.2]) p
    exact hs2.trans hs1
  · have hinter : PSet.card (PSet.inter Q (PSet.union B D)) ≤ PSet.card (PSet.union B D) :=
      PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
    have hu := PSet.card_union_le B D
    have hB := hσ.card_B; have hD := hσ.card_D
    omega

private theorem qkLeaf_valid_D {bot : V} {p₀ : P} {m d b : Nat} {B D : PSet P}
    {σ : Scenario P V} (hσ : IsScenarioWith p₀ m d b (b + 2) B D σ)
    (h2 : 2 * m + 2 * d + b ≤ FinEnum.card P)
    (p : P) (w : List P) (hw : w.length = b) (hnd : (p₀ :: w).Nodup)
    (hxD : D (lastProc p₀ w) = true)
    (hanc : ∀ a ∈ strictAnc p₀ w, B a = true ∨ D a = true) :
    qkLeaf bot p₀ m d b (viewOf σ (b + 2) p) w hw = σ w := by
  let k := (2 * m + 2 * d + 2 * b) - FinEnum.card P
  let pref := (strictAnc p₀ w).take k
  let x := lastProc p₀ w
  let Q := PSet.erase (PSet.sdiff PSet.univ (PSet.ofList pref)) x
  change strictMajorityOn bot Q (fun q => σ ((w ++ [q]) ++ [p])) = σ w
  have hk_le : k ≤ b := by omega
  have hpref_len : pref.length = k := by
    simp [pref, List.length_take, strictAnc_length, hw]; omega
  have hpref_nd : pref.Nodup := (strictAnc_nodup hnd).take
  have hx_not_pref : x ∉ pref := fun hm =>
    lastProc_not_mem_strictAnc hnd (List.mem_of_mem_take hm)
  have hQcard : PSet.card Q + k + 1 = FinEnum.card P := by
    have h1 := PSet.card_sdiff_ofList_nodup pref hpref_nd
    have hx_in : PSet.sdiff PSet.univ (PSet.ofList pref) x = true := by
      simp [PSet.sdiff, PSet.univ, PSet.ofList, hx_not_pref]
    have h2' : PSet.card Q + 1 = PSet.card (PSet.sdiff PSet.univ (PSet.ofList pref)) :=
      PSet.card_erase hx_in
    omega
  obtain ⟨T, hT, hrel⟩ := hσ.partial_honest x hxD b (by omega)
  refine strictMajorityOn_eq_of_bad (bad := PSet.union (PSet.union B D) T) (fun q _ hq => ?_) ?_
  · unfold PSet.union at hq
    simp only [Bool.or_eq_false_iff] at hq
    have hs1 : σ (w ++ [q]) = σ w := hrel w hw rfl q hq.2
    have hs2 : σ ((w ++ [q]) ++ [p]) = σ (w ++ [q]) :=
      hσ.correct_honest (w ++ [q]) (by simp [hw]) (by simp [hq.1.1]) (by simp [hq.1.2]) p
    exact hs2.trans hs1
  · -- Key bound: Q excludes `x :: pref ⊆ B ∪ D` (size k + 1), so |Q ∩ (B ∪ D)| ≤ |B ∪ D| - (k + 1)!
    have hsub_excl : ∀ z, PSet.ofList (x :: pref) z = true → PSet.union B D z = true := fun z hz => by
      have hzm : z ∈ x :: pref := of_decide_eq_true hz
      unfold PSet.union
      simp only [Bool.or_eq_true]
      rcases List.mem_cons.mp hzm with rfl | hp
      · exact Or.inr hxD
      · exact hanc z (List.mem_of_mem_take hp)
    have hnd_xp : (x :: pref).Nodup := List.nodup_cons.mpr ⟨hx_not_pref, hpref_nd⟩
    have hsd_BD := PSet.card_sdiff_sub hsub_excl
    rw [PSet.card_ofList_nodup (x :: pref) hnd_xp] at hsd_BD
    simp only [List.length_cons] at hsd_BD
    have hinter : PSet.card (PSet.inter Q (PSet.union (PSet.union B D) T)) ≤
        PSet.card (PSet.union (PSet.sdiff (PSet.union B D) (PSet.ofList (x :: pref))) T) :=
      PSet.card_mono fun z hz => by
        unfold PSet.inter Q PSet.erase PSet.sdiff PSet.union at hz
        unfold PSet.union PSet.sdiff
        simp only [PSet.univ, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
          Bool.or_eq_true, decide_eq_true_eq] at hz ⊢
        rcases hz.2 with hBD | hTz
        · left
          refine ⟨hBD, ?_⟩
          simp only [PSet.ofList, decide_eq_false_iff_not, List.mem_cons, not_or]
          refine ⟨hz.1.2, ?_⟩
          intro hm; rw [show PSet.ofList pref z = true by simp [PSet.ofList, hm]] at hz
          cases hz.1.1
        · exact Or.inr hTz
    have hu1 := PSet.card_union_le (PSet.sdiff (PSet.union B D) (PSet.ofList (x :: pref))) T
    have hu2 := PSet.card_union_le B D
    have hB := hσ.card_B; have hD := hσ.card_D
    omega

/-- The exact `(b + 2)`-round algorithm `exactFastBAAlg`:
- If `m = 0 ∨ d = 0`: standard `OM(b)` on the first `b + 1` rounds.
- Otherwise (`m ≥ 1 ∧ d ≥ 1`): `altResolve` with `Q_k`-`LM₂` leaves and `LM₃` internal fallback. -/
def exactFastBAAlg (bot : V) (p₀ : P) (m d b : Nat) : Algorithm P V (b + 2) :=
  if m = 0 ∨ d = 0 then
    omAlg bot p₀ b (b + 2) (by omega)
  else
    fun _ v =>
      (altResolve p₀ m d b
        (qkLeaf bot p₀ m d b v)
        (fun w hw => lm3Step bot m b (lastProc p₀ w) (fun p₁ p₂ => v (w ++ [p₁, p₂]) (by simp; omega)))
        b [] (by simp)).getD bot

/-- **Main Theorem (Exact Tight `(b + 2)`-Round Upper Bound)**:
For ALL `m, d, b : Nat`, whenever `resilienceBound m d b < n` and
`(m = 0 ∨ d = 0 ∨ 2 * m + 2 * d + b ≤ n)`, `exactFastBAAlg` solves `(n, m, d, b)`-BA in
`b + 2` rounds! -/
theorem solvesBA_exactFastBA (bot : V) (p₀ : P) (m d b : Nat)
    (hn : resilienceBound m d b < FinEnum.card P)
    (h2 : m = 0 ∨ d = 0 ∨ 2 * m + 2 * d + b ≤ FinEnum.card P) :
    SolvesBA p₀ m d b (b + 2) (exactFastBAAlg bot p₀ m d b) := by
  have ⟨_, _, h3b⟩ := resilienceBound_lt_iff.mp hn
  unfold exactFastBAAlg
  by_cases hmd : m = 0 ∨ d = 0
  · simp only [hmd, ↓reduceIte]
    exact solvesBA_om_of_m0_or_d0 (by omega) hmd h3b
  · simp only [hmd, ↓reduceIte]
    have hmpos : 1 ≤ m := by omega
    have hdpos : 1 ≤ d := by omega
    have h2' : 2 * m + 2 * d + b ≤ FinEnum.card P := by
      rcases h2 with rfl | rfl | h <;> first | omega | exact h
    have hinv : ∀ (σ : Scenario P V) (B D : PSet P),
        IsScenarioWith p₀ m d b (b + 2) B D σ → ∀ (p : P) (h : Nat), h ≤ b →
        AltInv p₀ m d b B D σ
          (qkLeaf bot p₀ m d b (viewOf σ (b + 2) p))
          (fun w hw => lm3Step bot m b (lastProc p₀ w)
            (fun p₁ p₂ => viewOf σ (b + 2) p (w ++ [p₁, p₂]) (by simp; omega))) h :=
      fun σ B D hσ p => altResolve_inv hσ (by omega) hn hmpos hdpos _ _
        (fun w hw hnd hB hD => qkLeaf_valid_C hσ hn h2' hdpos p w hw hnd hB hD)
        (fun w hw hnd hD hanc => qkLeaf_valid_D hσ h2' p w hw hnd hD hanc)
        (fun w hw _ hB => by
          change lm3Step bot m b (lastProc p₀ w) (fun p₁ p₂ => σ ((w ++ [p₁, p₂]) ++ [p])) = σ w
          have heq : (fun p₁ p₂ => σ ((w ++ [p₁, p₂]) ++ [p])) = (fun p₁ p₂ => σ (w ++ [p₁, p₂, p])) := by
            funext p₁ p₂; simp [List.append_assoc]
          rw [heq]
          exact lemma_lm3_step_valid hσ hn hdpos (by omega) hB p)
    exact {
      validity := fun σ B D hσ hp₀ p _ => by
        have hv := altResolve_nonByz_of_ancB (hinv σ B D hσ p) (h := b) (w := []) (by simp)
          (by simp) (fun _ ha => by simp [strictAnc] at ha) hp₀
        exact congrArg (·.getD bot) hv
      agreement := fun σ B D hσ p _ q _ => by
        have ha := altResolve_agree hσ.card_B (hinv σ B D hσ p) (hinv σ B D hσ q)
          b [] (by simp) (by simp) (fun _ ha => by simp [strictAnc] at ha)
        exact congrArg (·.getD bot) ha
    }

/-- The tight upper bound for arbitrary natural fault budgets. -/
theorem solvesBA_exactFastBA_tight (bot : V) (p₀ : P) (m d b : Nat)
    (hn : resilienceBound m d b < FinEnum.card P)
    (h2 : 2 * m + 2 * d + b ≤ FinEnum.card P) :
    SolvesBA p₀ m d b (b + 2) (exactFastBAAlg bot p₀ m d b) :=
  solvesBA_exactFastBA bot p₀ m d b hn (Or.inr (Or.inr h2))

end ExactFastBA

/-! ### Bonus Theorem 2: Wang et al. Theorem 1 (`(b + 3)` Rounds under `resilienceBound < n`) -/

section Theorem1
variable {P : Type u} {V : Type v} [FinEnum P] [DecidableEq P] [DecidableEq V]

/-- `(b + 3)`-round algorithm `theorem1BAAlg`: identical to `exactFastBAAlg` except the depth-`b`
leaves also use `LM₃` (requiring only `resilienceBound m d b < n`, with NO `2m + 2d + b ≤ n`). -/
def theorem1BAAlg (bot : V) (p₀ : P) (m d b : Nat) : Algorithm P V (b + 3) :=
  if m = 0 ∨ d = 0 then
    omAlg bot p₀ b (b + 3) (by omega)
  else
    fun _ v =>
      (altResolve p₀ m d b
        (fun w hw => lm3Step bot m b (lastProc p₀ w) (fun p₁ p₂ => v (w ++ [p₁, p₂]) (by simp [hw])))
        (fun w hw => lm3Step bot m b (lastProc p₀ w) (fun p₁ p₂ => v (w ++ [p₁, p₂]) (by simp; omega)))
        b [] (by simp)).getD bot

/-- **Wang et al. Theorem 1 (Fixed & Machine-Verified for ALL `m, d, b ≥ 0`)**:
Whenever `resilienceBound m d b < n`, `theorem1BAAlg` solves `(n, m, d, b)`-BA in `b + 3` rounds! -/
theorem solvesBA_theorem1 (bot : V) (p₀ : P) (m d b : Nat)
    (hn : resilienceBound m d b < FinEnum.card P) :
    SolvesBA p₀ m d b (b + 3) (theorem1BAAlg bot p₀ m d b) := by
  have ⟨_, _, h3b⟩ := resilienceBound_lt_iff.mp hn
  unfold theorem1BAAlg
  by_cases hmd : m = 0 ∨ d = 0
  · simp only [hmd, ↓reduceIte]
    exact solvesBA_om_of_m0_or_d0 (by omega) hmd h3b
  · simp only [hmd, ↓reduceIte]
    have hmpos : 1 ≤ m := by omega
    have hdpos : 1 ≤ d := by omega
    have hlm3 : ∀ (σ : Scenario P V) (B D : PSet P),
        IsScenarioWith p₀ m d b (b + 3) B D σ → ∀ (p : P) (w : List P) (hw : w.length ≤ b),
        B (lastProc p₀ w) = false →
        lm3Step bot m b (lastProc p₀ w)
          (fun p₁ p₂ => viewOf σ (b + 3) p (w ++ [p₁, p₂]) (by simp; omega)) = σ w := by
      intro σ B D hσ p w hw hB
      change lm3Step bot m b (lastProc p₀ w) (fun p₁ p₂ => σ ((w ++ [p₁, p₂]) ++ [p])) = σ w
      have heq : (fun p₁ p₂ => σ ((w ++ [p₁, p₂]) ++ [p])) = (fun p₁ p₂ => σ (w ++ [p₁, p₂, p])) := by
        funext p₁ p₂; simp [List.append_assoc]
      rw [heq]
      exact lemma_lm3_step_valid hσ hn hdpos (by omega) hB p
    have hinv : ∀ (σ : Scenario P V) (B D : PSet P),
        IsScenarioWith p₀ m d b (b + 3) B D σ → ∀ (p : P) (h : Nat), h ≤ b →
        AltInv p₀ m d b B D σ
          (fun w hw => lm3Step bot m b (lastProc p₀ w)
            (fun p₁ p₂ => viewOf σ (b + 3) p (w ++ [p₁, p₂]) (by simp [hw])))
          (fun w hw => lm3Step bot m b (lastProc p₀ w)
            (fun p₁ p₂ => viewOf σ (b + 3) p (w ++ [p₁, p₂]) (by simp; omega))) h :=
      fun σ B D hσ p => altResolve_inv hσ (by omega) hn hmpos hdpos _ _
        (fun w hw _ hB _ => hlm3 σ B D hσ p w (by omega) hB)
        (fun w hw _ hD _ => by
          have hB : B (lastProc p₀ w) = false := by
            cases hb : B (lastProc p₀ w)
            · rfl
            · exfalso; have := hσ.disjoint _ hb; rw [hD] at this; cases this
          exact hlm3 σ B D hσ p w (by omega) hB)
        (fun w hw _ hB => hlm3 σ B D hσ p w (by omega) hB)
    exact {
      validity := fun σ B D hσ hp₀ p _ => by
        have hv := altResolve_nonByz_of_ancB (hinv σ B D hσ p) (h := b) (w := []) (by simp)
          (by simp) (fun _ ha => by simp [strictAnc] at ha) hp₀
        exact congrArg (·.getD bot) hv
      agreement := fun σ B D hσ p _ q _ => by
        have ha := altResolve_agree hσ.card_B (hinv σ B D hσ p) (hinv σ B D hσ q)
          b [] (by simp) (by simp) (fun _ ha => by simp [strictAnc] at ha)
        exact congrArg (·.getD bot) ha
    }

end Theorem1

#print axioms exactFastBAAlg
#print axioms theorem1BAAlg
#print axioms solvesBA_exactFastBA
#print axioms solvesBA_exactFastBA_tight
#print axioms solvesBA_theorem1

end ExactThresholdProof
