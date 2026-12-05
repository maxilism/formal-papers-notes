/-
Lower bounds for dynamic partial-Byzantine agreement, including impossibility in b + 2 rounds below 2*m + 2*d + b when m,d ≥ 1. The proofs work with finite enumerations of processes and arbitrary value types.
-/

namespace LowerBoundProof

universe u v

/-! ### Section 1: Finite Enumeration, `PSet`, and Exact Model Definitions -/

/-- Minimal Mathlib-free analogue of `[Fintype P]`. -/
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

@[simp] theorem FinEnum.card_fin (n : Nat) : FinEnum.card (Fin n) = n :=
  List.length_finRange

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

private theorem nodup_filter {α : Type u} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: tl, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons]
    cases p a
    · exact nodup_filter p hnd.2
    · simp only [↓reduceIte]
      rw [List.nodup_cons]
      exact ⟨fun hm => hnd.1 (List.mem_filter.mp hm).1, nodup_filter p hnd.2⟩

private theorem dropLast_append_getLast {α : Type u} :
    ∀ {l : List α} (h : l ≠ []), l.dropLast ++ [l.getLast h] = l
  | [], h => absurd rfl h
  | [_], _ => rfl
  | a :: b :: tl, _ => by
    simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b tl), List.cons_append,
      List.getLast_cons (List.cons_ne_nil b tl)]
    exact congrArg (List.cons a) (dropLast_append_getLast (List.cons_ne_nil b tl))

private theorem length_filter_eq_countP {α : Type u} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length = l.countP p
  | [] => rfl
  | a :: tl => by
    simp only [List.filter_cons, List.countP_cons]
    cases p a <;> simp [length_filter_eq_countP p tl]

private theorem list_reverseRecOn {α : Type u} {motive : List α → Prop} (l : List α)
    (nil : motive []) (append_singleton : ∀ (u : List α) (a : α), motive u → motive (u ++ [a])) :
    motive l := by
  have h : ∀ (r : List α), motive r.reverse := by
    intro r
    induction r with
    | nil => exact nil
    | cons a tl ih =>
      rw [List.reverse_cons]
      exact append_singleton tl.reverse a ih
  simpa using h l.reverse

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

theorem PSet.card_singleton [DecidableEq P] (y : P) :
    PSet.card (fun x : P => decide (x = y)) = 1 :=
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

theorem PSet.card_insert_le [DecidableEq P] (y : P) (A : PSet P) :
    PSet.card (PSet.insert y A) ≤ PSet.card A + 1 := by
  have h := PSet.card_union_le (fun x : P => decide (x = y)) A
  rw [PSet.card_singleton] at h
  change PSet.card (PSet.union (fun x : P => decide (x = y)) A) ≤ PSet.card A + 1
  omega

theorem PSet.card_insert_of_false [DecidableEq P] {A : PSet P} {y : P} (hy : A y = false) :
    PSet.card (PSet.insert y A) = PSet.card A + 1 := by
  have hdisj : PSet.Disjoint (fun x => decide (x = y)) A := fun x hx => by
    have : x = y := of_decide_eq_true hx; subst this; exact hy
  have h := PSet.card_disj_union hdisj
  rw [PSet.card_singleton] at h
  change PSet.card (PSet.union (fun x => decide (x = y)) A) = PSet.card A + 1
  omega

theorem PSet.card_ofList_le [DecidableEq P] (w : List P) :
    PSet.card (PSet.ofList w) ≤ w.length := by
  induction w with
  | nil =>
    have heq : ∀ x : P, PSet.ofList [] x = PSet.empty x := fun _ => by simp [PSet.ofList, PSet.empty]
    rw [PSet.card_congr heq, PSet.card_empty]; simp
  | cons a tl ih =>
    have heq : ∀ x, PSet.ofList (a :: tl) x = PSet.insert a (PSet.ofList tl) x := fun x => by
      unfold PSet.ofList PSet.insert
      by_cases hxa : x = a <;> simp [hxa]
    rw [PSet.card_congr heq]
    have h1 := PSet.card_insert_le a (PSet.ofList tl)
    simp; omega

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

theorem PSet.card_sdiff_insert_nodup [DecidableEq P] (p₀ : P) (w : List P)
    (hnd : w.Nodup) (hp₀ : p₀ ∉ w) :
    PSet.card (PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList w))) + w.length + 1 = FinEnum.card P := by
  have hpart := PSet.card_partition (PSet.univ (P := P)) (PSet.insert p₀ (PSet.ofList w))
  rw [PSet.card_univ] at hpart
  have hnot : PSet.ofList w p₀ = false := by simp [PSet.ofList, hp₀]
  have hinter : PSet.card (PSet.inter PSet.univ (PSet.insert p₀ (PSet.ofList w))) = w.length + 1 := by
    have heq : ∀ x, PSet.inter PSet.univ (PSet.insert p₀ (PSet.ofList w)) x =
        PSet.insert p₀ (PSet.ofList w) x := fun x => by simp [PSet.inter, PSet.univ]
    rw [PSet.card_congr heq, PSet.card_insert_of_false hnot, PSet.card_ofList_nodup w hnd]
  omega

omit [FinEnum P] in
theorem PSet.disjoint_empty_left (A : PSet P) : PSet.Disjoint PSet.empty A := by
  intro x hx; simp [PSet.empty] at hx

omit [FinEnum P] in
theorem PSet.disjoint_empty_right (A : PSet P) : PSet.Disjoint A PSet.empty := by
  intro x _; rfl

omit [FinEnum P] in
theorem PSet.disjoint_symm {A B : PSet P} (h : PSet.Disjoint A B) : PSet.Disjoint B A := by
  intro x hxB
  cases hA : A x
  · rfl
  · exfalso; have := h x hA; rw [hxB] at this; cases this

end PSetOps

/-! ### The scenario and agreement definitions of Wang et al. -/

def resilienceBound (m d b : Nat) : Nat :=
  max (max (2 * m + d) (2 * d + m)) b + 2 * b

def fastRoundBound (m d b : Nat) : Nat :=
  max (2 * m + 2 * d) (b + 1) + 2 * b

theorem resilienceBound_lt_iff {n m d b : Nat} :
    resilienceBound m d b < n ↔ 2 * m + d + 2 * b < n ∧ 2 * d + m + 2 * b < n ∧ 3 * b < n := by
  unfold resilienceBound; omega

theorem fastRoundBound_le_iff {n m d b : Nat} :
    fastRoundBound m d b ≤ n ↔ 2 * m + 2 * d + 2 * b ≤ n ∧ 3 * b + 1 ≤ n := by
  unfold fastRoundBound; omega

def lastProc {P : Type u} (p₀ : P) (u : List P) : P := u.getLastD p₀

@[simp] theorem lastProc_nil {P : Type u} (p₀ : P) : lastProc p₀ [] = p₀ := rfl

@[simp] theorem lastProc_cons {P : Type u} (p₀ a : P) (u : List P) :
    lastProc p₀ (a :: u) = lastProc a u := by
  cases u with
  | nil => rfl
  | cons b bs =>
    simp [lastProc, List.getLast?_eq_some_getLast (List.cons_ne_nil b bs)]

@[simp] theorem lastProc_append_singleton {P : Type u} (p₀ : P) (u : List P) (q : P) :
    lastProc p₀ (u ++ [q]) = q := by simp [lastProc]

theorem lastProc_eq_getLast {P : Type u} (p₀ : P) {u : List P} (hu : u ≠ []) :
    lastProc p₀ u = u.getLast hu := by
  simp [lastProc, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hu]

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

def SolvableBAIn (P : Type u) (V : Type v) [FinEnum P] (p₀ : P) (m d b k : Nat) : Prop :=
  ∃ F : Algorithm P V k, SolvesBA p₀ m d b k F

theorem IsScenarioWith.mono {P : Type u} {V : Type v} [FinEnum P] {p₀ : P}
    {m m' d d' b b' k : Nat} {B D : PSet P} {σ : Scenario P V}
    (h : IsScenarioWith p₀ m d b k B D σ) (hm : m ≤ m') (hd : d ≤ d') (hb : b ≤ b') :
    IsScenarioWith p₀ m' d' b' k B D σ where
  disjoint := h.disjoint
  card_B := Nat.le_trans h.card_B hb
  card_D := Nat.le_trans h.card_D hm
  correct_honest := h.correct_honest
  partial_honest p hp l hl := by
    obtain ⟨T, hT, hrel⟩ := h.partial_honest p hp l hl
    exact ⟨T, Nat.le_trans hT hd, hrel⟩

theorem SolvesBA.mono {P : Type u} {V : Type v} [FinEnum P] {p₀ : P}
    {m m' d d' b b' k : Nat} {F : Algorithm P V k}
    (h : SolvesBA p₀ m' d' b' k F) (hm : m ≤ m') (hd : d ≤ d') (hb : b ≤ b') :
    SolvesBA p₀ m d b k F where
  validity σ B D hσ := h.validity σ B D (hσ.mono hm hd hb)
  agreement σ B D hσ := h.agreement σ B D (hσ.mono hm hd hb)

/-! ### Computable Voting Helpers (`strictMajorityOn`, `uniqueAtLeastOn`, `strictMajorityOptionOn`) -/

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

theorem strictMajorityOn_congr {bot : V} {S : PSet P} {f g : P → V}
    (h : ∀ x, S x = true → f x = g x) :
    strictMajorityOn bot S f = strictMajorityOn bot S g := by
  have hcnt : ∀ v : V, PSet.card (fun y => S y && decide (f y = v)) =
      PSet.card (fun y => S y && decide (g y = v)) := fun v =>
    PSet.card_congr fun y => by
      cases hSy : S y
      · simp
      · simp [h y hSy]
  unfold strictMajorityOn
  cases hf : (FinEnum.elems (P := P)).find? (fun x =>
      S x && decide (PSet.card S < 2 * PSet.card (fun y => S y && decide (f y = f x)))) with
  | some x =>
    have hpx := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpx
    have hgx : PSet.card S < 2 * PSet.card (fun y => S y && decide (g y = f x)) := by
      rw [← hcnt (f x)]; exact hpx.2
    cases hg : (FinEnum.elems (P := P)).find? (fun z =>
        S z && decide (PSet.card S < 2 * PSet.card (fun y => S y && decide (g y = g z)))) with
    | some z =>
      have hpz := List.find?_some hg
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpz
      exact strictMajority_unique hgx hpz.2
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hg x (FinEnum.complete x)
      simp [hpx.1, ← h x hpx.1, hgx] at hnone
  | none =>
    cases hg : (FinEnum.elems (P := P)).find? (fun z =>
        S z && decide (PSet.card S < 2 * PSet.card (fun y => S y && decide (g y = g z)))) with
    | none => rfl
    | some z =>
      exfalso
      have hpz := List.find?_some hg
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpz
      have hfz : PSet.card S < 2 * PSet.card (fun y => S y && decide (f y = f z)) := by
        rw [hcnt, h z hpz.1]; exact hpz.2
      have hnone := List.find?_eq_none.mp hf z (FinEnum.complete z)
      simp [hpz.1, hfz] at hnone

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

/-- Computable unique-threshold voting (`uniqueAtLeastOn` when `2 * thresh > |S|`, or checking uniqueness). -/
def uniqueAtLeastOn (S : PSet P) (f : P → V) (thresh : Nat) : Option V :=
  match (FinEnum.elems (P := P)).find? (fun x =>
    S x && decide (thresh ≤ PSet.card (fun y => S y && decide (f y = f x)))) with
  | none => none
  | some x =>
    if (FinEnum.elems (P := P)).all (fun z =>
        !(S z) || decide (f z = f x) ||
        decide (PSet.card (fun y => S y && decide (f y = f z)) < thresh)) then
      some (f x)
    else
      none

theorem uniqueAtLeastOn_eq_some {S : PSet P} {f : P → V} {thresh : Nat} {v : V}
    (ht : 0 < thresh)
    (hv : thresh ≤ PSet.card (fun y => S y && decide (f y = v)))
    (huniq : ∀ w : V, thresh ≤ PSet.card (fun y => S y && decide (f y = w)) → w = v) :
    uniqueAtLeastOn S f thresh = some v := by
  unfold uniqueAtLeastOn
  cases hf : (FinEnum.elems (P := P)).find? (fun x =>
      S x && decide (thresh ≤ PSet.card (fun y => S y && decide (f y = f x)))) with
  | none =>
    exfalso
    have hpos : 0 < PSet.card (fun y => S y && decide (f y = v)) := by omega
    obtain ⟨x, hxmem, hxp⟩ := exists_of_countP_pos FinEnum.elems _ hpos
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hxp
    have hnone := List.find?_eq_none.mp hf x hxmem
    simp [hxp.1, hxp.2, hv] at hnone
  | some x =>
    have hpx := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpx
    have hfx : f x = v := huniq (f x) hpx.2
    have hall : (FinEnum.elems (P := P)).all (fun z =>
        !(S z) || decide (f z = f x) ||
        decide (PSet.card (fun y => S y && decide (f y = f z)) < thresh)) = true := by
      rw [List.all_eq_true]
      intro z _
      cases hSz : S z
      · simp
      · by_cases hlt : PSet.card (fun y => S y && decide (f y = f z)) < thresh
        · simp [hlt]
        · have hge : thresh ≤ PSet.card (fun y => S y && decide (f y = f z)) := by omega
          have hfz : f z = v := huniq (f z) hge
          simp [hfz, hfx]
    dsimp only
    rw [hall]
    simp [hfx]

theorem uniqueAtLeastOn_eq_some_of_gt_half {S : PSet P} {f : P → V} {thresh : Nat} {v : V}
    (ht : PSet.card S < 2 * thresh)
    (hv : thresh ≤ PSet.card (fun y => S y && decide (f y = v))) :
    uniqueAtLeastOn S f thresh = some v :=
  uniqueAtLeastOn_eq_some (by omega) hv fun w hw =>
    strictMajority_unique (S := S) (f := f) (by omega) (by omega)

theorem le_card_of_uniqueAtLeastOn_eq_some {S : PSet P} {f : P → V} {thresh : Nat} {v : V}
    (h : uniqueAtLeastOn S f thresh = some v) :
    thresh ≤ PSet.card (fun y => S y && decide (f y = v)) := by
  unfold uniqueAtLeastOn at h
  cases hf : (FinEnum.elems (P := P)).find? (fun x =>
      S x && decide (thresh ≤ PSet.card (fun y => S y && decide (f y = f x)))) with
  | none => rw [hf] at h; cases h
  | some x =>
    rw [hf] at h
    dsimp only at h
    have hpx := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpx
    split at h
    · cases h; exact hpx.2
    · cases h

/-- Computable `strictMajorityOptionOn`. -/
def strictMajorityOptionOn (bot : V) (S : PSet P) (g : P → Option V) : V :=
  let act : PSet P := fun x => S x && (g x).isSome
  match (FinEnum.elems (P := P)).find? (fun x =>
    match g x with
    | none => false
    | some v => S x && decide (PSet.card act < 2 * PSet.card (fun y => S y && decide (g y = some v)))) with
  | some x => (g x).getD bot
  | none => bot

theorem strictMajorityOption_unique {S : PSet P} {g : P → Option V} {v₁ v₂ : V}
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
        (fun x => S x && decide (g x = some v₂))) ≤
        PSet.card (fun x => S x && (g x).isSome) :=
      PSet.card_mono fun x hx => by
        unfold PSet.union at hx
        rcases Bool.or_eq_true .. |>.mp hx with h | h <;>
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          simp [h.1, h.2]
    rw [PSet.card_disj_union hdisj] at hsub
    omega

theorem strictMajorityOptionOn_eq_of_good_gt_bad {bot : V} {S : PSet P} {g : P → Option V} {v : V}
    (hgt : PSet.card (fun x => S x && (g x).isSome && decide (g x ≠ some v)) <
      PSet.card (fun x => S x && decide (g x = some v))) :
    strictMajorityOptionOn bot S g = v := by
  have hpart := PSet.card_partition (fun x => S x && (g x).isSome) (fun x => decide (g x = some v))
  have heq1 : PSet.card (PSet.inter (fun x => S x && (g x).isSome) (fun x => decide (g x = some v))) =
      PSet.card (fun x => S x && decide (g x = some v)) :=
    PSet.card_congr fun x => by
      dsimp only [PSet.inter]
      cases hSx : S x
      · simp
      · cases g x <;> simp
  have heq2 : PSet.card (PSet.sdiff (fun x => S x && (g x).isSome) (fun x => decide (g x = some v))) =
      PSet.card (fun x => S x && (g x).isSome && decide (g x ≠ some v)) :=
    PSet.card_congr fun x => by
      dsimp only [PSet.sdiff]
      cases hSx : S x
      · simp
      · cases hgx : g x with
        | none => simp
        | some u => by_cases hEq : u = v <;> simp [hEq]
  have hlt : PSet.card (fun x => S x && (g x).isSome) <
      2 * PSet.card (fun x => S x && decide (g x = some v)) := by omega
  unfold strictMajorityOptionOn
  dsimp only
  cases hf : (FinEnum.elems (P := P)).find? (fun x =>
      match g x with
      | none => false
      | some w => S x && decide (PSet.card (fun y => S y && (g y).isSome) <
          2 * PSet.card (fun y => S y && decide (g y = some w)))) with
  | some x =>
    have hpx := List.find?_some hf
    cases hgx : g x with
    | none => rw [hgx] at hpx; cases hpx
    | some w =>
      rw [hgx] at hpx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpx
      dsimp only
      rw [hgx]
      exact strictMajorityOption_unique hpx.2 hlt
  | none =>
    exfalso
    have hpos : 0 < PSet.card (fun y => S y && decide (g y = some v)) := by omega
    obtain ⟨x, hxmem, hxp⟩ := exists_of_countP_pos FinEnum.elems _ hpos
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hxp
    have hnone := List.find?_eq_none.mp hf x hxmem
    simp [hxp.1, hxp.2, hlt] at hnone

/-- `lm2Step` over `P \ {x}`. -/
def lm2Step [DecidableEq P] (bot : V) (x : P) (g : P → V) : V :=
  strictMajorityOn bot (PSet.erase PSet.univ x) g

/-- `lm3Step` over `P \ {x}` and `P \ {p₁}`. -/
def lm3Step [DecidableEq P] (bot : V) (m b : Nat) (x : P) (g : P → P → V) : V :=
  let thresh := FinEnum.card P - m - b - 1
  strictMajorityOptionOn bot (PSet.erase PSet.univ x) fun p₁ =>
    uniqueAtLeastOn (PSet.erase PSet.univ p₁) (fun p₂ => g p₁ p₂) thresh

end ComputableVoting

/-! ### Section 2: Self-Contained Resilience & `b = 0` Lower Bounds (Lemmas 3, 4, `n ≤ 3b`, Lemma 7) -/

section SelfContainedLowerBounds

private def foldPair {P : Type u} {V : Type v} (step : P → P → V × V → V × V) :
    P → V × V → List P → V × V
  | _, ab, [] => ab
  | x, ab, p :: rest => foldPair step p (step x p ab) rest

private theorem foldPair_append_singleton {P : Type u} {V : Type v}
    (step : P → P → V × V → V × V) :
    ∀ (u : List P) (x : P) (ab : V × V) (p : P),
      foldPair step x ab (u ++ [p]) = step (lastProc x u) p (foldPair step x ab u)
  | [], _, _, _ => rfl
  | a :: rest, x, ab, p => by
    simp only [List.cons_append, foldPair]
    rw [foldPair_append_singleton step rest a (step x a ab) p]
    cases rest with
    | nil => rfl
    | cons c cs =>
      simp [lastProc, List.getLast?_eq_some_getLast (List.cons_ne_nil c cs)]

private def foldTriple {P : Type u} {V : Type v} (step : P → P → V × V × V → V × V × V) :
    P → V × V × V → List P → V × V × V
  | _, abc, [] => abc
  | x, abc, p :: rest => foldTriple step p (step x p abc) rest

private theorem foldTriple_append_singleton {P : Type u} {V : Type v}
    (step : P → P → V × V × V → V × V × V) :
    ∀ (u : List P) (x : P) (abc : V × V × V) (p : P),
      foldTriple step x abc (u ++ [p]) = step (lastProc x u) p (foldTriple step x abc u)
  | [], _, _, _ => rfl
  | a :: rest, x, abc, p => by
    simp only [List.cons_append, foldTriple]
    rw [foldTriple_append_singleton step rest a (step x a abc) p]
    cases rest with
    | nil => rfl
    | cons c cs =>
      simp [lastProc, List.getLast?_eq_some_getLast (List.cons_ne_nil c cs)]

/-- Helper: filter `FinEnum.elems` removing `p₀` gives a `Nodup` list of length `n - 1`
containing exactly `x ≠ p₀`. -/
private theorem filter_ne_spec {P : Type u} [FinEnum P] [DecidableEq P] (p₀ : P) :
    let L := (FinEnum.elems (P := P)).filter (fun x => decide (x ≠ p₀))
    L.Nodup ∧ L.length + 1 = FinEnum.card P ∧ (∀ x : P, x ∈ L ↔ x ≠ p₀) := by
  refine ⟨nodup_filter _ FinEnum.nodup, ?_, fun x => ?_⟩
  · have hpart := PSet.card_partition (PSet.univ (P := P)) (fun x => decide (x = p₀))
    rw [PSet.card_univ] at hpart
    have h1 : PSet.card (PSet.inter PSet.univ (fun x => decide (x = p₀))) = 1 := by
      have hc : PSet.card (PSet.inter PSet.univ (fun x => decide (x = p₀))) =
          PSet.card (fun x => decide (x = p₀)) :=
        PSet.card_congr (fun x => by simp [PSet.inter, PSet.univ])
      rw [hc, PSet.card_singleton]
    have h2 : PSet.card (PSet.sdiff PSet.univ (fun x => decide (x = p₀))) =
        ((FinEnum.elems (P := P)).filter (fun x => decide (x ≠ p₀))).length := by
      rw [length_filter_eq_countP]
      exact PSet.card_congr fun x => by
        unfold PSet.sdiff PSet.univ; by_cases h : x = p₀ <;> simp [h]
    omega
  · simp [List.mem_filter, FinEnum.complete]

private theorem nodup_append_disj {α : Type u} {l₁ l₂ : List α} (h : (l₁ ++ l₂).Nodup) :
    ∀ x, x ∈ l₁ → x ∉ l₂ := fun x hx1 hx2 =>
  (List.nodup_append.mp h).2.2 x hx1 x hx2 rfl

private structure Partition5 (P : Type u) [FinEnum P] (p₀ : P) (a₁ a₂ a₃ a₄ a₅ : Nat) where
  G : PSet P
  H : PSet P
  I : PSet P
  J : PSet P
  K : PSet P
  k₀ : P
  mem_G : G p₀ = true
  mem_K : K k₀ = true
  card_G : PSet.card G ≤ a₁
  card_H : PSet.card H ≤ a₂
  card_I : PSet.card I ≤ a₃
  card_J : PSet.card J ≤ a₄
  card_K : PSet.card K ≤ a₅
  disj_GH : PSet.Disjoint G H
  disj_GI : PSet.Disjoint G I
  disj_GJ : PSet.Disjoint G J
  disj_GK : PSet.Disjoint G K
  disj_HI : PSet.Disjoint H I
  disj_HJ : PSet.Disjoint H J
  disj_HK : PSet.Disjoint H K
  disj_IJ : PSet.Disjoint I J
  disj_IK : PSet.Disjoint I K
  disj_JK : PSet.Disjoint J K
  cover : ∀ x : P, G x = true ∨ H x = true ∨ I x = true ∨ J x = true ∨ K x = true

private theorem exists_partition5 {P : Type u} [FinEnum P] [DecidableEq P] (p₀ : P)
    {a₁ a₂ a₃ a₄ a₅ : Nat} (ha₁ : 1 ≤ a₁) (ha₅ : 1 ≤ a₅) (hn2 : 2 ≤ FinEnum.card P)
    (hsum : FinEnum.card P ≤ a₁ + a₂ + a₃ + a₄ + a₅) :
    Nonempty (Partition5 P p₀ a₁ a₂ a₃ a₄ a₅) := by
  have ⟨hLnd, hLlen, hLmem⟩ := filter_ne_spec p₀
  cases hL : (FinEnum.elems (P := P)).filter (fun x => decide (x ≠ p₀)) with
  | nil => rw [hL] at hLlen; simp at hLlen; omega
  | cons k₀ rest =>
    rw [hL] at hLnd hLlen hLmem
    have hk₀ne : k₀ ≠ p₀ := (hLmem k₀).mp (by simp)
    have hnd_rest : rest.Nodup := (List.nodup_cons.mp hLnd).2
    have hk₀_nr : k₀ ∉ rest := (List.nodup_cons.mp hLnd).1
    have hp₀_nr : p₀ ∉ rest := fun hm => (hLmem p₀).mp (List.mem_cons_of_mem _ hm) rfl
    let c₁ := a₁ - 1
    let s₁ := rest.take c₁; let r₁ := rest.drop c₁
    let s₂ := r₁.take a₂; let r₂ := r₁.drop a₂
    let s₃ := r₂.take a₃; let r₃ := r₂.drop a₃
    let s₄ := r₃.take a₄; let s₅ := r₃.drop a₄
    have hcat : rest = s₁ ++ (s₂ ++ (s₃ ++ (s₄ ++ s₅))) := by
      simp only [s₁, r₁, s₂, r₂, s₃, r₃, s₄, s₅, List.take_append_drop]
    have hnd1 : (s₁ ++ (s₂ ++ (s₃ ++ (s₄ ++ s₅)))).Nodup := hcat ▸ hnd_rest
    have hnd2 : (s₂ ++ (s₃ ++ (s₄ ++ s₅))).Nodup := (List.nodup_append.mp hnd1).2.1
    have hnd3 : (s₃ ++ (s₄ ++ s₅)).Nodup := (List.nodup_append.mp hnd2).2.1
    have hnd4 : (s₄ ++ s₅).Nodup := (List.nodup_append.mp hnd3).2.1
    have hp_nr : p₀ ∉ s₁ ∧ p₀ ∉ s₂ ∧ p₀ ∉ s₃ ∧ p₀ ∉ s₄ ∧ p₀ ∉ s₅ := by
      have : p₀ ∉ s₁ ++ (s₂ ++ (s₃ ++ (s₄ ++ s₅))) := hcat ▸ hp₀_nr
      simp only [List.mem_append, not_or] at this; exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2⟩
    have hk_nr : k₀ ∉ s₁ ∧ k₀ ∉ s₂ ∧ k₀ ∉ s₃ ∧ k₀ ∉ s₄ ∧ k₀ ∉ s₅ := by
      have : k₀ ∉ s₁ ++ (s₂ ++ (s₃ ++ (s₄ ++ s₅))) := hcat ▸ hk₀_nr
      simp only [List.mem_append, not_or] at this; exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2⟩
    refine ⟨{
      G := PSet.insert p₀ (PSet.ofList s₁)
      H := PSet.ofList s₂
      I := PSet.ofList s₃
      J := PSet.ofList s₄
      K := PSet.insert k₀ (PSet.ofList s₅)
      k₀ := k₀
      mem_G := by simp [PSet.insert]
      mem_K := by simp [PSet.insert]
      card_G := by
        have h1 := PSet.card_insert_le p₀ (PSet.ofList s₁)
        have h2 := PSet.card_ofList_le s₁
        have h3 : s₁.length ≤ c₁ := List.length_take_le _ _
        omega
      card_H := Nat.le_trans (PSet.card_ofList_le s₂) (List.length_take_le _ _)
      card_I := Nat.le_trans (PSet.card_ofList_le s₃) (List.length_take_le _ _)
      card_J := Nat.le_trans (PSet.card_ofList_le s₄) (List.length_take_le _ _)
      card_K := by
        have h1 := PSet.card_insert_le k₀ (PSet.ofList s₅)
        have h2 := PSet.card_ofList_le s₅
        have h3 : s₅.length = rest.length - (c₁ + a₂ + a₃ + a₄) := by
          simp only [s₅, r₃, r₂, r₁, List.length_drop]; omega
        simp only [List.length_cons] at hLlen
        omega
      disj_GH := fun x hG => by
        simp only [PSet.insert, PSet.ofList, Bool.or_eq_true, decide_eq_true_eq] at hG
        simp only [PSet.ofList, decide_eq_false_iff_not]
        rcases hG with rfl | h1
        · exact hp_nr.2.1
        · intro h2; exact nodup_append_disj hnd1 x h1 (by simp [h2])
      disj_GI := fun x hG => by
        simp only [PSet.insert, PSet.ofList, Bool.or_eq_true, decide_eq_true_eq] at hG
        simp only [PSet.ofList, decide_eq_false_iff_not]
        rcases hG with rfl | h1
        · exact hp_nr.2.2.1
        · intro h3; exact nodup_append_disj hnd1 x h1 (by simp [h3])
      disj_GJ := fun x hG => by
        simp only [PSet.insert, PSet.ofList, Bool.or_eq_true, decide_eq_true_eq] at hG
        simp only [PSet.ofList, decide_eq_false_iff_not]
        rcases hG with rfl | h1
        · exact hp_nr.2.2.2.1
        · intro h4; exact nodup_append_disj hnd1 x h1 (by simp [h4])
      disj_GK := fun x hG => by
        simp only [PSet.insert, PSet.ofList, Bool.or_eq_true, decide_eq_true_eq] at hG
        simp only [PSet.insert, PSet.ofList, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        rcases hG with rfl | h1
        · exact ⟨hk₀ne.symm, hp_nr.2.2.2.2⟩
        · exact ⟨fun h => hk_nr.1 (h ▸ h1), fun h5 => nodup_append_disj hnd1 x h1 (by simp [h5])⟩
      disj_HI := fun x hH => by
        simp only [PSet.ofList, decide_eq_true_eq] at hH
        simp only [PSet.ofList, decide_eq_false_iff_not]
        intro h3; exact nodup_append_disj hnd2 x hH (by simp [h3])
      disj_HJ := fun x hH => by
        simp only [PSet.ofList, decide_eq_true_eq] at hH
        simp only [PSet.ofList, decide_eq_false_iff_not]
        intro h4; exact nodup_append_disj hnd2 x hH (by simp [h4])
      disj_HK := fun x hH => by
        simp only [PSet.ofList, decide_eq_true_eq] at hH
        simp only [PSet.insert, PSet.ofList, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨fun h => hk_nr.2.1 (h ▸ hH), fun h5 => nodup_append_disj hnd2 x hH (by simp [h5])⟩
      disj_IJ := fun x hI => by
        simp only [PSet.ofList, decide_eq_true_eq] at hI
        simp only [PSet.ofList, decide_eq_false_iff_not]
        intro h4; exact nodup_append_disj hnd3 x hI (by simp [h4])
      disj_IK := fun x hI => by
        simp only [PSet.ofList, decide_eq_true_eq] at hI
        simp only [PSet.insert, PSet.ofList, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨fun h => hk_nr.2.2.1 (h ▸ hI), fun h5 => nodup_append_disj hnd3 x hI (by simp [h5])⟩
      disj_JK := fun x hJ => by
        simp only [PSet.ofList, decide_eq_true_eq] at hJ
        simp only [PSet.insert, PSet.ofList, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨fun h => hk_nr.2.2.2.1 (h ▸ hJ), fun h5 => nodup_append_disj hnd4 x hJ h5⟩
      cover := fun x => by
        by_cases hxp : x = p₀
        · left; simp [PSet.insert, hxp]
        · have hxL : x ∈ k₀ :: rest := (hLmem x).mpr hxp
          rcases List.mem_cons.mp hxL with rfl | hxr
          · exact Or.inr (Or.inr (Or.inr (Or.inr (by simp [PSet.insert]))))
          · rw [hcat] at hxr
            simp only [List.mem_append] at hxr
            rcases hxr with h1 | h2 | h3 | h4 | h5
            · exact Or.inl (by simp [PSet.insert, PSet.ofList, h1])
            · exact Or.inr (Or.inl (by simp [PSet.ofList, h2]))
            · exact Or.inr (Or.inr (Or.inl (by simp [PSet.ofList, h3])))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [PSet.ofList, h4]))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (by simp [PSet.insert, PSet.ofList, h5]))))
    }⟩

/-- **Lemma 3 (`ResilienceBounds.lean`)**: if `m, d ≥ 1`, `n ≥ 2`, `n ≤ 2m + d + 2b`, and
`v₀ ≠ v₁`, then no `k`-round algorithm solves `(n, m, d, b)`-BA. -/
theorem not_solvesBA_of_le_two_m_add_d_add_two_b {P : Type u} {V : Type v} [FinEnum P]
    [DecidableEq P] {p₀ : P} {m d b k : Nat} (hm : 1 ≤ m) (hd : 1 ≤ d) (hn2 : 2 ≤ FinEnum.card P)
    (hle : FinEnum.card P ≤ 2 * m + d + 2 * b) {v₀ v₁ : V} (hne : v₀ ≠ v₁)
    (F : Algorithm P V k) : ¬ SolvesBA p₀ m d b k F := by
  intro hsol
  obtain ⟨P5⟩ := exists_partition5 p₀ (a₁ := m) (a₂ := m) (a₃ := b) (a₄ := b) (a₅ := d)
    hm hd hn2 (by omega)
  let step : P → P → V × V → V × V := fun x p ab =>
    if P5.G x then (ab.1, if P5.K p then ab.1 else ab.2)
    else if P5.H x then (if P5.K p then ab.2 else ab.1, ab.2)
    else if P5.I x then (ab.1, ab.1)
    else if P5.J x then (ab.2, ab.2)
    else (ab.1, ab.2)
  let pair : List P → V × V := fun u => foldPair step p₀ (v₀, v₁) u
  let α : Scenario P V := fun u => (pair u).1
  let β : Scenario P V := fun u => (pair u).2
  have hstep : ∀ u p, pair (u ++ [p]) = step (lastProc p₀ u) p (pair u) :=
    fun u p => foldPair_append_singleton step u p₀ (v₀, v₁) p
  have hind : ∀ (u : List P) (r : P), P5.K r = true → α (u ++ [r]) = β (u ++ [r]) := by
    intro u
    refine list_reverseRecOn (motive := fun u => ∀ r : P, P5.K r = true → α (u ++ [r]) = β (u ++ [r])) u ?_ ?_
    · intro r hr; simp [α, β, pair, foldPair, step, P5.mem_G, hr]
    · intro u' x ih r hr
      dsimp only [α, β]
      rw [hstep (u' ++ [x]) r, lastProc_append_singleton]
      dsimp only [step]
      rcases P5.cover x with hG | hH | hI | hJ | hK
      · simp [hG, hr]
      · simp [PSet.disjoint_symm P5.disj_GH x hH, hH, hr]
      · simp [PSet.disjoint_symm P5.disj_GI x hI, PSet.disjoint_symm P5.disj_HI x hI, hI]
      · simp [PSet.disjoint_symm P5.disj_GJ x hJ, PSet.disjoint_symm P5.disj_HJ x hJ,
          PSet.disjoint_symm P5.disj_IJ x hJ, hJ]
      · simp only [PSet.disjoint_symm P5.disj_GK x hK, PSet.disjoint_symm P5.disj_HK x hK,
          PSet.disjoint_symm P5.disj_IK x hK, PSet.disjoint_symm P5.disj_JK x hK,
          Bool.false_eq_true, ↓reduceIte]
        exact ih x hK
  have hα : IsScenarioWith p₀ m d b k P5.J P5.H α := by
    refine ⟨PSet.disjoint_symm P5.disj_HJ, P5.card_J, P5.card_H, ?_, ?_⟩
    · intro u _ hJ hH q
      dsimp only [α]; rw [hstep]; dsimp only [step]
      rcases P5.cover (lastProc p₀ u) with hG | hH' | hI | hJ' | hK
      · simp [hG]
      · rw [hH'] at hH; cases hH
      · simp [PSet.disjoint_symm P5.disj_GI _ hI, PSet.disjoint_symm P5.disj_HI _ hI, hI]
      · rw [hJ'] at hJ; cases hJ
      · simp [PSet.disjoint_symm P5.disj_GK _ hK, PSet.disjoint_symm P5.disj_HK _ hK,
          PSet.disjoint_symm P5.disj_IK _ hK, PSet.disjoint_symm P5.disj_JK _ hK]
    · intro p hp l _
      refine ⟨P5.K, P5.card_K, fun u _ hlast q hq => ?_⟩
      dsimp only [α]; rw [hstep, hlast]
      simp [step, PSet.disjoint_symm P5.disj_GH p hp, hp, hq]
  have hβ : IsScenarioWith p₀ m d b k P5.I P5.G β := by
    refine ⟨PSet.disjoint_symm P5.disj_GI, P5.card_I, P5.card_G, ?_, ?_⟩
    · intro u _ hI hG q
      dsimp only [β]; rw [hstep]; dsimp only [step]
      rcases P5.cover (lastProc p₀ u) with hG' | hH | hI' | hJ | hK
      · rw [hG'] at hG; cases hG
      · simp [PSet.disjoint_symm P5.disj_GH _ hH, hH]
      · rw [hI'] at hI; cases hI
      · simp [PSet.disjoint_symm P5.disj_GJ _ hJ, PSet.disjoint_symm P5.disj_HJ _ hJ,
          PSet.disjoint_symm P5.disj_IJ _ hJ, hJ]
      · simp [PSet.disjoint_symm P5.disj_GK _ hK, PSet.disjoint_symm P5.disj_HK _ hK,
          PSet.disjoint_symm P5.disj_IK _ hK, PSet.disjoint_symm P5.disj_JK _ hK]
    · intro p hp l _
      refine ⟨P5.K, P5.card_K, fun u _ hlast q hq => ?_⟩
      dsimp only [β]; rw [hstep, hlast]
      simp [step, hp, hq]
  have hv₁ : F P5.k₀ (viewOf α k P5.k₀) = v₀ :=
    hsol.validity α P5.J P5.H hα (P5.disj_GJ p₀ P5.mem_G) P5.k₀ (PSet.disjoint_symm P5.disj_JK P5.k₀ P5.mem_K)
  have hv₂ : F P5.k₀ (viewOf β k P5.k₀) = v₁ :=
    hsol.validity β P5.I P5.G hβ (P5.disj_GI p₀ P5.mem_G) P5.k₀ (PSet.disjoint_symm P5.disj_IK P5.k₀ P5.mem_K)
  have hview : viewOf α k P5.k₀ = viewOf β k P5.k₀ := by
    funext u _; exact hind u P5.k₀ P5.mem_K
  rw [hview, hv₂] at hv₁
  exact hne hv₁.symm

/-- **Lemma 4 (`ResilienceBounds.lean`)**: if `m, d ≥ 1`, `n ≥ 2`, `n ≤ 2d + m + 2b`, and
`v₀ ≠ v₁`, then no `k`-round algorithm solves `(n, m, d, b)`-BA. -/
theorem not_solvesBA_of_le_two_d_add_m_add_two_b {P : Type u} {V : Type v} [FinEnum P]
    [DecidableEq P] {p₀ : P} {m d b k : Nat} (hm : 1 ≤ m) (hd : 1 ≤ d) (hn2 : 2 ≤ FinEnum.card P)
    (hle : FinEnum.card P ≤ 2 * d + m + 2 * b) {v₀ v₁ : V} (hne : v₀ ≠ v₁)
    (F : Algorithm P V k) : ¬ SolvesBA p₀ m d b k F := by
  intro hsol
  -- Partition5 with (m, d, b, b, d): G=P5.G(m), Iset=P5.H(d), Jset=P5.I(b), Kset=P5.J(b), Hset=P5.K(d)
  obtain ⟨P5⟩ := exists_partition5 p₀ (a₁ := m) (a₂ := d) (a₃ := b) (a₄ := b) (a₅ := d)
    hm hd hn2 (by omega)
  let G := P5.G; let Iset := P5.H; let Jset := P5.I; let Kset := P5.J; let Hset := P5.K
  let step : P → P → V × V → V × V := fun x p ab =>
    if G x then (if Hset p then ab.2 else ab.1, if Iset p then ab.1 else ab.2)
    else if Jset x then (ab.2, ab.2)
    else if Kset x then (ab.1, ab.1)
    else (ab.1, ab.2)
  let pair : List P → V × V := fun u => foldPair step p₀ (v₀, v₁) u
  let α : Scenario P V := fun u => (pair u).1
  let β : Scenario P V := fun u => (pair u).2
  have hstep : ∀ u p, pair (u ++ [p]) = step (lastProc p₀ u) p (pair u) :=
    fun u p => foldPair_append_singleton step u p₀ (v₀, v₁) p
  have hind : ∀ (u : List P) (r : P), Hset r = true ∨ Iset r = true → α (u ++ [r]) = β (u ++ [r]) := by
    intro u
    refine list_reverseRecOn (motive := fun u => ∀ r : P, Hset r = true ∨ Iset r = true → α (u ++ [r]) = β (u ++ [r])) u ?_ ?_
    · intro r hr
      dsimp only [α, β, pair, step]
      simp only [List.nil_append, foldPair]
      rcases hr with hH | hI
      · simp [G, Hset, Iset, P5.mem_G, hH, PSet.disjoint_symm P5.disj_HK r hH]
      · simp [G, Hset, Iset, P5.mem_G, hI, P5.disj_HK r hI]
    · intro u' x ih r hr
      dsimp only [α, β]
      rw [hstep (u' ++ [x]) r, lastProc_append_singleton]
      dsimp only [step]
      rcases P5.cover x with hG | hI | hJ | hK | hH
      · simp only [G, hG, ↓reduceIte]
        rcases hr with hrH | hrI
        · simp [Hset, Iset, hrH, PSet.disjoint_symm P5.disj_HK r hrH]
        · simp [Hset, Iset, hrI, P5.disj_HK r hrI]
      · simp only [G, Jset, Kset, PSet.disjoint_symm P5.disj_GH x hI,
          P5.disj_HI x hI, P5.disj_HJ x hI, Bool.false_eq_true, ↓reduceIte]
        exact ih x (Or.inr hI)
      · simp [G, Jset, PSet.disjoint_symm P5.disj_GI x hJ, hJ]
      · simp [G, Jset, Kset, PSet.disjoint_symm P5.disj_GJ x hK,
          PSet.disjoint_symm P5.disj_IJ x hK, hK]
      · simp only [G, Jset, Kset, PSet.disjoint_symm P5.disj_GK x hH,
          PSet.disjoint_symm P5.disj_IK x hH, PSet.disjoint_symm P5.disj_JK x hH,
          Bool.false_eq_true, ↓reduceIte]
        exact ih x (Or.inl hH)
  have hα : IsScenarioWith p₀ m d b k Jset G α := by
    refine ⟨PSet.disjoint_symm P5.disj_GI, P5.card_I, P5.card_G, ?_, ?_⟩
    · intro u _ hJ hG q
      dsimp only [α]; rw [hstep]; dsimp only [step]
      dsimp only [G, Jset] at hG hJ
      rcases P5.cover (lastProc p₀ u) with hG' | hI | hJ' | hK | hH
      · rw [hG'] at hG; cases hG
      · simp [G, Jset, Kset, PSet.disjoint_symm P5.disj_GH _ hI, P5.disj_HI _ hI, P5.disj_HJ _ hI]
      · rw [hJ'] at hJ; cases hJ
      · simp [G, Jset, Kset, PSet.disjoint_symm P5.disj_GJ _ hK, PSet.disjoint_symm P5.disj_IJ _ hK, hK]
      · simp [G, Jset, Kset, PSet.disjoint_symm P5.disj_GK _ hH,
          PSet.disjoint_symm P5.disj_IK _ hH, PSet.disjoint_symm P5.disj_JK _ hH]
    · intro p hp l _
      refine ⟨Hset, P5.card_K, fun u _ hlast q hq => ?_⟩
      dsimp only [α]; rw [hstep, hlast]
      simp [step, hp, hq]
  have hβ : IsScenarioWith p₀ m d b k Kset G β := by
    refine ⟨PSet.disjoint_symm P5.disj_GJ, P5.card_J, P5.card_G, ?_, ?_⟩
    · intro u _ hK hG q
      dsimp only [β]; rw [hstep]; dsimp only [step]
      dsimp only [G, Kset] at hG hK
      rcases P5.cover (lastProc p₀ u) with hG' | hI | hJ | hK' | hH
      · rw [hG'] at hG; cases hG
      · simp [G, Jset, Kset, PSet.disjoint_symm P5.disj_GH _ hI, P5.disj_HI _ hI, P5.disj_HJ _ hI]
      · simp [G, Jset, PSet.disjoint_symm P5.disj_GI _ hJ, hJ]
      · rw [hK'] at hK; cases hK
      · simp [G, Jset, Kset, PSet.disjoint_symm P5.disj_GK _ hH,
          PSet.disjoint_symm P5.disj_IK _ hH, PSet.disjoint_symm P5.disj_JK _ hH]
    · intro p hp l _
      refine ⟨Iset, P5.card_H, fun u _ hlast q hq => ?_⟩
      dsimp only [β]; rw [hstep, hlast]
      simp [step, hp, hq]
  have hv₁ : F P5.k₀ (viewOf α k P5.k₀) = v₀ :=
    hsol.validity α Jset G hα (P5.disj_GI p₀ P5.mem_G) P5.k₀ (PSet.disjoint_symm P5.disj_IK P5.k₀ P5.mem_K)
  have hv₂ : F P5.k₀ (viewOf β k P5.k₀) = v₁ :=
    hsol.validity β Kset G hβ (P5.disj_GJ p₀ P5.mem_G) P5.k₀ (PSet.disjoint_symm P5.disj_JK P5.k₀ P5.mem_K)
  have hview : viewOf α k P5.k₀ = viewOf β k P5.k₀ := by
    funext u _; exact hind u P5.k₀ (Or.inl P5.mem_K)
  rw [hview, hv₂] at hv₁
  exact hne hv₁.symm

/-- **Lamport-Shostak-Pease `3 ≤ n ≤ 3b` impossibility**. -/
theorem not_solvesBA_of_le_three_b {P : Type u} {V : Type v} [FinEnum P] [DecidableEq P]
    {p₀ : P} {m d b k : Nat} (hn3 : 3 ≤ FinEnum.card P) (hle : FinEnum.card P ≤ 3 * b)
    {v₀ v₁ : V} (hne : v₀ ≠ v₁) (F : Algorithm P V k) : ¬ SolvesBA p₀ m d b k F := by
  intro hsol
  have ⟨hLnd, hLlen, hLmem⟩ := filter_ne_spec p₀
  cases hL : (FinEnum.elems (P := P)).filter (fun x => decide (x ≠ p₀)) with
  | nil => rw [hL] at hLlen; simp at hLlen; omega
  | cons b₀ tl =>
    cases htl : tl with
    | nil => rw [hL, htl] at hLlen; simp at hLlen; omega
    | cons c₀ rest =>
      rw [hL, htl] at hLnd hLlen hLmem
      have hb₀ne : b₀ ≠ p₀ := (hLmem b₀).mp (by simp)
      have hc₀ne : c₀ ≠ p₀ := (hLmem c₀).mp (by simp)
      have hbc : b₀ ≠ c₀ := fun h => (List.nodup_cons.mp hLnd).1 (by simp [h])
      have hb₀_nr : b₀ ∉ rest := fun h => (List.nodup_cons.mp hLnd).1 (by simp [h])
      have hc₀_nr : c₀ ∉ rest := (List.nodup_cons.mp (List.nodup_cons.mp hLnd).2).1
      have hp₀_nr : p₀ ∉ rest := fun h => (hLmem p₀).mp (by simp [h]) rfl
      have hnd_rest : rest.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hLnd).2).2
      let c := b - 1
      let s₁ := rest.take c; let r₁ := rest.drop c
      let s₂ := r₁.take c; let s₃ := r₁.drop c
      have hcat : rest = s₁ ++ (s₂ ++ s₃) := by simp only [s₁, r₁, s₂, s₃, List.take_append_drop]
      have hnd1 : (s₁ ++ (s₂ ++ s₃)).Nodup := hcat ▸ hnd_rest
      have hnd2 : (s₂ ++ s₃).Nodup := (List.nodup_append.mp hnd1).2.1
      have hp_nr : p₀ ∉ s₁ ∧ p₀ ∉ s₂ ∧ p₀ ∉ s₃ := by
        have : p₀ ∉ s₁ ++ (s₂ ++ s₃) := hcat ▸ hp₀_nr
        simp only [List.mem_append, not_or] at this; exact ⟨this.1, this.2.1, this.2.2⟩
      have hb_nr : b₀ ∉ s₁ ∧ b₀ ∉ s₂ ∧ b₀ ∉ s₃ := by
        have : b₀ ∉ s₁ ++ (s₂ ++ s₃) := hcat ▸ hb₀_nr
        simp only [List.mem_append, not_or] at this; exact ⟨this.1, this.2.1, this.2.2⟩
      have hc_nr : c₀ ∉ s₁ ∧ c₀ ∉ s₂ ∧ c₀ ∉ s₃ := by
        have : c₀ ∉ s₁ ++ (s₂ ++ s₃) := hcat ▸ hc₀_nr
        simp only [List.mem_append, not_or] at this; exact ⟨this.1, this.2.1, this.2.2⟩
      let A : PSet P := PSet.insert p₀ (PSet.ofList s₁)
      let B : PSet P := PSet.insert b₀ (PSet.ofList s₂)
      let C : PSet P := PSet.insert c₀ (PSet.ofList s₃)
      have hAcard : PSet.card A ≤ b := by
        dsimp only [A, c]
        have h1 := PSet.card_insert_le p₀ (PSet.ofList s₁)
        have h2 := PSet.card_ofList_le s₁
        have h3 : s₁.length ≤ b - 1 := List.length_take_le _ _
        omega
      have hBcard : PSet.card B ≤ b := by
        dsimp only [B, c]
        have h1 := PSet.card_insert_le b₀ (PSet.ofList s₂)
        have h2 := PSet.card_ofList_le s₂
        have h3 : s₂.length ≤ b - 1 := List.length_take_le _ _
        omega
      have hCcard : PSet.card C ≤ b := by
        dsimp only [C, c]
        have h1 := PSet.card_insert_le c₀ (PSet.ofList s₃)
        have h2 := PSet.card_ofList_le s₃
        have h3 : s₃.length = rest.length - ((b - 1) + (b - 1)) := by
          simp only [s₃, r₁, c, List.length_drop]; omega
        simp only [List.length_cons] at hLlen
        omega
      have hdisjAB : PSet.Disjoint A B := fun x hA => by
        simp only [A, PSet.insert, PSet.ofList, Bool.or_eq_true, decide_eq_true_eq] at hA
        simp only [B, PSet.insert, PSet.ofList, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        rcases hA with rfl | h1
        · exact ⟨hb₀ne.symm, hp_nr.2.1⟩
        · exact ⟨fun h => hb_nr.1 (h ▸ h1), fun h2 => nodup_append_disj hnd1 x h1 (by simp [h2])⟩
      have hdisjAC : PSet.Disjoint A C := fun x hA => by
        simp only [A, PSet.insert, PSet.ofList, Bool.or_eq_true, decide_eq_true_eq] at hA
        simp only [C, PSet.insert, PSet.ofList, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        rcases hA with rfl | h1
        · exact ⟨hc₀ne.symm, hp_nr.2.2⟩
        · exact ⟨fun h => hc_nr.1 (h ▸ h1), fun h3 => nodup_append_disj hnd1 x h1 (by simp [h3])⟩
      have hdisjBC : PSet.Disjoint B C := fun x hB => by
        simp only [B, PSet.insert, PSet.ofList, Bool.or_eq_true, decide_eq_true_eq] at hB
        simp only [C, PSet.insert, PSet.ofList, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        rcases hB with rfl | h2
        · exact ⟨hbc, hb_nr.2.2⟩
        · exact ⟨fun h => hc_nr.2.1 (h ▸ h2), fun h3 => nodup_append_disj hnd2 x h2 h3⟩
      have hcover : ∀ x : P, A x = true ∨ B x = true ∨ C x = true := fun x => by
        by_cases hxp : x = p₀
        · exact Or.inl (by simp [A, PSet.insert, hxp])
        · have hxL : x ∈ b₀ :: c₀ :: rest := (hLmem x).mpr hxp
          rcases List.mem_cons.mp hxL with rfl | hx2
          · exact Or.inr (Or.inl (by simp [B, PSet.insert]))
          · rcases List.mem_cons.mp hx2 with rfl | hxr
            · exact Or.inr (Or.inr (by simp [C, PSet.insert]))
            · rw [hcat] at hxr
              simp only [List.mem_append] at hxr
              rcases hxr with h1 | h2 | h3
              · exact Or.inl (by simp [A, PSet.insert, PSet.ofList, h1])
              · exact Or.inr (Or.inl (by simp [B, PSet.insert, PSet.ofList, h2]))
              · exact Or.inr (Or.inr (by simp [C, PSet.insert, PSet.ofList, h3]))
      let step : P → P → V × V × V → V × V × V := fun x p t =>
        if A x then (t.1, t.2.1, if B p then t.1 else t.2.1)
        else if B x then (t.1, t.2.2, t.2.2)
        else (t.2.2, t.2.1, t.2.2)
      let trip : List P → V × V × V := fun u => foldTriple step p₀ (v₀, v₁, v₀) u
      let α : Scenario P V := fun u => (trip u).1
      let β : Scenario P V := fun u => (trip u).2.1
      let γ : Scenario P V := fun u => (trip u).2.2
      have hstep : ∀ u p, trip (u ++ [p]) = step (lastProc p₀ u) p (trip u) :=
        fun u p => foldTriple_append_singleton step u p₀ (v₀, v₁, v₀) p
      have hind : ∀ u : List P,
          (∀ p, B p = true → α (u ++ [p]) = γ (u ++ [p])) ∧
          (∀ p, C p = true → β (u ++ [p]) = γ (u ++ [p])) := by
        intro u
        refine list_reverseRecOn (motive := fun u =>
            (∀ p, B p = true → α (u ++ [p]) = γ (u ++ [p])) ∧
            (∀ p, C p = true → β (u ++ [p]) = γ (u ++ [p]))) u ?_ ?_
        · constructor
          · intro p hpB; simp [α, γ, trip, foldTriple, step, A, PSet.insert, hpB]
          · intro p hpC; simp [β, γ, trip, foldTriple, step, A, PSet.insert, PSet.disjoint_symm hdisjBC p hpC]
        · intro u' x ih
          rcases hcover x with hA | hB | hC
          · constructor
            · intro p hpB; dsimp only [α, γ]; rw [hstep, lastProc_append_singleton]; simp [step, hA, hpB]
            · intro p hpC; dsimp only [β, γ]; rw [hstep, lastProc_append_singleton]
              simp [step, hA, PSet.disjoint_symm hdisjBC p hpC]
          · constructor
            · intro p _; dsimp only [α, γ]; rw [hstep, lastProc_append_singleton]
              simp only [step, PSet.disjoint_symm hdisjAB x hB, hB, Bool.false_eq_true, ↓reduceIte]
              exact ih.1 x hB
            · intro p _; dsimp only [β, γ]; rw [hstep, lastProc_append_singleton]
              simp [step, PSet.disjoint_symm hdisjAB x hB, hB]
          · constructor
            · intro p _; dsimp only [α, γ]; rw [hstep, lastProc_append_singleton]
              simp [step, PSet.disjoint_symm hdisjAC x hC, PSet.disjoint_symm hdisjBC x hC]
            · intro p _; dsimp only [β, γ]; rw [hstep, lastProc_append_singleton]
              simp only [step, PSet.disjoint_symm hdisjAC x hC, PSet.disjoint_symm hdisjBC x hC,
                Bool.false_eq_true, ↓reduceIte]
              exact ih.2 x hC
      have hα : IsScenarioWith p₀ m d b k C PSet.empty α := by
        refine ⟨PSet.disjoint_empty_right _, hCcard, by simp [PSet.card_empty], ?_, fun _ h => by simp [PSet.empty] at h⟩
        intro u _ hC _ q; dsimp only [α]; rw [hstep]; dsimp only [step]
        rcases hcover (lastProc p₀ u) with hA | hB | hC'
        · simp [hA]
        · simp [PSet.disjoint_symm hdisjAB _ hB, hB]
        · rw [hC'] at hC; cases hC
      have hβ : IsScenarioWith p₀ m d b k B PSet.empty β := by
        refine ⟨PSet.disjoint_empty_right _, hBcard, by simp [PSet.card_empty], ?_, fun _ h => by simp [PSet.empty] at h⟩
        intro u _ hB _ q; dsimp only [β]; rw [hstep]; dsimp only [step]
        rcases hcover (lastProc p₀ u) with hA | hB' | hC
        · simp [hA]
        · rw [hB'] at hB; cases hB
        · simp [PSet.disjoint_symm hdisjAC _ hC, PSet.disjoint_symm hdisjBC _ hC]
      have hγ : IsScenarioWith p₀ m d b k A PSet.empty γ := by
        refine ⟨PSet.disjoint_empty_right _, hAcard, by simp [PSet.card_empty], ?_, fun _ h => by simp [PSet.empty] at h⟩
        intro u _ hA _ q; dsimp only [γ]; rw [hstep]; dsimp only [step]
        rcases hcover (lastProc p₀ u) with hA' | hB | hC
        · rw [hA'] at hA; cases hA
        · simp [PSet.disjoint_symm hdisjAB _ hB, hB]
        · simp [PSet.disjoint_symm hdisjAC _ hC, PSet.disjoint_symm hdisjBC _ hC]
      have hp₀A : A p₀ = true := by simp [A, PSet.insert]
      have hb₀B : B b₀ = true := by simp [B, PSet.insert]
      have hc₀C : C c₀ = true := by simp [C, PSet.insert]
      have hv₁ : F b₀ (viewOf α k b₀) = v₀ :=
        hsol.validity α C PSet.empty hα (hdisjAC p₀ hp₀A) b₀ (hdisjBC b₀ hb₀B)
      have hv₂ : F c₀ (viewOf β k c₀) = v₁ :=
        hsol.validity β B PSet.empty hβ (hdisjAB p₀ hp₀A) c₀ (PSet.disjoint_symm hdisjBC c₀ hc₀C)
      have hagr : F b₀ (viewOf γ k b₀) = F c₀ (viewOf γ k c₀) :=
        hsol.agreement γ A PSet.empty hγ b₀ (PSet.disjoint_symm hdisjAB b₀ hb₀B)
          c₀ (PSet.disjoint_symm hdisjAC c₀ hc₀C)
      have hviewB : viewOf α k b₀ = viewOf γ k b₀ := by funext u _; exact (hind u).1 b₀ hb₀B
      have hviewC : viewOf β k c₀ = viewOf γ k c₀ := by funext u _; exact (hind u).2 c₀ hc₀C
      rw [hviewB, hagr, ← hviewC, hv₂] at hv₁
      exact hne hv₁.symm

/-- **Lemma 7 (`TimeOptimality.lean`)**: for `b = 0`, `m, d ≥ 1`, `3 ≤ n < 2m + 2d`,
no `2`-round BA algorithm exists. -/
theorem not_solvesBA_two_rounds_zero_byz {P : Type u} {V : Type v} [FinEnum P] [DecidableEq P]
    {p₀ : P} {m d : Nat} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hn3 : 3 ≤ FinEnum.card P) (hhi : FinEnum.card P < 2 * m + 2 * d)
    {v₀ v₁ : V} (hne : v₀ ≠ v₁) (F : Algorithm P V 2) : ¬ SolvesBA p₀ m d 0 2 F := by
  intro hsol
  have ⟨hLnd, hLlen, hLmem⟩ := filter_ne_spec p₀
  cases hL : (FinEnum.elems (P := P)).filter (fun x => decide (x ≠ p₀)) with
  | nil => rw [hL] at hLlen; simp at hLlen; omega
  | cons i₀ tl =>
    cases htl : tl with
    | nil => rw [hL, htl] at hLlen; simp at hLlen; omega
    | cons j₀ rest =>
      rw [hL, htl] at hLnd hLlen hLmem
      have hi₀ne : i₀ ≠ p₀ := (hLmem i₀).mp (by simp)
      have hj₀ne : j₀ ≠ p₀ := (hLmem j₀).mp (by simp)
      have hij : i₀ ≠ j₀ := fun h => (List.nodup_cons.mp hLnd).1 (by simp [h])
      have hi₀_nr : i₀ ∉ rest := fun h => (List.nodup_cons.mp hLnd).1 (by simp [h])
      have hj₀_nr : j₀ ∉ rest := (List.nodup_cons.mp (List.nodup_cons.mp hLnd).2).1
      have hp₀_nr : p₀ ∉ rest := fun h => (hLmem p₀).mp (by simp [h]) rfl
      have hnd_rest : rest.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hLnd).2).2
      let s₁ := rest.take (m - 1); let r₁ := rest.drop (m - 1)
      let s₂ := r₁.take (m - 1); let r₂ := r₁.drop (m - 1)
      let s₃ := r₂.take (d - 1); let s₄ := r₂.drop (d - 1)
      have hcat : rest = s₁ ++ (s₂ ++ (s₃ ++ s₄)) := by
        simp only [s₁, r₁, s₂, r₂, s₃, s₄, List.take_append_drop]
      have hnd1 : (s₁ ++ (s₂ ++ (s₃ ++ s₄))).Nodup := hcat ▸ hnd_rest
      have hnd2 : (s₂ ++ (s₃ ++ s₄)).Nodup := (List.nodup_append.mp hnd1).2.1
      have hnd3 : (s₃ ++ s₄).Nodup := (List.nodup_append.mp hnd2).2.1
      have hp_nr : p₀ ∉ s₁ ∧ p₀ ∉ s₂ ∧ p₀ ∉ s₃ ∧ p₀ ∉ s₄ := by
        have : p₀ ∉ s₁ ++ (s₂ ++ (s₃ ++ s₄)) := hcat ▸ hp₀_nr
        simp only [List.mem_append, not_or] at this; exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
      have hi_nr : i₀ ∉ s₁ ∧ i₀ ∉ s₂ ∧ i₀ ∉ s₃ ∧ i₀ ∉ s₄ := by
        have : i₀ ∉ s₁ ++ (s₂ ++ (s₃ ++ s₄)) := hcat ▸ hi₀_nr
        simp only [List.mem_append, not_or] at this; exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
      have hj_nr : j₀ ∉ s₁ ∧ j₀ ∉ s₂ ∧ j₀ ∉ s₃ ∧ j₀ ∉ s₄ := by
        have : j₀ ∉ s₁ ++ (s₂ ++ (s₃ ++ s₄)) := hcat ▸ hj₀_nr
        simp only [List.mem_append, not_or] at this; exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
      let G : PSet P := PSet.ofList s₁
      let H : PSet P := PSet.ofList s₂
      let I : PSet P := PSet.insert i₀ (PSet.ofList s₃)
      let J : PSet P := PSet.insert j₀ (PSet.ofList s₄)
      have hcardG : PSet.card (PSet.insert p₀ G) ≤ m := by
        dsimp only [G]
        have h1 := PSet.card_insert_le p₀ (PSet.ofList s₁)
        have h2 := PSet.card_ofList_le s₁
        have h3 : s₁.length ≤ m - 1 := List.length_take_le _ _
        omega
      have hcardH : PSet.card (PSet.insert p₀ H) ≤ m := by
        dsimp only [H]
        have h1 := PSet.card_insert_le p₀ (PSet.ofList s₂)
        have h2 := PSet.card_ofList_le s₂
        have h3 : s₂.length ≤ m - 1 := List.length_take_le _ _
        omega
      have hcardI : PSet.card I ≤ d := by
        dsimp only [I]
        have h1 := PSet.card_insert_le i₀ (PSet.ofList s₃)
        have h2 := PSet.card_ofList_le s₃
        have h3 : s₃.length ≤ d - 1 := List.length_take_le _ _
        omega
      have hcardJ : PSet.card J ≤ d := by
        dsimp only [J]
        have h1 := PSet.card_insert_le j₀ (PSet.ofList s₄)
        have h2 := PSet.card_ofList_le s₄
        have h3 : s₄.length = rest.length - ((m - 1) + (m - 1) + (d - 1)) := by
          simp only [s₄, r₂, r₁, List.length_drop]; omega
        simp only [List.length_cons] at hLlen
        omega
      have hdisjGH : PSet.Disjoint G H := fun x hG => by
        simp only [G, PSet.ofList, decide_eq_true_eq] at hG
        simp only [H, PSet.ofList, decide_eq_false_iff_not]
        intro hH; exact nodup_append_disj hnd1 x hG (by simp [hH])
      have hdisjGI : PSet.Disjoint G I := fun x hG => by
        simp only [G, PSet.ofList, decide_eq_true_eq] at hG
        simp only [I, PSet.insert, PSet.ofList, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨fun h => hi_nr.1 (h ▸ hG), fun h3 => nodup_append_disj hnd1 x hG (by simp [h3])⟩
      have hdisjGJ : PSet.Disjoint G J := fun x hG => by
        simp only [G, PSet.ofList, decide_eq_true_eq] at hG
        simp only [J, PSet.insert, PSet.ofList, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨fun h => hj_nr.1 (h ▸ hG), fun h4 => nodup_append_disj hnd1 x hG (by simp [h4])⟩
      have hdisjHI : PSet.Disjoint H I := fun x hH => by
        simp only [H, PSet.ofList, decide_eq_true_eq] at hH
        simp only [I, PSet.insert, PSet.ofList, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨fun h => hi_nr.2.1 (h ▸ hH), fun h3 => nodup_append_disj hnd2 x hH (by simp [h3])⟩
      have hdisjHJ : PSet.Disjoint H J := fun x hH => by
        simp only [H, PSet.ofList, decide_eq_true_eq] at hH
        simp only [J, PSet.insert, PSet.ofList, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨fun h => hj_nr.2.1 (h ▸ hH), fun h4 => nodup_append_disj hnd2 x hH (by simp [h4])⟩
      have hdisjIJ : PSet.Disjoint I J := fun x hI => by
        simp only [I, PSet.insert, PSet.ofList, Bool.or_eq_true, decide_eq_true_eq] at hI
        simp only [J, PSet.insert, PSet.ofList, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        rcases hI with rfl | h3
        · exact ⟨hij, hi_nr.2.2.2⟩
        · exact ⟨fun h => hj_nr.2.2.1 (h ▸ h3), fun h4 => nodup_append_disj hnd3 x h3 h4⟩
      have hp₀H : H p₀ = false := by simp [H, PSet.ofList, hp_nr.2.1]
      have hp₀J : J p₀ = false := by simp [J, PSet.insert, PSet.ofList, hj₀ne.symm, hp_nr.2.2.2]
      have hi₀I : I i₀ = true := by simp [I, PSet.insert]
      have hcover : ∀ x : P, x = p₀ ∨ G x = true ∨ H x = true ∨ I x = true ∨ J x = true := fun x => by
        by_cases hxp : x = p₀
        · exact Or.inl hxp
        · have hxL : x ∈ i₀ :: j₀ :: rest := (hLmem x).mpr hxp
          rcases List.mem_cons.mp hxL with rfl | hx2
          · exact Or.inr (Or.inr (Or.inr (Or.inl hi₀I)))
          · rcases List.mem_cons.mp hx2 with rfl | hxr
            · exact Or.inr (Or.inr (Or.inr (Or.inr (by simp [J, PSet.insert]))))
            · rw [hcat] at hxr
              simp only [List.mem_append] at hxr
              rcases hxr with h1 | h2 | h3 | h4
              · exact Or.inr (Or.inl (by simp [G, PSet.ofList, h1]))
              · exact Or.inr (Or.inr (Or.inl (by simp [H, PSet.ofList, h2])))
              · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [I, PSet.insert, PSet.ofList, h3]))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (by simp [J, PSet.insert, PSet.ofList, h4]))))
      let α : Scenario P V := fun u =>
        match u with
        | [] => v₀
        | [q] => if I q then v₁ else v₀
        | [q₁, q₂] =>
            if PSet.insert p₀ G q₁ then
              if I q₂ then v₁ else (if I q₁ then v₁ else v₀)
            else
              if I q₁ then v₁ else v₀
        | _ => v₀
      let β : Scenario P V := fun u =>
        match u with
        | [] => v₁
        | [q] => if J q then v₀ else v₁
        | [q₁, q₂] =>
            if H q₁ then
              if I q₂ then v₀ else (if J q₁ then v₀ else v₁)
            else
              if J q₁ then v₀ else v₁
        | _ => v₁
      have hα : IsScenarioWith p₀ m d 0 2 PSet.empty (PSet.insert p₀ G) α := by
        refine ⟨PSet.disjoint_empty_left _, by simp [PSet.card_empty], hcardG, ?_, ?_⟩
        · intro u hu _ hxD q
          match u with
          | [] => simp [PSet.insert] at hxD
          | [q₁] => simp [lastProc_cons, lastProc_nil] at hxD; simp [α, hxD]
          | _ :: _ :: _ => simp at hu; omega
        · intro p hpD l hl
          refine ⟨I, hcardI, fun u hu hlast q hqI => ?_⟩
          match l with
          | 0 =>
            have hu0 : u = [] := List.eq_nil_of_length_eq_zero hu
            subst hu0; simp [α, hqI]
          | 1 =>
            match u with
            | [q₁] =>
              have hq1 : q₁ = p := hlast; subst hq1
              simp [α, hpD, hqI]
            | [] | _ :: _ :: _ => simp at hu
          | l + 2 => omega
      have hβ : IsScenarioWith p₀ m d 0 2 PSet.empty (PSet.insert p₀ H) β := by
        refine ⟨PSet.disjoint_empty_left _, by simp [PSet.card_empty], hcardH, ?_, ?_⟩
        · intro u hu _ hxD q
          match u with
          | [] => simp [PSet.insert] at hxD
          | [q₁] =>
            have hH : H q₁ = false := by
              simp only [lastProc_cons, lastProc_nil, PSet.insert, Bool.or_eq_false_iff] at hxD
              exact hxD.2
            simp [β, hH]
          | _ :: _ :: _ => simp at hu; omega
        · intro p hpD l hl
          match l with
          | 0 =>
            refine ⟨J, hcardJ, fun u hu _ q hqJ => ?_⟩
            have hu0 : u = [] := List.eq_nil_of_length_eq_zero hu
            subst hu0; simp [β, hqJ]
          | 1 =>
            refine ⟨I, hcardI, fun u hu _ q hqI => ?_⟩
            match u with
            | [q₁] => simp [β, hqI]
            | [] | _ :: _ :: _ => simp at hu
          | l + 2 => omega
      have hview : viewOf α 2 i₀ = viewOf β 2 i₀ := by
        funext u hu
        match u with
        | [] => simp [viewOf, α, β, hi₀I, hdisjIJ i₀ hi₀I]
        | [q₁] =>
          dsimp only [viewOf, List.cons_append, List.nil_append, α, β]
          rcases hcover q₁ with rfl | hG | hH | hI | hJ
          · simp [PSet.insert, hi₀I, hp₀H, hp₀J]
          · simp [PSet.insert, hG, hi₀I, hdisjGH q₁ hG, hdisjGJ q₁ hG]
          · have hqne : q₁ ≠ p₀ := fun h => by rw [h, hp₀H] at hH; cases hH
            simp [PSet.insert, hqne, PSet.disjoint_symm hdisjGH q₁ hH, hdisjHI q₁ hH, hH, hi₀I]
          · have hqne : q₁ ≠ p₀ := fun h => by
              rw [h] at hI
              simp only [I, PSet.insert, PSet.ofList, Bool.or_eq_true, decide_eq_true_eq] at hI
              rcases hI with h1 | h3
              · exact hi₀ne h1.symm
              · exact hp_nr.2.2.1 h3
            simp [PSet.insert, hqne, PSet.disjoint_symm hdisjGI q₁ hI,
              PSet.disjoint_symm hdisjHI q₁ hI, hI, hdisjIJ q₁ hI]
          · have hqne : q₁ ≠ p₀ := fun h => by rw [h, hp₀J] at hJ; cases hJ
            simp [PSet.insert, hqne, PSet.disjoint_symm hdisjGJ q₁ hJ,
              PSet.disjoint_symm hdisjIJ q₁ hJ, PSet.disjoint_symm hdisjHJ q₁ hJ, hJ]
        | _ :: _ :: _ => simp at hu; omega
      have hv₀ : F i₀ (viewOf α 2 i₀) = v₀ :=
        hsol.validity α PSet.empty (PSet.insert p₀ G) hα rfl i₀ rfl
      have hv₁ : F i₀ (viewOf β 2 i₀) = v₁ :=
        hsol.validity β PSet.empty (PSet.insert p₀ H) hβ rfl i₀ rfl
      rw [hview, hv₁] at hv₀
      exact hne hv₀.symm

end SelfContainedLowerBounds

/-! ### Section 3: Theorem A (`n < 2m + 2d + b` ⇒ No `(b + 2)`-Round Algorithm) -/

section TheoremA

/-- Computable bijection `Fin (FinEnum.card P) ↔ P` using `FinEnum.elems` (ZERO `Classical.choice`). -/
private def toProc {P : Type u} [FinEnum P] (i : Fin (FinEnum.card P)) : P :=
  (FinEnum.elems (P := P))[i.val]'i.isLt

private def toFin {P : Type u} [FinEnum P] [DecidableEq P] (p : P) : Fin (FinEnum.card P) :=
  ⟨(FinEnum.elems (P := P)).idxOf p, List.idxOf_lt_length_of_mem (FinEnum.complete p)⟩

private theorem toProc_toFin {P : Type u} [FinEnum P] [DecidableEq P] (p : P) :
    toProc (toFin p) = p :=
  List.getElem_idxOf (List.idxOf_lt_length_of_mem (FinEnum.complete p))

private theorem toFin_toProc {P : Type u} [FinEnum P] [DecidableEq P] (i : Fin (FinEnum.card P)) :
    toFin (toProc i) = i := by
  apply Fin.ext
  exact List.Nodup.idxOf_getElem FinEnum.nodup i.val i.isLt

private theorem toProc_inj {P : Type u} [FinEnum P] [DecidableEq P] {i j : Fin (FinEnum.card P)}
    (h : toProc i = toProc j) : i = j := by
  have := congrArg toFin h
  rwa [toFin_toProc, toFin_toProc] at this

private theorem lastProc_map {P : Type u} {Q : Type w} (f : P → Q) (p₀ : P) (u : List P) :
    lastProc (f p₀) (u.map f) = f (lastProc p₀ u) := by
  refine list_reverseRecOn (motive := fun u => lastProc (f p₀) (u.map f) = f (lastProc p₀ u)) u rfl ?_
  intro u' x _
  simp [List.map_append]

private theorem card_pullback_toFin {P : Type u} [FinEnum P] [DecidableEq P]
    (A : PSet (Fin (FinEnum.card P))) :
    PSet.card (fun p : P => A (toFin p)) = PSet.card A := by
  unfold PSet.card
  change (FinEnum.elems (P := P)).countP (fun p => A (toFin p)) =
    (List.finRange (FinEnum.card P)).countP A
  have hmap : (List.finRange (FinEnum.card P)).map toProc = FinEnum.elems (P := P) := by
    apply List.ext_getElem
    · rw [List.length_map, List.length_finRange]; rfl
    · intro i h1 h2; simp [toProc]
  rw [← hmap, List.countP_map]
  refine countP_congr _ fun i _ => ?_
  simp [Function.comp, toFin_toProc]

private theorem isScenarioWith_pullback {P : Type u} {V : Type v} [FinEnum P] [DecidableEq P]
    {p₀ : P} {m d b k : Nat} {B D : PSet (Fin (FinEnum.card P))}
    {σ : Scenario (Fin (FinEnum.card P)) V}
    (hσ : IsScenarioWith (toFin p₀) m d b k B D σ) :
    IsScenarioWith p₀ m d b k (fun p => B (toFin p)) (fun p => D (toFin p))
      (fun u => σ (u.map toFin)) where
  disjoint p hp := hσ.disjoint (toFin p) hp
  card_B := by rw [card_pullback_toFin]; exact hσ.card_B
  card_D := by rw [card_pullback_toFin]; exact hσ.card_D
  correct_honest u hu hB hD q := by
    have h := hσ.correct_honest (u.map toFin) (by simpa using hu)
      (by rwa [lastProc_map]) (by rwa [lastProc_map]) (toFin q)
    simpa [List.map_append] using h
  partial_honest p hp l hl := by
    obtain ⟨T, hT, hrel⟩ := hσ.partial_honest (toFin p) hp l hl
    refine ⟨fun q => T (toFin q), by rw [card_pullback_toFin]; exact hT, fun u hu hlast q hq => ?_⟩
    have h := hrel (u.map toFin) (by simpa using hu) (by rw [lastProc_map, hlast]) (toFin q) hq
    simpa [List.map_append] using h

private theorem solvesBA_fin_of_finEnum {P : Type u} {V : Type v} [FinEnum P] [DecidableEq P]
    {p₀ : P} {m d b k : Nat} {F : Algorithm P V k} (hsol : SolvesBA p₀ m d b k F) :
    ∃ F' : Algorithm (Fin (FinEnum.card P)) V k, SolvesBA (toFin p₀) m d b k F' := by
  let F' : Algorithm (Fin (FinEnum.card P)) V k := fun i v =>
    F (toProc i) fun u hu => v (u.map toFin) (by simpa using hu)
  refine ⟨F', ?_, ?_⟩
  · intro σ B D hσ hp₀ i hiB
    have hσ' := isScenarioWith_pullback hσ
    have hval := hsol.validity (fun u => σ (u.map toFin)) _ _ hσ' hp₀ (toProc i)
      (by simpa [toFin_toProc] using hiB)
    have hview : (fun u hu => viewOf σ k i (u.map toFin) (by simpa using hu)) =
        viewOf (fun u => σ (u.map toFin)) k (toProc i) := by
      funext u hu; simp [viewOf, List.map_append, toFin_toProc]
    simpa [F', hview] using hval
  · intro σ B D hσ i₁ hi₁ i₂ hi₂
    have hσ' := isScenarioWith_pullback hσ
    have hagr := hsol.agreement (fun u => σ (u.map toFin)) _ _ hσ'
      (toProc i₁) (by simpa [toFin_toProc] using hi₁)
      (toProc i₂) (by simpa [toFin_toProc] using hi₂)
    have hv₁ : (fun u hu => viewOf σ k i₁ (u.map toFin) (by simpa using hu)) =
        viewOf (fun u => σ (u.map toFin)) k (toProc i₁) := by
      funext u hu; simp [viewOf, List.map_append, toFin_toProc]
    have hv₂ : (fun u hu => viewOf σ k i₂ (u.map toFin) (by simpa using hu)) =
        viewOf (fun u => σ (u.map toFin)) k (toProc i₂) := by
      funext u hu; simp [viewOf, List.map_append, toFin_toProc]
    simpa [F', hv₁, hv₂] using hagr

/-! #### Base-`n` Radix Encoding (pure Lean 4 core) -/

private def baseVal {n : Nat} : List (Fin n) → Nat
  | [] => 0
  | a :: rest => a.val * n ^ rest.length + baseVal rest

private def baseDigits (n : Nat) (hn : 0 < n) : Nat → Nat → List (Fin n)
  | 0, _ => []
  | len + 1, x =>
      let q := x / n ^ len
      let r := x % n ^ len
      ⟨q % n, Nat.mod_lt _ hn⟩ :: baseDigits n hn len r

private theorem baseDigits_length (n : Nat) (hn : 0 < n) :
    ∀ (len x : Nat), (baseDigits n hn len x).length = len
  | 0, _ => rfl
  | len + 1, x => by simp [baseDigits, baseDigits_length n hn len]

private theorem pow_pos_nat {n : Nat} (hn : 0 < n) : ∀ k : Nat, 0 < n ^ k
  | 0 => by simp
  | k + 1 => by rw [Nat.pow_succ]; exact Nat.mul_pos (pow_pos_nat hn k) hn

private theorem baseVal_lt {n : Nat} : ∀ (u : List (Fin n)), baseVal u < n ^ u.length
  | [] => by simp [baseVal]
  | a :: rest => by
    have hrest := baseVal_lt rest
    have ha : a.val + 1 ≤ n := a.isLt
    simp only [baseVal, List.length_cons, Nat.pow_succ]
    have h1 : (a.val + 1) * n ^ rest.length = a.val * n ^ rest.length + n ^ rest.length :=
      Nat.succ_mul a.val (n ^ rest.length)
    have h2 : (a.val + 1) * n ^ rest.length ≤ n * n ^ rest.length :=
      Nat.mul_le_mul_right _ ha
    have h3 : n * n ^ rest.length = n ^ rest.length * n := Nat.mul_comm _ _
    omega

private theorem baseVal_baseDigits (n : Nat) (hn : 0 < n) :
    ∀ (len x : Nat), x < n ^ len → baseVal (baseDigits n hn len x) = x
  | 0, x, hx => by simp at hx; simp [baseDigits, baseVal, hx]
  | len + 1, x, hx => by
    have hpow : 0 < n ^ len := pow_pos_nat hn len
    have hqlt : x / n ^ len < n := by
      rw [Nat.div_lt_iff_lt_mul hpow]
      rw [Nat.pow_succ] at hx
      rw [Nat.mul_comm] at hx
      exact hx
    have hrmod : x % n ^ len < n ^ len := Nat.mod_lt _ hpow
    simp only [baseDigits, baseVal, baseDigits_length n hn len]
    rw [Nat.mod_eq_of_lt hqlt, baseVal_baseDigits n hn len _ hrmod]
    have hdiv := Nat.div_add_mod x (n ^ len)
    have hcomm : x / n ^ len * n ^ len = n ^ len * (x / n ^ len) := Nat.mul_comm _ _
    omega

private theorem baseVal_inj {n : Nat} :
    ∀ {u v : List (Fin n)}, u.length = v.length → baseVal u = baseVal v → u = v
  | [], [], _, _ => rfl
  | a :: us, b :: vs, hlen, hval => by
    have hlen' : us.length = vs.length := by simpa using hlen
    have hu := baseVal_lt us
    have hv := baseVal_lt vs
    simp only [baseVal, hlen'] at hval
    have hab : a.val = b.val := by
      by_cases hlt : a.val < b.val
      · have h1 : (a.val + 1) * n ^ vs.length ≤ b.val * n ^ vs.length :=
          Nat.mul_le_mul_right _ hlt
        rw [Nat.succ_mul] at h1; rw [hlen'] at hu; omega
      · by_cases hgt : b.val < a.val
        · have h1 : (b.val + 1) * n ^ vs.length ≤ a.val * n ^ vs.length :=
            Nat.mul_le_mul_right _ hgt
          rw [Nat.succ_mul] at h1; omega
        · omega
    have hab' : a = b := Fin.ext hab
    have htail : baseVal us = baseVal vs := by rw [hab] at hval; omega
    rw [hab', baseVal_inj hlen' htail]

private theorem baseVal_append {n : Nat} :
    ∀ (u v : List (Fin n)), baseVal (u ++ v) = baseVal u * n ^ v.length + baseVal v
  | [], v => by simp [baseVal]
  | a :: us, v => by
    simp only [List.cons_append, baseVal, List.length_append, baseVal_append us v, Nat.pow_add]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

private def padMax (n : Nat) (hn : 0 < n) (b : Nat) (u : List (Fin n)) : List (Fin n) :=
  if u.length ≤ b then
    u ++ List.replicate (b - u.length) ⟨n - 1, Nat.sub_lt hn (by omega)⟩
  else
    u.take b

private theorem padMax_length (n : Nat) (hn : 0 < n) (b : Nat) (u : List (Fin n)) :
    (padMax n hn b u).length = b := by
  unfold padMax; split <;> simp <;> omega

private theorem padMax_eq_self {n : Nat} {hn : 0 < n} {b : Nat} {u : List (Fin n)} (hu : u.length = b) :
    padMax n hn b u = u := by simp [padMax, hu]

private theorem padMax_append_of_le {n : Nat} {hn : 0 < n} {b : Nat} {u : List (Fin n)}
    (hu : b ≤ u.length) (q : Fin n) :
    padMax n hn b (u ++ [q]) = padMax n hn b u := by
  unfold padMax
  have h1 : ¬ (u ++ [q]).length ≤ b := by simp; omega
  rw [ite_eq_right h1]
  by_cases h2 : u.length ≤ b
  · have hEq : u.length = b := Nat.le_antisymm h2 hu
    simp [hEq]
  · rw [ite_eq_right h2, List.take_append_of_le_length hu]

private theorem baseVal_padMax_le {n : Nat} {hn : 0 < n} {b : Nat} {u : List (Fin n)}
    (hu : u.length < b) (q : Fin n) :
    baseVal (padMax n hn b (u ++ [q])) ≤ baseVal (padMax n hn b u) := by
  have h1 : u.length + 1 ≤ b := by omega
  have h2 : u.length ≤ b := Nat.le_of_lt hu
  simp only [padMax, List.length_append, List.length_singleton, h1, h2, ↓reduceIte, baseVal_append,
    List.length_replicate]
  have hrem : b - u.length = (b - (u.length + 1)) + 1 := by omega
  rw [hrem, List.replicate_succ]
  simp only [baseVal, List.length_nil, Nat.pow_zero, Nat.mul_one, Nat.add_zero, Nat.pow_one,
    List.length_replicate]
  have hqle : q.val ≤ n - 1 := Nat.le_sub_one_of_lt q.isLt
  have hpow : n ^ (b - (u.length + 1) + 1) = n ^ (b - (u.length + 1)) * n := Nat.pow_succ _ _
  rw [hpow]
  have hmul : q.val * n ^ (b - (u.length + 1)) ≤ (n - 1) * n ^ (b - (u.length + 1)) :=
    Nat.mul_le_mul_right _ hqle
  have hcomm : baseVal u * (n ^ (b - (u.length + 1)) * n) =
      (baseVal u * n) * n ^ (b - (u.length + 1)) := by
    rw [Nat.mul_comm (n ^ _) n, ← Nat.mul_assoc]
  rw [hcomm, Nat.add_mul]
  omega

private theorem take_eq_of_baseVal_between {n : Nat} {hn : 0 < n} {b x : Nat}
    (hx : x < n ^ b) {u : List (Fin n)} (hu : u.length < b) (q : Fin n)
    (hlt : baseVal (padMax n hn b (u ++ [q])) < x)
    (hge : x ≤ baseVal (padMax n hn b u)) :
    u = (baseDigits n hn b x).take u.length := by
  let w := baseDigits n hn b x
  have hwlen : w.length = b := baseDigits_length n hn b x
  have hwval : baseVal w = x := baseVal_baseDigits n hn b x hx
  have htklen : (w.take u.length).length = u.length := by simp [hwlen, Nat.le_of_lt hu]
  have hdtlen : (w.drop u.length).length = b - u.length := by simp [hwlen]
  have hwsplit : x = baseVal (w.take u.length) * n ^ (b - u.length) + baseVal (w.drop u.length) := by
    calc x = baseVal w := hwval.symm
      _ = baseVal (w.take u.length ++ w.drop u.length) := by rw [List.take_append_drop]
      _ = baseVal (w.take u.length) * n ^ (w.drop u.length).length + baseVal (w.drop u.length) :=
            baseVal_append _ _
      _ = baseVal (w.take u.length) * n ^ (b - u.length) + baseVal (w.drop u.length) := by
            rw [hdtlen]
  have hdrop_lt : baseVal (w.drop u.length) < n ^ (b - u.length) := by
    rw [← hdtlen]; exact baseVal_lt _
  have hpad_u : baseVal (padMax n hn b u) < (baseVal u + 1) * n ^ (b - u.length) := by
    simp only [padMax, Nat.le_of_lt hu, ↓reduceIte, baseVal_append, List.length_replicate]
    have hrep := baseVal_lt (List.replicate (b - u.length) ⟨n - 1, Nat.sub_lt hn (by omega)⟩)
    simp only [List.length_replicate] at hrep
    rw [Nat.succ_mul]
    omega
  have hpad_uq : baseVal u * n ^ (b - u.length) ≤ baseVal (padMax n hn b (u ++ [q])) := by
    have h1 : u.length + 1 ≤ b := by omega
    simp only [padMax, List.length_append, List.length_singleton, h1, ↓reduceIte, baseVal_append,
      List.length_replicate, Nat.pow_one]
    have hrem : b - u.length = 1 + (b - (u.length + 1)) := by omega
    rw [hrem, Nat.pow_add, Nat.pow_one, Nat.add_mul, ← Nat.mul_assoc]
    omega
  have hEqVal : baseVal u = baseVal (w.take u.length) := by
    by_cases h1 : baseVal u < baseVal (w.take u.length)
    · have hm : (baseVal u + 1) * n ^ (b - u.length) ≤
          baseVal (w.take u.length) * n ^ (b - u.length) := Nat.mul_le_mul_right _ h1
      omega
    · by_cases h2 : baseVal (w.take u.length) < baseVal u
      · have hm : (baseVal (w.take u.length) + 1) * n ^ (b - u.length) ≤
            baseVal u * n ^ (b - u.length) := Nat.mul_le_mul_right _ h2
        rw [Nat.succ_mul] at hm
        omega
      · omega
  exact baseVal_inj htklen.symm hEqVal

private theorem padMax_ne_of_notMem {n : Nat} {hn : 0 < n} {b : Nat} {w u : List (Fin n)}
    (hu : u.length < b) {p : Fin n} (hp : p ∉ w) :
    padMax n hn b (u ++ [p]) ≠ w := by
  intro hEq
  have h1 : (u ++ [p]).length ≤ b := by simp; omega
  have hmem : p ∈ padMax n hn b (u ++ [p]) := by unfold padMax; rw [ite_eq_left h1]; simp
  rw [hEq] at hmem
  exact hp hmem

private theorem dropLast_subset_mem {α : Type u} : ∀ (l : List α) {x : α}, x ∈ l.dropLast → x ∈ l
  | [], _, hx => by simp at hx
  | [_], _, hx => by simp at hx
  | a :: b :: tl, x, hx => by
    rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b tl)] at hx
    rcases List.mem_cons.mp hx with rfl | htl
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem a (dropLast_subset_mem (b :: tl) htl)

private theorem exists_two_outside {n : Nat} (bad : PSet (Fin n)) (h : PSet.card bad + 2 ≤ n) :
    ∃ p₁ p₂ : Fin n, bad p₁ = false ∧ bad p₂ = false ∧ p₁ ≠ p₂ := by
  let avail := (List.finRange n).filter (fun z => !(bad z))
  have hlen : avail.length = n - PSet.card bad := by
    rw [length_filter_eq_countP]
    have hpart := PSet.card_partition (PSet.univ (P := Fin n)) bad
    rw [PSet.card_univ] at hpart
    have hn : FinEnum.card (Fin n) = n := FinEnum.card_fin n
    have h1 : PSet.card (PSet.inter PSet.univ bad) = PSet.card bad :=
      PSet.card_congr fun x => by simp [PSet.inter, PSet.univ]
    have h2 : PSet.card (PSet.sdiff PSet.univ bad) = (List.finRange n).countP (fun z => !(bad z)) :=
      PSet.card_congr fun x => by simp [PSet.sdiff, PSet.univ]
    omega
  have hnd : avail.Nodup := nodup_filter _ (List.nodup_finRange n)
  cases ha : avail with
  | nil => rw [ha] at hlen; simp at hlen; omega
  | cons p₁ tl =>
    cases htl : tl with
    | nil => rw [ha, htl] at hlen; simp at hlen; omega
    | cons p₂ rest =>
      rw [ha, htl] at hnd
      have hp₁m : p₁ ∈ avail := by rw [ha]; simp
      have hp₂m : p₂ ∈ avail := by rw [ha, htl]; simp
      simp only [avail, List.mem_filter, Bool.not_eq_true'] at hp₁m hp₂m
      have hne : p₁ ≠ p₂ := fun he => (List.nodup_cons.mp hnd).1 (by simp [he])
      exact ⟨p₁, p₂, hp₁m.2, hp₂m.2, hne⟩

private theorem exists_one_outside {n : Nat} (bad : PSet (Fin n)) (h : PSet.card bad + 1 ≤ n) :
    ∃ p : Fin n, bad p = false := by
  have hpart := PSet.card_partition (PSet.univ (P := Fin n)) bad
  rw [PSet.card_univ] at hpart
  have hn : FinEnum.card (Fin n) = n := FinEnum.card_fin n
  have h1 : PSet.card (PSet.inter PSet.univ bad) = PSet.card bad :=
    PSet.card_congr fun x => by simp [PSet.inter, PSet.univ]
  have hpos : 0 < PSet.card (PSet.sdiff PSet.univ bad) := by omega
  obtain ⟨p, _, hp⟩ := exists_of_countP_pos (List.finRange n) _ hpos
  simp only [PSet.sdiff, PSet.univ, Bool.true_and, Bool.not_eq_true'] at hp
  exact ⟨p, hp⟩

/-- Core Theorem A on `Fin n` for `b ≥ 1`, `m ≥ 2`, `d ≥ 1`, `2b + 4 ≤ n < 2m + 2d + b`. -/
private theorem not_solvesBA_b_add_two_fin {V : Type v} {n m d b : Nat}
    (p₀ : Fin n) (hb : 1 ≤ b) (hm : 2 ≤ m) (hd : 1 ≤ d)
    (hlo : 2 * b + 4 ≤ n) (hhi : n < 2 * m + 2 * d + b)
    {v₀ v₁ : V} (hne : v₀ ≠ v₁) (F : Algorithm (Fin n) V (b + 2)) :
    ¬ SolvesBA p₀ m d b (b + 2) F := by
  intro hsol
  have hn0 : 0 < n := by omega
  let τ : Nat → Scenario (Fin n) V := fun x u =>
    if baseVal (padMax n hn0 b u) < x then v₀ else v₁
  let Bset : Nat → PSet (Fin n) := fun x =>
    if x = 0 ∨ n ^ b ≤ x then PSet.empty
    else PSet.insert p₀ (PSet.ofList (baseDigits n hn0 b x).dropLast)
  have hBcard : ∀ x, PSet.card (Bset x) ≤ b := by
    intro x
    dsimp only [Bset]
    split
    · simp [PSet.card_empty]
    · have h1 := PSet.card_insert_le p₀ (PSet.ofList (baseDigits n hn0 b x).dropLast)
      have h2 := PSet.card_ofList_le (baseDigits n hn0 b x).dropLast
      have h3 : (baseDigits n hn0 b x).dropLast.length = b - 1 := by
        rw [List.length_dropLast, baseDigits_length]
      omega
  have hτ_admiss : ∀ x, IsScenarioWith p₀ m d b (b + 2) (Bset x) PSet.empty (τ x) := by
    intro x
    refine ⟨PSet.disjoint_empty_right _, hBcard x, by simp [PSet.card_empty], ?_,
      fun _ h => by simp [PSet.empty] at h⟩
    intro u _ hxB _ q
    by_cases hx0 : x = 0
    · simp [τ, hx0]
    · by_cases hxtop : n ^ b ≤ x
      · have hlt1 : baseVal (padMax n hn0 b (u ++ [q])) < x := by
          have := baseVal_lt (padMax n hn0 b (u ++ [q])); rw [padMax_length] at this; omega
        have hlt2 : baseVal (padMax n hn0 b u) < x := by
          have := baseVal_lt (padMax n hn0 b u); rw [padMax_length] at this; omega
        simp [τ, hlt1, hlt2]
      · by_cases hub : u.length < b
        · have hle := baseVal_padMax_le (hn := hn0) hub q
          by_cases hlt1 : baseVal (padMax n hn0 b u) < x
          · have hlt2 : baseVal (padMax n hn0 b (u ++ [q])) < x := Nat.lt_of_le_of_lt hle hlt1
            simp [τ, hlt1, hlt2]
          · by_cases hlt2 : baseVal (padMax n hn0 b (u ++ [q])) < x
            · exfalso
              have hge : x ≤ baseVal (padMax n hn0 b u) := by omega
              have hu_eq := take_eq_of_baseVal_between (by omega) hub q hlt2 hge
              have hBdef : Bset x = PSet.insert p₀ (PSet.ofList (baseDigits n hn0 b x).dropLast) := by
                simp [Bset, hx0, show ¬ (n ^ b ≤ x) by omega]
              rw [hBdef] at hxB
              cases u with
              | nil => simp [PSet.insert] at hxB
              | cons a tl =>
                have hne_l : a :: tl ≠ [] := List.cons_ne_nil a tl
                have hlast_eq : lastProc p₀ (a :: tl) = (a :: tl).getLast hne_l :=
                  lastProc_eq_getLast p₀ hne_l
                have hmem_take : (a :: tl).getLast hne_l ∈
                    (baseDigits n hn0 b x).take (a :: tl).length := by
                  rw [← hu_eq]; exact List.getLast_mem hne_l
                have hsub_drop : (a :: tl).getLast hne_l ∈ (baseDigits n hn0 b x).dropLast := by
                  rw [List.dropLast_eq_take, baseDigits_length]
                  have hle' : (a :: tl).length ≤ b - 1 := by omega
                  have hsplit : (baseDigits n hn0 b x).take (b - 1) =
                      (baseDigits n hn0 b x).take (a :: tl).length ++
                      ((baseDigits n hn0 b x).drop (a :: tl).length).take
                        (b - 1 - (a :: tl).length) := by
                    rw [← List.take_add, Nat.add_sub_cancel' hle']
                  rw [hsplit]; exact List.mem_append_left _ hmem_take
                rw [hlast_eq] at hxB
                simp [PSet.insert, PSet.ofList, hsub_drop] at hxB
            · simp [τ, hlt1, hlt2]
        · have hge : b ≤ u.length := by omega
          simp [τ, padMax_append_of_le hge q]
  -- Induction along 0 ≤ x ≤ n ^ b.
  have hchain : ∀ x ≤ n ^ b, ∀ p : Fin n, Bset x p = false → F p (viewOf (τ x) (b + 2) p) = v₁ := by
    intro x hxle
    induction x with
    | zero =>
      intro p _
      have hτ0 : τ 0 = fun _ => v₁ := by funext u; simp [τ]
      have hB0 : Bset 0 = PSet.empty := by simp [Bset]
      have hval := hsol.validity (τ 0) PSet.empty PSet.empty (hB0 ▸ hτ_admiss 0) rfl p rfl
      simpa [hτ0] using hval
    | succ x ih =>
      have hxlt : x < n ^ b := by omega
      have hih := ih (Nat.le_of_lt hxlt)
      let w := baseDigits n hn0 b x
      have hwlen : w.length = b := baseDigits_length n hn0 b x
      have hwval : baseVal w = x := baseVal_baseDigits n hn0 b x hxlt
      let r_star : Fin n := lastProc p₀ w
      let B_w : PSet (Fin n) := PSet.insert p₀ (PSet.ofList w.dropLast)
      let B_all : PSet (Fin n) := PSet.insert p₀ (PSet.ofList w)
      let w' := if x + 1 < n ^ b then baseDigits n hn0 b (x + 1) else []
      have hw'len : w'.length ≤ b := by
        dsimp only [w']; split
        · rw [baseDigits_length]; exact Nat.le_refl _
        · simp
      have hBw_card : PSet.card B_w ≤ b := by
        dsimp only [B_w]
        have h1 := PSet.card_insert_le p₀ (PSet.ofList w.dropLast)
        have h2 := PSet.card_ofList_le w.dropLast
        have h3 : w.dropLast.length = b - 1 := by rw [List.length_dropLast, hwlen]
        omega
      have hBset_sub_Bw : ∀ z, Bset x z = true → B_w z = true := fun z hz => by
        dsimp only [Bset] at hz
        split at hz
        · simp [PSet.empty] at hz
        · exact hz
      have hBw_sub_Ball : ∀ z, B_w z = true → B_all z = true := fun z hz => by
        simp only [B_w, B_all, PSet.insert, PSet.ofList, Bool.or_eq_true, decide_eq_true_eq] at hz ⊢
        rcases hz with rfl | hd'
        · exact Or.inl rfl
        · exact Or.inr (dropLast_subset_mem w hd')
      have hτx_w : τ x w = v₁ := by simp [τ, padMax_eq_self hwlen, hwval]
      -- Pick p₂* outside B_all ∪ w' for matching τ(x+1).
      have hex_p2 : ∃ p₂ : Fin n, B_all p₂ = false ∧ p₂ ∉ w' ∧ Bset (x + 1) p₂ = false := by
        let bad := PSet.union B_all (PSet.ofList w')
        have hbad : PSet.card bad + 1 ≤ n := by
          dsimp only [bad, B_all]
          have h1 := PSet.card_union_le (PSet.insert p₀ (PSet.ofList w)) (PSet.ofList w')
          have h2 := PSet.card_insert_le p₀ (PSet.ofList w)
          have h3 := PSet.card_ofList_le w
          have h4 := PSet.card_ofList_le w'
          omega
        obtain ⟨p₂, hp₂⟩ := exists_one_outside bad hbad
        have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hp₂
        have hp₂nw' : p₂ ∉ w' := by simpa [PSet.ofList] using h2
        have hp₂nBnext : Bset (x + 1) p₂ = false := by
          dsimp only [Bset]
          split
          · rfl
          · rename_i hnc
            have hlt' : x + 1 < n ^ b := by omega
            have hw'eq : w' = baseDigits n hn0 b (x + 1) := by simp [w', hlt']
            have hp₂np₀ : p₂ ≠ p₀ := fun he => by subst he; simp [B_all, PSet.insert] at h1
            have hp₂nd : p₂ ∉ (baseDigits n hn0 b (x + 1)).dropLast := fun hm =>
              hp₂nw' (hw'eq ▸ dropLast_subset_mem _ hm)
            simp [PSet.insert, PSet.ofList, hp₂np₀, hp₂nd]
        exact ⟨p₂, h1, hp₂nw', hp₂nBnext⟩
      obtain ⟨p₂star, hp₂_not_Ball, _, hp₂_not_Bsucc⟩ := hex_p2
      have hp₂_not_w : p₂star ∉ w := fun hm => by
        have : B_all p₂star = true := by simp [B_all, PSet.insert, PSet.ofList, hm]
        rw [hp₂_not_Ball] at this; cases this
      have hp₂_not_Bw : B_w p₂star = false := by
        cases h : B_w p₂star
        · rfl
        · exfalso; have := hBw_sub_Ball p₂star h; rw [hp₂_not_Ball] at this; cases this
      -- Helper: tau(x) and tau(x+1) agree at u ++ [p] for any p ∉ w when |u| < b or (|u|=b ∧ u≠w) or (|u|=b+1 ∧ ¬prefix w).
      have hτ_diff_ne : ∀ (u : List (Fin n)) (p : Fin n),
          padMax n hn0 b (u ++ [p]) ≠ w → τ x (u ++ [p]) = τ (x + 1) (u ++ [p]) := by
        intro u p hne_pad
        have hval_ne : baseVal (padMax n hn0 b (u ++ [p])) ≠ x := fun he =>
          hne_pad (baseVal_inj ((padMax_length n hn0 b _).trans hwlen.symm) (he.trans hwval.symm))
        dsimp only [τ]
        have hiff : baseVal (padMax n hn0 b (u ++ [p])) < x ↔
            baseVal (padMax n hn0 b (u ++ [p])) < x + 1 := by omega
        simp [hiff]
      -- Helper: γ(S) flips w ++ [q] and w ++ [q, r] for q ∈ S to v₀.
      let γ : List (Fin n) → Scenario (Fin n) V := fun S u =>
        if (∃ q ∈ S, u = w ++ [q]) ∨ (∃ q ∈ S, ∃ r : Fin n, u = w ++ [q, r]) then v₀ else τ x u
      have hγ_nil : γ [] = τ x := by funext u; simp [γ]
      have hγ_val_len_lt : ∀ S u, u.length ≤ b → γ S u = τ x u := by
        intro S u hu
        dsimp only [γ]
        split
        · rename_i hc
          exfalso
          rcases hc with ⟨q, _, rfl⟩ | ⟨q, _, r, rfl⟩ <;> simp [hwlen] at hu <;> omega
        · rfl
      have hγ_val_b1 : ∀ S q, γ S (w ++ [q]) = if q ∈ S then v₀ else v₁ := by
        intro S q
        dsimp only [γ]
        by_cases hq : q ∈ S
        · rw [ite_eq_left (Or.inl ⟨q, hq, rfl⟩), ite_eq_left hq]
        · rw [ite_eq_right, ite_eq_right hq]
          · simp [τ, padMax_append_of_le (Nat.le_of_eq hwlen.symm), padMax_eq_self hwlen, hwval]
          · rintro (⟨q', hq', he⟩ | ⟨q', _, r, he⟩)
            · have : [q] = [q'] := List.append_cancel_left he
              cases this; exact hq hq'
            · have := congrArg List.length he; simp [hwlen] at this
      have hγ_val_b2 : ∀ S q r, γ S (w ++ [q, r]) = if q ∈ S then v₀ else v₁ := by
        intro S q r
        dsimp only [γ]
        by_cases hq : q ∈ S
        · rw [ite_eq_left (Or.inr ⟨q, hq, r, rfl⟩), ite_eq_left hq]
        · rw [ite_eq_right, ite_eq_right hq]
          · have hpad : padMax n hn0 b (w ++ [q, r]) = w := by
              have h1 : w ++ [q, r] = (w ++ [q]) ++ [r] := by simp
              rw [h1, padMax_append_of_le (by simp [hwlen]),
                padMax_append_of_le (Nat.le_of_eq hwlen.symm), padMax_eq_self hwlen]
            simp [τ, hpad, hwval]
          · rintro (⟨q', _, he⟩ | ⟨q', hq', r', he⟩)
            · have := congrArg List.length he; simp [hwlen] at this
            · have : [q, r] = [q', r'] := List.append_cancel_left he
              cases this; exact hq hq'
      have hγ_val_other_b1 : ∀ S u q, u.length = b → u ≠ w → γ S (u ++ [q]) = τ x (u ++ [q]) := by
        intro S u q hul hne_w
        dsimp only [γ]
        rw [ite_eq_right]
        rintro (⟨q', _, he⟩ | ⟨q', _, r', he⟩)
        · exact hne_w ((List.append_inj he (by simp [hul, hwlen])).1)
        · have := congrArg List.length he; simp [hul, hwlen] at this
      have hγ_val_other_b2 : ∀ S u q r, u.length = b → u ≠ w → γ S (u ++ [q, r]) = τ x (u ++ [q, r]) := by
        intro S u q r hul hne_w
        dsimp only [γ]
        rw [ite_eq_right]
        rintro (⟨q', _, he⟩ | ⟨q', _, r', he⟩)
        · have := congrArg List.length he; simp [hul, hwlen] at this
        · have h1 : (u ++ [q]) ++ [r] = (w ++ [q']) ++ [r'] := by simpa [List.append_assoc] using he
          have h2 : u ++ [q] = w ++ [q'] := (List.append_inj h1 (by simp [hul, hwlen])).1
          exact hne_w ((List.append_inj h2 (by simp [hul, hwlen])).1)
      have hγ_rel_b1 : ∀ S u r, u.length = b + 1 → γ S (u ++ [r]) = γ S u := by
        intro S u r hul
        have hsplit : ∃ u' q, u = u' ++ [q] ∧ u'.length = b := by
          have hne_u : u ≠ [] := fun he => by rw [he] at hul; simp at hul
          refine ⟨u.dropLast, u.getLast hne_u, (dropLast_append_getLast hne_u).symm, ?_⟩
          rw [List.length_dropLast, hul]; omega
        obtain ⟨u', q, rfl, hu'⟩ := hsplit
        have hassoc : (u' ++ [q]) ++ [r] = u' ++ [q, r] := by simp
        rw [hassoc]
        by_cases huw : u' = w
        · subst huw; rw [hγ_val_b2, hγ_val_b1]
        · rw [hγ_val_other_b2 S u' q r hu' huw, hγ_val_other_b1 S u' q hu' huw]
          have h1 : u' ++ [q, r] = (u' ++ [q]) ++ [r] := by simp
          rw [h1]
          dsimp only [τ]
          rw [padMax_append_of_le (by simp [hu'])]
      -- Now split on Subcase 2a (`PSet.card B_all ≤ b`) vs Subcase 2b (`PSet.card B_all = b + 1`).
      by_cases hsub2a : PSet.card B_all ≤ b
      · -- Subcase 2a: B' = B_all contains both B_w and r_star!
        have hγ_adm : ∀ S : List (Fin n), IsScenarioWith p₀ m d b (b + 2) B_all PSet.empty (γ S) := by
          intro S
          refine ⟨PSet.disjoint_empty_right _, hsub2a, by simp [PSet.card_empty], ?_,
            fun _ h => by simp [PSet.empty] at h⟩
          intro u hu hxB _ q
          by_cases hub : u.length < b
          · rw [hγ_val_len_lt S (u ++ [q]) (by simp; omega), hγ_val_len_lt S u (by omega)]
            have hxBset : Bset x (lastProc p₀ u) = false := by
              cases h : Bset x (lastProc p₀ u)
              · rfl
              · exfalso
                have := hBw_sub_Ball _ (hBset_sub_Bw _ h)
                rw [hxB] at this; cases this
            exact (hτ_admiss x).correct_honest u hu hxBset rfl q
          · by_cases hubEq : u.length = b
            · by_cases huw : u = w
              · subst huw
                exfalso
                have hr_mem : r_star ∈ w := by
                  have hne_w : w ≠ [] := fun he => by rw [he] at hwlen; simp at hwlen; omega
                  rw [show r_star = w.getLast hne_w from lastProc_eq_getLast p₀ hne_w]
                  exact List.getLast_mem hne_w
                have : B_all (lastProc p₀ w) = true := by
                  simp [B_all, PSet.insert, PSet.ofList, show lastProc p₀ w = r_star from rfl, hr_mem]
                rw [hxB] at this; cases this
              · rw [hγ_val_other_b1 S u q hubEq huw, hγ_val_len_lt S u (by omega)]
                dsimp only [τ]; rw [padMax_append_of_le (by omega)]
            · have hub1 : u.length = b + 1 := by omega
              exact hγ_rel_b1 S u q hub1
        have hγ_step : ∀ (S : List (Fin n)) (s_star : Fin n),
            (∀ p, B_all p = false → F p (viewOf (γ S) (b + 2) p) = v₁) →
            ∀ p, B_all p = false → F p (viewOf (γ (s_star :: S)) (b + 2) p) = v₁ := by
          intro S s_star hS
          have hex : ∃ p₁ p₂ : Fin n, PSet.insert s_star B_all p₁ = false ∧
              PSet.insert s_star B_all p₂ = false ∧ p₁ ≠ p₂ := by
            refine exists_two_outside (PSet.insert s_star B_all) ?_
            have := PSet.card_insert_le s_star B_all; omega
          obtain ⟨p₁, p₂, hp₁, hp₂, hp₁₂⟩ := hex
          have hp₁_ne : p₁ ≠ s_star := fun he => by subst he; simp [PSet.insert] at hp₁
          have hp₂_ne : p₂ ≠ s_star := fun he => by subst he; simp [PSet.insert] at hp₂
          have hp₁_nB : B_all p₁ = false := (Bool.or_eq_false_iff.mp hp₁).2
          have hp₂_nB : B_all p₂ = false := (Bool.or_eq_false_iff.mp hp₂).2
          let μ : Scenario (Fin n) V := fun u => if u = w ++ [s_star, p₂] then v₀ else γ S u
          let Dμ : PSet (Fin n) := if B_all s_star then PSet.empty else (fun z => decide (z = s_star))
          have hμ_adm : IsScenarioWith p₀ m d b (b + 2) B_all Dμ μ := by
            refine ⟨?_, hsub2a, ?_, ?_, ?_⟩
            · dsimp only [Dμ]; split
              · exact PSet.disjoint_empty_right _
              · rename_i hns; intro z hz; simp only [decide_eq_false_iff_not]
                intro he; subst he; rw [hz] at hns; exact hns rfl
            · dsimp only [Dμ]; split
              · simp [PSet.card_empty]
              · rw [PSet.card_singleton]; omega
            · intro u hu hxB hxD q
              have hu_ne : u ≠ w ++ [s_star, p₂] := fun he => by
                have := congrArg List.length he; simp [hwlen] at this; omega
              by_cases huq : u ++ [q] = w ++ [s_star, p₂]
              · exfalso
                have h1 : u ++ [q] = (w ++ [s_star]) ++ [p₂] := by simpa using huq
                have hu_eq : u = w ++ [s_star] := (List.append_inj h1 (by
                  have := congrArg List.length huq; simp [hwlen] at this ⊢; omega)).1
                subst hu_eq
                simp only [lastProc_append_singleton] at hxB hxD
                dsimp only [Dμ] at hxD
                rw [hxB] at hxD
                simp at hxD
              · simp only [μ, hu_ne, huq, ↓reduceIte]
                exact (hγ_adm S).correct_honest u hu hxB rfl q
            · intro p hpD l hl
              have hp_eq : p = s_star ∧ B_all s_star = false := by
                dsimp only [Dμ] at hpD
                cases hBs : B_all s_star
                · rw [hBs] at hpD
                  simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hpD
                  exact ⟨hpD, rfl⟩
                · rw [hBs] at hpD; simp [PSet.empty] at hpD
              refine ⟨fun z => decide (z = p₂), by rw [PSet.card_singleton]; exact hd,
                fun u hu hlast q hq => ?_⟩
              have hqp₂ : q ≠ p₂ := by simpa using hq
              have hu_ne : u ≠ w ++ [s_star, p₂] := fun he => by
                have := congrArg List.length he; simp [hwlen] at this; omega
              have huq_ne : u ++ [q] ≠ w ++ [s_star, p₂] := fun he => by
                have h1 : u ++ [q] = (w ++ [s_star]) ++ [p₂] := by simpa using he
                have h2 := (List.append_inj h1 (by
                  have := congrArg List.length he; simp [hwlen] at this ⊢; omega)).2
                cases h2; exact hqp₂ rfl
              simp only [μ, hu_ne, huq_ne, ↓reduceIte]
              exact (hγ_adm S).correct_honest u (by omega) (by rw [hlast, hp_eq.1]; exact hp_eq.2) rfl q
          have hv1 : viewOf μ (b + 2) p₁ = viewOf (γ S) (b + 2) p₁ := by
            funext u hu
            have hne_u : u ++ [p₁] ≠ w ++ [s_star, p₂] := fun he => by
              have h1 : u ++ [p₁] = (w ++ [s_star]) ++ [p₂] := by simpa using he
              have h2 := (List.append_inj h1 (by
                have := congrArg List.length he; simp [hwlen] at this ⊢; omega)).2
              cases h2; exact hp₁₂ rfl
            simp [viewOf, μ, hne_u]
          have hv2 : viewOf μ (b + 2) p₂ = viewOf (γ (s_star :: S)) (b + 2) p₂ := by
            funext u hu
            dsimp only [viewOf]
            by_cases hub : u.length < b
            · have hne_u : u ++ [p₂] ≠ w ++ [s_star, p₂] := fun he => by
                have := congrArg List.length he; simp [hwlen] at this; omega
              simp only [μ, hne_u, ↓reduceIte]
              rw [hγ_val_len_lt S _ (by simp; omega), hγ_val_len_lt (s_star :: S) _ (by simp; omega)]
            · by_cases hubEq : u.length = b
              · have hne_u : u ++ [p₂] ≠ w ++ [s_star, p₂] := fun he => by
                  have := congrArg List.length he; simp [hwlen] at this; omega
                simp only [μ, hne_u, ↓reduceIte]
                by_cases huw : u = w
                · subst huw; rw [hγ_val_b1, hγ_val_b1]; simp [hp₂_ne]
                · rw [hγ_val_other_b1 S u p₂ hubEq huw, hγ_val_other_b1 (s_star :: S) u p₂ hubEq huw]
              · have hub1 : u.length = b + 1 := by omega
                have hsplit : ∃ u' q, u = u' ++ [q] ∧ u'.length = b := by
                  have hne_u : u ≠ [] := fun he => by rw [he] at hub1; simp at hub1
                  refine ⟨u.dropLast, u.getLast hne_u, (dropLast_append_getLast hne_u).symm, ?_⟩
                  rw [List.length_dropLast, hub1]; omega
                obtain ⟨u', q, rfl, hu'⟩ := hsplit
                have hassoc : (u' ++ [q]) ++ [p₂] = u' ++ [q, p₂] := by simp
                rw [hassoc]
                by_cases huw : u' = w
                · subst huw
                  by_cases hqs : q = s_star
                  · subst hqs; simp [μ, hγ_val_b2]
                  · have hne_u : w ++ [q, p₂] ≠ w ++ [s_star, p₂] := fun he => by
                      have : [q, p₂] = [s_star, p₂] := List.append_cancel_left he
                      cases this; exact hqs rfl
                    simp only [μ, hne_u, ↓reduceIte]
                    rw [hγ_val_b2, hγ_val_b2]; simp [hqs]
                · have hne_u : u' ++ [q, p₂] ≠ w ++ [s_star, p₂] := fun he => by
                    have h1 : (u' ++ [q]) ++ [p₂] = (w ++ [s_star]) ++ [p₂] := by simpa using he
                    have h2 := (List.append_inj h1 (by simp [hu', hwlen])).1
                    exact huw ((List.append_inj h2 (by simp [hu', hwlen])).1)
                  simp only [μ, hne_u, ↓reduceIte]
                  rw [hγ_val_other_b2 S u' q p₂ hu' huw, hγ_val_other_b2 (s_star :: S) u' q p₂ hu' huw]
          have hs1 : F p₁ (viewOf μ (b + 2) p₁) = v₁ := by rw [hv1]; exact hS p₁ hp₁_nB
          have hs2 : F p₂ (viewOf μ (b + 2) p₂) = v₁ := by
            rw [← hs1]; exact (hsol.agreement μ B_all Dμ hμ_adm p₁ hp₁_nB p₂ hp₂_nB).symm
          have hs3 : F p₂ (viewOf (γ (s_star :: S)) (b + 2) p₂) = v₁ := by rwa [← hv2]
          intro p hp
          rw [← hs3]
          exact hsol.agreement (γ (s_star :: S)) B_all PSet.empty (hγ_adm (s_star :: S)) p hp p₂ hp₂_nB
        have hγ_all : ∀ (S : List (Fin n)) (p : Fin n), B_all p = false →
            F p (viewOf (γ S) (b + 2) p) = v₁ := by
          intro S
          induction S with
          | nil =>
            intro p hp
            rw [hγ_nil]
            have hpBset : Bset x p = false := by
              cases h : Bset x p
              · rfl
              · exfalso; have := hBw_sub_Ball p (hBset_sub_Bw p h); rw [hp] at this; cases this
            exact hih p hpBset
          | cons a tl ihS => exact hγ_step tl a ihS
        have hv_top : viewOf (γ (List.finRange n)) (b + 2) p₂star =
            viewOf (τ (x + 1)) (b + 2) p₂star := by
          funext u hu
          dsimp only [viewOf]
          by_cases hub : u.length < b
          · rw [hγ_val_len_lt _ _ (by simp; omega)]
            exact hτ_diff_ne u p₂star (padMax_ne_of_notMem hub hp₂_not_w)
          · by_cases hubEq : u.length = b
            · by_cases huw : u = w
              · subst huw
                rw [hγ_val_b1, ite_eq_left (List.mem_finRange p₂star)]
                simp [τ, padMax_append_of_le (Nat.le_of_eq hwlen.symm), padMax_eq_self hwlen, hwval]
              · rw [hγ_val_other_b1 _ u p₂star hubEq huw]
                exact hτ_diff_ne u p₂star (by
                  rw [padMax_append_of_le (Nat.le_of_eq hubEq.symm), padMax_eq_self hubEq]; exact huw)
            · have hub1 : u.length = b + 1 := by omega
              have hsplit : ∃ u' q, u = u' ++ [q] ∧ u'.length = b := by
                have hne_u : u ≠ [] := fun he => by rw [he] at hub1; simp at hub1
                refine ⟨u.dropLast, u.getLast hne_u, (dropLast_append_getLast hne_u).symm, ?_⟩
                rw [List.length_dropLast, hub1]; omega
              obtain ⟨u', q, rfl, hu'⟩ := hsplit
              have hassoc : (u' ++ [q]) ++ [p₂star] = u' ++ [q, p₂star] := by simp
              rw [hassoc]
              by_cases huw : u' = w
              · subst huw
                rw [hγ_val_b2, ite_eq_left (List.mem_finRange q)]
                have hpad : padMax n hn0 b (w ++ [q, p₂star]) = w := by
                  have h1 : w ++ [q, p₂star] = (w ++ [q]) ++ [p₂star] := by simp
                  rw [h1, padMax_append_of_le (by simp [hwlen]),
                    padMax_append_of_le (Nat.le_of_eq hwlen.symm), padMax_eq_self hwlen]
                simp [τ, hpad, hwval]
              · rw [hγ_val_other_b2 _ u' q p₂star hu' huw]
                rw [← hassoc]
                exact hτ_diff_ne (u' ++ [q]) p₂star (by
                  rw [padMax_append_of_le (by simp [hu']), padMax_append_of_le (Nat.le_of_eq hu'.symm),
                    padMax_eq_self hu']; exact huw)
        have hp2_v1 : F p₂star (viewOf (τ (x + 1)) (b + 2) p₂star) = v₁ := by
          rw [← hv_top]; exact hγ_all (List.finRange n) p₂star hp₂_not_Ball
        intro p hp
        rw [← hp2_v1]
        exact hsol.agreement (τ (x + 1)) (Bset (x + 1)) PSet.empty (hτ_admiss (x + 1)) p hp p₂star hp₂_not_Bsucc
      · -- Subcase 2b: PSet.card B_all = b + 1, so PSet.card B_w = b and B_w r_star = false!
        have hr_not_Bw : B_w r_star = false := by
          cases h : B_w r_star
          · rfl
          · exfalso
            have heq : ∀ z, B_all z = B_w z := fun z => by
              cases hBwz : B_w z
              · by_cases hzm : z ∈ w
                · have hne_w : w ≠ [] := fun he => by rw [he] at hwlen; simp at hwlen; omega
                  have hsplit := dropLast_append_getLast hne_w
                  rw [← hsplit, List.mem_append, List.mem_singleton] at hzm
                  rcases hzm with hd' | hlast
                  · exfalso; have : B_w z = true := by simp [B_w, PSet.insert, PSet.ofList, hd']
                    rw [hBwz] at this; cases this
                  · exfalso
                    have hreq : z = r_star := hlast.trans (lastProc_eq_getLast p₀ hne_w).symm
                    subst hreq; rw [h] at hBwz; cases hBwz
                · have hzp₀ : z ≠ p₀ := fun he => by subst he; simp [B_w, PSet.insert] at hBwz
                  simp [B_all, PSet.insert, PSet.ofList, hzp₀, hzm]
              · exact hBw_sub_Ball z hBwz
            rw [PSet.card_congr heq] at hsub2a
            exact hsub2a hBw_card
        have hBall_eq : ∀ z, B_all z = PSet.insert r_star B_w z := fun z => by
          by_cases hzr : z = r_star
          · subst hzr
            have hne_w : w ≠ [] := fun he => by rw [he] at hwlen; simp at hwlen; omega
            have hr_mem : r_star ∈ w := by
              rw [show r_star = w.getLast hne_w from lastProc_eq_getLast p₀ hne_w]
              exact List.getLast_mem hne_w
            simp [B_all, PSet.insert, PSet.ofList, hr_mem]
          · simp only [PSet.insert, hzr, decide_false, Bool.false_or]
            cases hBwz : B_w z
            · have hzp₀ : z ≠ p₀ := fun he => by subst he; simp [B_w, PSet.insert] at hBwz
              have hznw : z ∉ w := fun hzm => by
                have hne_w : w ≠ [] := fun he => by rw [he] at hwlen; simp at hwlen; omega
                rw [← dropLast_append_getLast hne_w, List.mem_append, List.mem_singleton] at hzm
                rcases hzm with hd' | hlast
                · have : B_w z = true := by simp [B_w, PSet.insert, PSet.ofList, hd']
                  rw [hBwz] at this; cases this
                · exact hzr (hlast.trans (lastProc_eq_getLast p₀ hne_w).symm)
              simp [B_all, PSet.insert, PSet.ofList, hzp₀, hznw]
            · exact hBw_sub_Ball z hBwz
        have hBall_card : PSet.card B_all = b + 1 := by
          have h1 : PSet.card B_all = PSet.card B_w + 1 := by
            rw [PSet.card_congr hBall_eq, PSet.card_insert_of_false hr_not_Bw]
          omega
        -- Partition R_list = finRange n filtered by ¬ B_all (length n - b - 1) into i₀, j₀, G, H, I, J.
        let R_list := (List.finRange n).filter (fun z => !(B_all z))
        have hRnd : R_list.Nodup := nodup_filter _ (List.nodup_finRange n)
        have hRlen : R_list.length = n - (b + 1) := by
          rw [length_filter_eq_countP]
          have hpart := PSet.card_partition (PSet.univ (P := Fin n)) B_all
          rw [PSet.card_univ] at hpart
          have hn : FinEnum.card (Fin n) = n := FinEnum.card_fin n
          have h1 : PSet.card (PSet.inter PSet.univ B_all) = PSet.card B_all :=
            PSet.card_congr fun z => by simp [PSet.inter, PSet.univ]
          have h2 : PSet.card (PSet.sdiff PSet.univ B_all) =
              (List.finRange n).countP (fun z => !(B_all z)) :=
            PSet.card_congr fun z => by simp [PSet.sdiff, PSet.univ]
          omega
        cases hR : R_list with
        | nil => rw [hR] at hRlen; simp at hRlen; omega
        | cons i₀ tl =>
          cases htl : tl with
          | nil => rw [hR, htl] at hRlen; simp at hRlen; omega
          | cons j₀ rest =>
            rw [hR, htl] at hRnd hRlen
            have hRmem : ∀ z : Fin n, z ∈ i₀ :: j₀ :: rest ↔ B_all z = false := fun z => by
              have : z ∈ R_list ↔ B_all z = false := by simp [R_list]
              rw [← htl, ← hR]; exact this
            have hi₀_nBall : B_all i₀ = false := (hRmem i₀).mp (by simp)
            have hj₀_nBall : B_all j₀ = false := (hRmem j₀).mp (by simp)
            have hij : i₀ ≠ j₀ := fun h => (List.nodup_cons.mp hRnd).1 (by simp [h])
            have hi₀_nr : i₀ ∉ rest := fun h => (List.nodup_cons.mp hRnd).1 (by simp [h])
            have hj₀_nr : j₀ ∉ rest := (List.nodup_cons.mp (List.nodup_cons.mp hRnd).2).1
            have hnd_rest : rest.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hRnd).2).2
            let s₁ := rest.take (m - 1); let r₁ := rest.drop (m - 1)
            let s₂ := r₁.take (m - 1); let r₂ := r₁.drop (m - 1)
            let s₃ := r₂.take (d - 1); let s₄ := r₂.drop (d - 1)
            have hcat : rest = s₁ ++ (s₂ ++ (s₃ ++ s₄)) := by
              simp only [s₁, r₁, s₂, r₂, s₃, s₄, List.take_append_drop]
            have hnd1 : (s₁ ++ (s₂ ++ (s₃ ++ s₄))).Nodup := hcat ▸ hnd_rest
            have hnd2 : (s₂ ++ (s₃ ++ s₄)).Nodup := (List.nodup_append.mp hnd1).2.1
            have hnd3 : (s₃ ++ s₄).Nodup := (List.nodup_append.mp hnd2).2.1
            have hi_nr : i₀ ∉ s₁ ∧ i₀ ∉ s₂ ∧ i₀ ∉ s₃ ∧ i₀ ∉ s₄ := by
              have : i₀ ∉ s₁ ++ (s₂ ++ (s₃ ++ s₄)) := hcat ▸ hi₀_nr
              simp only [List.mem_append, not_or] at this; exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
            have hj_nr : j₀ ∉ s₁ ∧ j₀ ∉ s₂ ∧ j₀ ∉ s₃ ∧ j₀ ∉ s₄ := by
              have : j₀ ∉ s₁ ++ (s₂ ++ (s₃ ++ s₄)) := hcat ▸ hj₀_nr
              simp only [List.mem_append, not_or] at this; exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
            let I_list := i₀ :: s₃
            let J_list := j₀ :: s₄
            let G : PSet (Fin n) := PSet.ofList s₁
            let H : PSet (Fin n) := PSet.ofList s₂
            let I : PSet (Fin n) := PSet.ofList I_list
            let J : PSet (Fin n) := PSet.ofList J_list
            have hIlen : I_list.length ≤ d := by
              have : s₃.length ≤ d - 1 := List.length_take_le _ _; simp [I_list]; omega
            have hJlen : J_list.length ≤ d := by
              have h3 : s₄.length = rest.length - ((m - 1) + (m - 1) + (d - 1)) := by
                simp only [s₄, r₂, r₁, List.length_drop]; omega
              simp only [List.length_cons] at hRlen
              simp [J_list]; omega
            have hGcard : PSet.card G ≤ m - 1 :=
              Nat.le_trans (PSet.card_ofList_le s₁) (List.length_take_le _ _)
            have hHcard : PSet.card H ≤ m - 1 :=
              Nat.le_trans (PSet.card_ofList_le s₂) (List.length_take_le _ _)
            have hIcard : PSet.card I ≤ d := Nat.le_trans (PSet.card_ofList_le I_list) hIlen
            have hJcard : PSet.card J ≤ d := Nat.le_trans (PSet.card_ofList_le J_list) hJlen
            have hBall_disj_R : ∀ z, z ∈ s₁ ∨ z ∈ s₂ ∨ z ∈ I_list ∨ z ∈ J_list → B_all z = false := by
              intro z hz
              apply (hRmem z).mp
              rcases hz with h1 | h2 | h3 | h4
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by rw [hcat]; simp [h1]))
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by rw [hcat]; simp [h2]))
              · rcases List.mem_cons.mp h3 with rfl | h3'
                · simp
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by rw [hcat]; simp [h3']))
              · rcases List.mem_cons.mp h4 with rfl | h4'
                · simp
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by rw [hcat]; simp [h4']))
            have hdisj_Bw_G : PSet.Disjoint B_w G := fun z hBw => by
              simp only [G, PSet.ofList, decide_eq_false_iff_not]
              intro h1; have := hBall_disj_R z (Or.inl h1)
              have h2 := hBw_sub_Ball z hBw; rw [h2] at this; cases this
            have hdisj_Bw_H : PSet.Disjoint B_w H := fun z hBw => by
              simp only [H, PSet.ofList, decide_eq_false_iff_not]
              intro h2; have := hBall_disj_R z (Or.inr (Or.inl h2))
              have h3 := hBw_sub_Ball z hBw; rw [h3] at this; cases this
            have hdisj_GH : PSet.Disjoint G H := fun z hG => by
              simp only [G, PSet.ofList, decide_eq_true_eq] at hG
              simp only [H, PSet.ofList, decide_eq_false_iff_not]
              intro hH; exact nodup_append_disj hnd1 z hG (by simp [hH])
            have hdisj_GI : PSet.Disjoint G I := fun z hG => by
              simp only [G, PSet.ofList, decide_eq_true_eq] at hG
              simp only [I, I_list, PSet.ofList, List.mem_cons, decide_eq_false_iff_not, not_or]
              exact ⟨fun h => hi_nr.1 (h ▸ hG), fun h3 => nodup_append_disj hnd1 z hG (by simp [h3])⟩
            have hdisj_GJ : PSet.Disjoint G J := fun z hG => by
              simp only [G, PSet.ofList, decide_eq_true_eq] at hG
              simp only [J, J_list, PSet.ofList, List.mem_cons, decide_eq_false_iff_not, not_or]
              exact ⟨fun h => hj_nr.1 (h ▸ hG), fun h4 => nodup_append_disj hnd1 z hG (by simp [h4])⟩
            have hdisj_HI : PSet.Disjoint H I := fun z hH => by
              simp only [H, PSet.ofList, decide_eq_true_eq] at hH
              simp only [I, I_list, PSet.ofList, List.mem_cons, decide_eq_false_iff_not, not_or]
              exact ⟨fun h => hi_nr.2.1 (h ▸ hH), fun h3 => nodup_append_disj hnd2 z hH (by simp [h3])⟩
            have hdisj_HJ : PSet.Disjoint H J := fun z hH => by
              simp only [H, PSet.ofList, decide_eq_true_eq] at hH
              simp only [J, J_list, PSet.ofList, List.mem_cons, decide_eq_false_iff_not, not_or]
              exact ⟨fun h => hj_nr.2.1 (h ▸ hH), fun h4 => nodup_append_disj hnd2 z hH (by simp [h4])⟩
            have hdisj_IJ : PSet.Disjoint I J := fun z hI => by
              simp only [I, I_list, PSet.ofList, List.mem_cons, decide_eq_true_eq] at hI
              simp only [J, J_list, PSet.ofList, List.mem_cons, decide_eq_false_iff_not, not_or]
              rcases hI with rfl | h3
              · exact ⟨hij, hi_nr.2.2.2⟩
              · exact ⟨fun h => hj_nr.2.2.1 (h ▸ h3), fun h4 => nodup_append_disj hnd3 z h3 h4⟩
            have hcover : ∀ z : Fin n, B_all z = true ∨ G z = true ∨ H z = true ∨ I z = true ∨ J z = true := fun z => by
              cases hBa : B_all z
              · have hzm := (hRmem z).mpr hBa
                rcases List.mem_cons.mp hzm with rfl | hz2
                · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [I, I_list, PSet.ofList]))))
                · rcases List.mem_cons.mp hz2 with rfl | hzr
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (by simp [J, J_list, PSet.ofList]))))
                  · rw [hcat] at hzr; simp only [List.mem_append] at hzr
                    rcases hzr with h1 | h2 | h3 | h4
                    · exact Or.inr (Or.inl (by simp [G, PSet.ofList, h1]))
                    · exact Or.inr (Or.inr (Or.inl (by simp [H, PSet.ofList, h2])))
                    · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [I, I_list, PSet.ofList, h3]))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (by simp [J, J_list, PSet.ofList, h4]))))
              · exact Or.inl rfl
            -- Chain 1: γ(S) for S ⊆ I_list (|S| ≤ d) is admissible with (B_w, {r_star}).
            have hγ_adm1 : ∀ S : List (Fin n), S.length ≤ d →
                IsScenarioWith p₀ m d b (b + 2) B_w (fun z => decide (z = r_star)) (γ S) := by
              intro S hSlen
              refine ⟨(fun z hz => by
                simp only [decide_eq_false_iff_not]
                intro he; subst he; rw [hz] at hr_not_Bw; cases hr_not_Bw),
                hBw_card, (by rw [PSet.card_singleton]; omega), ?_, ?_⟩
              · intro u hu hxB hxD q
                by_cases hub : u.length < b
                · rw [hγ_val_len_lt S (u ++ [q]) (by simp; omega), hγ_val_len_lt S u (by omega)]
                  have hxBset : Bset x (lastProc p₀ u) = false := by
                    cases h : Bset x (lastProc p₀ u)
                    · rfl
                    · exfalso; have := hBset_sub_Bw _ h; rw [hxB] at this; cases this
                  exact (hτ_admiss x).correct_honest u hu hxBset rfl q
                · by_cases hubEq : u.length = b
                  · by_cases huw : u = w
                    · subst huw; simp [r_star] at hxD
                    · rw [hγ_val_other_b1 S u q hubEq huw, hγ_val_len_lt S u (by omega)]
                      dsimp only [τ]; rw [padMax_append_of_le (by omega)]
                  · exact hγ_rel_b1 S u q (by omega)
              · intro p hpD l hl
                have hpr : p = r_star := of_decide_eq_true hpD
                subst hpr
                by_cases hlb : l = b
                · refine ⟨PSet.ofList S, Nat.le_trans (PSet.card_ofList_le S) hSlen, fun u hu _ q hq => ?_⟩
                  have hqnS : q ∉ S := by simpa [PSet.ofList] using hq
                  by_cases huw : u = w
                  · subst huw; rw [hγ_val_b1, ite_eq_right hqnS, hγ_val_len_lt S w (by omega), hτx_w]
                  · rw [hγ_val_other_b1 S u q (hu.trans hlb) huw, hγ_val_len_lt S u (by omega)]
                    dsimp only [τ]; rw [padMax_append_of_le (by omega)]
                · refine ⟨PSet.empty, by simp [PSet.card_empty], fun u hu hlast q _ => ?_⟩
                  by_cases hub : u.length < b
                  · rw [hγ_val_len_lt S (u ++ [q]) (by simp; omega), hγ_val_len_lt S u (by omega)]
                    have hBset_r : Bset x (lastProc p₀ u) = false := by
                      cases h : Bset x (lastProc p₀ u)
                      · rfl
                      · exfalso; have := hBset_sub_Bw _ h; rw [hlast, hr_not_Bw] at this; cases this
                    exact (hτ_admiss x).correct_honest u (by omega) hBset_r rfl q
                  · exact hγ_rel_b1 S u q (by omega)
            have hγ_chain1 : ∀ S : List (Fin n), S.length ≤ d → (∀ q ∈ S, B_all q = false) →
                ∀ p : Fin n, B_w p = false → F p (viewOf (γ S) (b + 2) p) = v₁ := by
              intro S
              induction S with
              | nil =>
                intro _ _ p hp
                rw [hγ_nil]
                have hpBset : Bset x p = false := by
                  cases h : Bset x p
                  · rfl
                  · exfalso; have := hBset_sub_Bw p h; rw [hp] at this; cases this
                exact hih p hpBset
              | cons s_star tl ihS =>
                intro hlen hsub
                have htl := ihS (by simp at hlen; omega) (fun q hq => hsub q (List.mem_cons_of_mem _ hq))
                have hs_nBall : B_all s_star = false := hsub s_star (List.mem_cons_self ..)
                have hs_nBw : B_w s_star = false := by
                  cases h : B_w s_star
                  · rfl
                  · exfalso; have := hBw_sub_Ball _ h; rw [hs_nBall] at this; cases this
                have hs_ner : s_star ≠ r_star := fun he => by
                  subst he; have := hBall_eq r_star; simp [PSet.insert, hs_nBall] at this
                have hex : ∃ p₁ p₂ : Fin n, PSet.insert s_star B_all p₁ = false ∧
                    PSet.insert s_star B_all p₂ = false ∧ p₁ ≠ p₂ := by
                  refine exists_two_outside (PSet.insert s_star B_all) ?_
                  have := PSet.card_insert_le s_star B_all; omega
                obtain ⟨p₁, p₂, hp₁, hp₂, hp₁₂⟩ := hex
                have hp₁_ne : p₁ ≠ s_star := fun he => by subst he; simp [PSet.insert] at hp₁
                have hp₂_ne : p₂ ≠ s_star := fun he => by subst he; simp [PSet.insert] at hp₂
                have hp₁_nBall : B_all p₁ = false := (Bool.or_eq_false_iff.mp hp₁).2
                have hp₂_nBall : B_all p₂ = false := (Bool.or_eq_false_iff.mp hp₂).2
                have hp₁_nBw : B_w p₁ = false := by
                  cases h : B_w p₁
                  · rfl
                  · exfalso; have := hBw_sub_Ball _ h; rw [hp₁_nBall] at this; cases this
                have hp₂_nBw : B_w p₂ = false := by
                  cases h : B_w p₂
                  · rfl
                  · exfalso; have := hBw_sub_Ball _ h; rw [hp₂_nBall] at this; cases this
                let μ : Scenario (Fin n) V := fun u => if u = w ++ [s_star, p₂] then v₀ else γ tl u
                let Dμ : PSet (Fin n) := PSet.insert s_star (fun z => decide (z = r_star))
                have hμ_adm : IsScenarioWith p₀ m d b (b + 2) B_w Dμ μ := by
                  refine ⟨?_, hBw_card, ?_, ?_, ?_⟩
                  · intro z hz
                    simp only [Dμ, PSet.insert, Bool.or_eq_false_iff, decide_eq_false_iff_not]
                    exact ⟨(fun he => by subst he; rw [hz] at hs_nBw; cases hs_nBw),
                      (fun he => by subst he; rw [hz] at hr_not_Bw; cases hr_not_Bw)⟩
                  · dsimp only [Dμ]
                    have h1 := PSet.card_insert_le s_star (fun z => decide (z = r_star))
                    rw [PSet.card_singleton] at h1; omega
                  · intro u hu hxB hxD q
                    have hu_ne : u ≠ w ++ [s_star, p₂] := fun he => by
                      have := congrArg List.length he; simp [hwlen] at this; omega
                    by_cases huq : u ++ [q] = w ++ [s_star, p₂]
                    · exfalso
                      have h1 : u ++ [q] = (w ++ [s_star]) ++ [p₂] := by simpa using huq
                      have hu_eq : u = w ++ [s_star] := (List.append_inj h1 (by
                        have := congrArg List.length huq; simp [hwlen] at this ⊢; omega)).1
                      subst hu_eq; simp [Dμ, PSet.insert] at hxD
                    · simp only [μ, hu_ne, huq, ↓reduceIte]
                      have hnr : decide (lastProc p₀ u = r_star) = false :=
                        (Bool.or_eq_false_iff.mp hxD).2
                      exact (hγ_adm1 tl (by simp at hlen; omega)).correct_honest u hu hxB hnr q
                  · intro p hpD l hl
                    simp only [Dμ, PSet.insert, Bool.or_eq_true, decide_eq_true_eq] at hpD
                    rcases hpD with hps | hpr
                    · -- p = s_star
                      subst p
                      refine ⟨fun z => decide (z = p₂), by rw [PSet.card_singleton]; exact hd,
                        fun u hu hlast q hq => ?_⟩
                      have hqp₂ : q ≠ p₂ := by simpa using hq
                      have hu_ne : u ≠ w ++ [s_star, p₂] := fun he => by
                        have := congrArg List.length he; simp [hwlen] at this; omega
                      have huq_ne : u ++ [q] ≠ w ++ [s_star, p₂] := fun he => by
                        have h1 : u ++ [q] = (w ++ [s_star]) ++ [p₂] := by simpa using he
                        have h2 := (List.append_inj h1 (by
                          have := congrArg List.length he; simp [hwlen] at this ⊢; omega)).2
                        cases h2; exact hqp₂ rfl
                      simp only [μ, hu_ne, huq_ne, ↓reduceIte]
                      exact (hγ_adm1 tl (by simp at hlen; omega)).correct_honest u (by omega)
                        (by rwa [hlast]) (by simp [hlast, hs_ner]) q
                    · -- p = r_star
                      subst p
                      obtain ⟨T, hT, hrel⟩ := (hγ_adm1 tl (by simp at hlen; omega)).partial_honest
                        r_star (by simp) l hl
                      refine ⟨T, hT, fun u hu hlast q hq => ?_⟩
                      have hu_ne : u ≠ w ++ [s_star, p₂] := fun he => by
                        have := congrArg List.length he; simp [hwlen] at this; omega
                      have huq_ne : u ++ [q] ≠ w ++ [s_star, p₂] := fun he => by
                        have h1 : u ++ [q] = (w ++ [s_star]) ++ [p₂] := by simpa using he
                        have hu_eq : u = w ++ [s_star] := (List.append_inj h1 (by
                          have := congrArg List.length he; simp [hwlen] at this ⊢; omega)).1
                        subst hu_eq; simp at hlast; exact hs_ner hlast
                      simp only [μ, hu_ne, huq_ne, ↓reduceIte]
                      exact hrel u hu hlast q hq
                have hv1 : viewOf μ (b + 2) p₁ = viewOf (γ tl) (b + 2) p₁ := by
                  funext u hu
                  have hne_u : u ++ [p₁] ≠ w ++ [s_star, p₂] := fun he => by
                    have h1 : u ++ [p₁] = (w ++ [s_star]) ++ [p₂] := by simpa using he
                    have h2 := (List.append_inj h1 (by
                      have := congrArg List.length he; simp [hwlen] at this ⊢; omega)).2
                    cases h2; exact hp₁₂ rfl
                  simp [viewOf, μ, hne_u]
                have hv2 : viewOf μ (b + 2) p₂ = viewOf (γ (s_star :: tl)) (b + 2) p₂ := by
                  funext u hu
                  dsimp only [viewOf]
                  by_cases hub : u.length < b
                  · have hne_u : u ++ [p₂] ≠ w ++ [s_star, p₂] := fun he => by
                      have := congrArg List.length he; simp [hwlen] at this; omega
                    simp only [μ, hne_u, ↓reduceIte]
                    rw [hγ_val_len_lt tl _ (by simp; omega), hγ_val_len_lt (s_star :: tl) _ (by simp; omega)]
                  · by_cases hubEq : u.length = b
                    · have hne_u : u ++ [p₂] ≠ w ++ [s_star, p₂] := fun he => by
                        have := congrArg List.length he; simp [hwlen] at this; omega
                      simp only [μ, hne_u, ↓reduceIte]
                      by_cases huw : u = w
                      · subst huw; rw [hγ_val_b1, hγ_val_b1]; simp [hp₂_ne]
                      · rw [hγ_val_other_b1 tl u p₂ hubEq huw, hγ_val_other_b1 (s_star :: tl) u p₂ hubEq huw]
                    · have hub1 : u.length = b + 1 := by omega
                      have hsplit : ∃ u' q, u = u' ++ [q] ∧ u'.length = b := by
                        have hne_u : u ≠ [] := fun he => by rw [he] at hub1; simp at hub1
                        refine ⟨u.dropLast, u.getLast hne_u, (dropLast_append_getLast hne_u).symm, ?_⟩
                        rw [List.length_dropLast, hub1]; omega
                      obtain ⟨u', q, rfl, hu'⟩ := hsplit
                      have hassoc : (u' ++ [q]) ++ [p₂] = u' ++ [q, p₂] := by simp
                      rw [hassoc]
                      by_cases huw : u' = w
                      · subst huw
                        by_cases hqs : q = s_star
                        · subst hqs; simp [μ, hγ_val_b2]
                        · have hne_u : w ++ [q, p₂] ≠ w ++ [s_star, p₂] := fun he => by
                            have : [q, p₂] = [s_star, p₂] := List.append_cancel_left he
                            cases this; exact hqs rfl
                          simp only [μ, hne_u, ↓reduceIte]
                          rw [hγ_val_b2, hγ_val_b2]; simp [hqs]
                      · have hne_u : u' ++ [q, p₂] ≠ w ++ [s_star, p₂] := fun he => by
                          have h1 : (u' ++ [q]) ++ [p₂] = (w ++ [s_star]) ++ [p₂] := by simpa using he
                          have h2 := (List.append_inj h1 (by simp [hu', hwlen])).1
                          exact huw ((List.append_inj h2 (by simp [hu', hwlen])).1)
                        simp only [μ, hne_u, ↓reduceIte]
                        rw [hγ_val_other_b2 tl u' q p₂ hu' huw, hγ_val_other_b2 (s_star :: tl) u' q p₂ hu' huw]
                have hs1 : F p₁ (viewOf μ (b + 2) p₁) = v₁ := by rw [hv1]; exact htl p₁ hp₁_nBw
                have hs2 : F p₂ (viewOf μ (b + 2) p₂) = v₁ := by
                  rw [← hs1]; exact (hsol.agreement μ B_w Dμ hμ_adm p₁ hp₁_nBw p₂ hp₂_nBw).symm
                have hs3 : F p₂ (viewOf (γ (s_star :: tl)) (b + 2) p₂) = v₁ := by rwa [← hv2]
                intro p hp
                rw [← hs3]
                exact hsol.agreement (γ (s_star :: tl)) B_w (fun z => decide (z = r_star))
                  (hγ_adm1 (s_star :: tl) hlen) p hp p₂ hp₂_nBw
            have hγI_v1 : ∀ p, B_w p = false → F p (viewOf (γ I_list) (b + 2) p) = v₁ :=
              hγ_chain1 I_list hIlen (fun q hq => hBall_disj_R q (Or.inr (Or.inr (Or.inl hq))))
            -- Chain 2: γ'(S) for S ⊆ J_list (|S| ≤ d).
            let γ' : List (Fin n) → Scenario (Fin n) V := fun S u =>
              if u = w then v₀
              else if (∃ q ∈ S, u = w ++ [q]) ∨ (∃ q ∈ S, ∃ r : Fin n, u = w ++ [q, r]) then v₁
              else if (∃ q : Fin n, u = w ++ [q]) ∨ (∃ q r : Fin n, u = w ++ [q, r]) then v₀
              else τ x u
            have hγ'_lt : ∀ S u, u.length < b → γ' S u = τ x u := by
              intro S u hu; dsimp only [γ']
              rw [ite_eq_right (fun he => by subst he; omega), ite_eq_right, ite_eq_right]
              · rintro (⟨q, rfl⟩ | ⟨q, r, rfl⟩) <;> simp [hwlen] at hu <;> omega
              · rintro (⟨q, _, rfl⟩ | ⟨q, _, r, rfl⟩) <;> simp [hwlen] at hu <;> omega
            have hγ'_eq_w : ∀ S, γ' S w = v₀ := fun S => by simp [γ']
            have hγ'_other_b : ∀ S u, u.length = b → u ≠ w → γ' S u = τ x u := by
              intro S u hul hne_w; dsimp only [γ']
              rw [ite_eq_right hne_w, ite_eq_right, ite_eq_right]
              · rintro (⟨q, rfl⟩ | ⟨q, r, rfl⟩) <;> simp [hwlen] at hul <;> omega
              · rintro (⟨q, _, rfl⟩ | ⟨q, _, r, rfl⟩) <;> simp [hwlen] at hul <;> omega
            have hγ'_b1 : ∀ S q, γ' S (w ++ [q]) = if q ∈ S then v₁ else v₀ := by
              intro S q; dsimp only [γ']
              have hne1 : w ++ [q] ≠ w := fun he => by have := congrArg List.length he; simp at this
              rw [ite_eq_right hne1]
              by_cases hq : q ∈ S
              · rw [ite_eq_left (Or.inl ⟨q, hq, rfl⟩), ite_eq_left hq]
              · rw [ite_eq_right, ite_eq_left (Or.inl ⟨q, rfl⟩), ite_eq_right hq]
                rintro (⟨q', hq', he⟩ | ⟨q', _, r, he⟩)
                · have : [q] = [q'] := List.append_cancel_left he; cases this; exact hq hq'
                · have := congrArg List.length he; simp [hwlen] at this
            have hγ'_b2 : ∀ S q r, γ' S (w ++ [q, r]) = if q ∈ S then v₁ else v₀ := by
              intro S q r; dsimp only [γ']
              have hne1 : w ++ [q, r] ≠ w := fun he => by have := congrArg List.length he; simp at this
              rw [ite_eq_right hne1]
              by_cases hq : q ∈ S
              · rw [ite_eq_left (Or.inr ⟨q, hq, r, rfl⟩), ite_eq_left hq]
              · rw [ite_eq_right, ite_eq_left (Or.inr ⟨q, r, rfl⟩), ite_eq_right hq]
                rintro (⟨q', _, he⟩ | ⟨q', hq', r', he⟩)
                · have := congrArg List.length he; simp [hwlen] at this
                · have : [q, r] = [q', r'] := List.append_cancel_left he; cases this; exact hq hq'
            have hγ'_other_b1 : ∀ S u q, u.length = b → u ≠ w → γ' S (u ++ [q]) = τ x (u ++ [q]) := by
              intro S u q hul hne_w; dsimp only [γ']
              have hne1 : u ++ [q] ≠ w := fun he => by have := congrArg List.length he; simp [hul, hwlen] at this
              rw [ite_eq_right hne1, ite_eq_right, ite_eq_right]
              · rintro (⟨q', he⟩ | ⟨q', r', he⟩)
                · exact hne_w ((List.append_inj he (by simp [hul, hwlen])).1)
                · have := congrArg List.length he; simp [hul, hwlen] at this
              · rintro (⟨q', _, he⟩ | ⟨q', _, r', he⟩)
                · exact hne_w ((List.append_inj he (by simp [hul, hwlen])).1)
                · have := congrArg List.length he; simp [hul, hwlen] at this
            have hγ'_other_b2 : ∀ S u q r, u.length = b → u ≠ w → γ' S (u ++ [q, r]) = τ x (u ++ [q, r]) := by
              intro S u q r hul hne_w; dsimp only [γ']
              have hne1 : u ++ [q, r] ≠ w := fun he => by have := congrArg List.length he; simp [hul, hwlen] at this
              rw [ite_eq_right hne1, ite_eq_right, ite_eq_right]
              · rintro (⟨q', he⟩ | ⟨q', r', he⟩)
                · have := congrArg List.length he; simp [hul, hwlen] at this
                · have h1 : (u ++ [q]) ++ [r] = (w ++ [q']) ++ [r'] := by simpa using he
                  exact hne_w ((List.append_inj (List.append_inj h1 (by simp [hul, hwlen])).1 (by simp [hul, hwlen])).1)
              · rintro (⟨q', _, he⟩ | ⟨q', _, r', he⟩)
                · have := congrArg List.length he; simp [hul, hwlen] at this
                · have h1 : (u ++ [q]) ++ [r] = (w ++ [q']) ++ [r'] := by simpa using he
                  exact hne_w ((List.append_inj (List.append_inj h1 (by simp [hul, hwlen])).1 (by simp [hul, hwlen])).1)
            have hγ'_rel_b1 : ∀ S u r, u.length = b + 1 → γ' S (u ++ [r]) = γ' S u := by
              intro S u r hul
              have hsplit : ∃ u' q, u = u' ++ [q] ∧ u'.length = b := by
                have hne_u : u ≠ [] := fun he => by rw [he] at hul; simp at hul
                refine ⟨u.dropLast, u.getLast hne_u, (dropLast_append_getLast hne_u).symm, ?_⟩
                rw [List.length_dropLast, hul]; omega
              obtain ⟨u', q, rfl, hu'⟩ := hsplit
              have hassoc : (u' ++ [q]) ++ [r] = u' ++ [q, r] := by simp
              rw [hassoc]
              by_cases huw : u' = w
              · subst huw; rw [hγ'_b2, hγ'_b1]
              · rw [hγ'_other_b2 S u' q r hu' huw, hγ'_other_b1 S u' q hu' huw]
                have h1 : u' ++ [q, r] = (u' ++ [q]) ++ [r] := by simp
                rw [h1]; dsimp only [τ]; rw [padMax_append_of_le (by simp [hu'])]
            have hγ'_adm : ∀ S : List (Fin n), S.length ≤ d →
                IsScenarioWith p₀ m d b (b + 2) B_w (fun z => decide (z = r_star)) (γ' S) := by
              intro S hSlen
              refine ⟨(fun z hz => by
                simp only [decide_eq_false_iff_not]; intro he; subst he; rw [hz] at hr_not_Bw; cases hr_not_Bw),
                hBw_card, (by rw [PSet.card_singleton]; omega), ?_, ?_⟩
              · intro u hu hxB hxD q
                by_cases hub : u.length < b
                · rw [hγ'_lt S u hub]
                  by_cases huq_w : u ++ [q] = w
                  · exfalso
                    have hne_w : w ≠ [] := fun he => by rw [he] at hwlen; simp at hwlen; omega
                    have hu_dl : u = w.dropLast := by
                      have h1 : u ++ [q] = w.dropLast ++ [w.getLast hne_w] :=
                        huq_w.trans (dropLast_append_getLast hne_w).symm
                      exact (List.append_inj h1 (by
                        have := congrArg List.length huq_w; rw [List.length_dropLast]; simp at this ⊢; omega)).1
                    subst hu_dl
                    cases hdl : w.dropLast with
                    | nil => rw [hdl] at hxB; simp [B_w, PSet.insert] at hxB
                    | cons a tl =>
                      have hne_dl : a :: tl ≠ [] := List.cons_ne_nil a tl
                      have hmem_dl : lastProc p₀ (a :: tl) ∈ w.dropLast := by
                        rw [lastProc_eq_getLast p₀ hne_dl, hdl]; exact List.getLast_mem hne_dl
                      rw [hdl] at hxB
                      have : B_w (lastProc p₀ (a :: tl)) = true := by
                        simp only [B_w, PSet.insert, PSet.ofList, Bool.or_eq_true, decide_eq_true_eq]
                        exact Or.inr hmem_dl
                      rw [hxB] at this; cases this
                  · have hlen_uq : (u ++ [q]).length ≤ b := by simp; omega
                    by_cases heqb : (u ++ [q]).length = b
                    · rw [hγ'_other_b S (u ++ [q]) heqb huq_w]
                      have hxBset : Bset x (lastProc p₀ u) = false := by
                        cases h : Bset x (lastProc p₀ u); · rfl
                        · exfalso; have := hBset_sub_Bw _ h; rw [hxB] at this; cases this
                      exact (hτ_admiss x).correct_honest u hu hxBset rfl q
                    · rw [hγ'_lt S (u ++ [q]) (by omega)]
                      have hxBset : Bset x (lastProc p₀ u) = false := by
                        cases h : Bset x (lastProc p₀ u); · rfl
                        · exfalso; have := hBset_sub_Bw _ h; rw [hxB] at this; cases this
                      exact (hτ_admiss x).correct_honest u hu hxBset rfl q
                · by_cases hubEq : u.length = b
                  · by_cases huw : u = w
                    · subst huw; simp [r_star] at hxD
                    · rw [hγ'_other_b1 S u q hubEq huw, hγ'_other_b S u hubEq huw]
                      dsimp only [τ]; rw [padMax_append_of_le (by omega)]
                  · exact hγ'_rel_b1 S u q (by omega)
              · intro p hpD l hl
                have hpr : p = r_star := of_decide_eq_true hpD
                subst hpr
                by_cases hlb : l = b
                · refine ⟨PSet.ofList S, Nat.le_trans (PSet.card_ofList_le S) hSlen, fun u hu _ q hq => ?_⟩
                  have hqnS : q ∉ S := by simpa [PSet.ofList] using hq
                  by_cases huw : u = w
                  · subst huw; rw [hγ'_b1, ite_eq_right hqnS, hγ'_eq_w]
                  · rw [hγ'_other_b1 S u q (hu.trans hlb) huw, hγ'_other_b S u (hu.trans hlb) huw]
                    dsimp only [τ]; rw [padMax_append_of_le (by omega)]
                · refine ⟨PSet.empty, by simp [PSet.card_empty], fun u hu hlast q _ => ?_⟩
                  by_cases hub : u.length < b
                  · rw [hγ'_lt S u hub]
                    have huq_w : u ++ [q] ≠ w := fun he => by
                      have hne_w : w ≠ [] := fun he' => by rw [he'] at hwlen; simp at hwlen; omega
                      have hu_dl : u = w.dropLast := by
                        have h1 : u ++ [q] = w.dropLast ++ [w.getLast hne_w] :=
                          he.trans (dropLast_append_getLast hne_w).symm
                        exact (List.append_inj h1 (by
                          have := congrArg List.length he; rw [List.length_dropLast]; simp at this ⊢; omega)).1
                      subst hu_dl
                      cases hdl : w.dropLast with
                      | nil =>
                        rw [hdl] at hlast; simp only [lastProc_nil] at hlast
                        rw [← hlast] at hr_not_Bw; simp [B_w, PSet.insert] at hr_not_Bw
                      | cons a tl =>
                        have hne_dl : a :: tl ≠ [] := List.cons_ne_nil a tl
                        have hmem_dl : lastProc p₀ (a :: tl) ∈ w.dropLast := by
                          rw [lastProc_eq_getLast p₀ hne_dl, hdl]; exact List.getLast_mem hne_dl
                        rw [hdl] at hlast; rw [hlast] at hmem_dl
                        have : B_w r_star = true := by simp [B_w, PSet.insert, PSet.ofList, hmem_dl]
                        rw [hr_not_Bw] at this; cases this
                    have hBset_r : Bset x (lastProc p₀ u) = false := by
                      cases h : Bset x (lastProc p₀ u); · rfl
                      · exfalso; have := hBset_sub_Bw _ h; rw [hlast, hr_not_Bw] at this; cases this
                    by_cases heqb : (u ++ [q]).length = b
                    · rw [hγ'_other_b S (u ++ [q]) heqb huq_w]
                      exact (hτ_admiss x).correct_honest u (by omega) hBset_r rfl q
                    · rw [hγ'_lt S (u ++ [q]) (by simp at heqb ⊢; omega)]
                      exact (hτ_admiss x).correct_honest u (by omega) hBset_r rfl q
                  · exact hγ'_rel_b1 S u q (by omega)
            -- View of γ' [] matches τ(x + 1) at p₂star!
            let v₂ := F p₂star (viewOf (τ (x + 1)) (b + 2) p₂star)
            have hview_g'0 : viewOf (γ' []) (b + 2) p₂star = viewOf (τ (x + 1)) (b + 2) p₂star := by
              funext u hu
              dsimp only [viewOf]
              by_cases hub : u.length < b
              · have hne_w : u ++ [p₂star] ≠ w := fun he => hp₂_not_w (he ▸ by simp)
                by_cases heqb : (u ++ [p₂star]).length = b
                · rw [hγ'_other_b [] _ heqb hne_w]
                  exact hτ_diff_ne u p₂star (padMax_ne_of_notMem hub hp₂_not_w)
                · rw [hγ'_lt [] _ (by simp at heqb ⊢; omega)]
                  exact hτ_diff_ne u p₂star (padMax_ne_of_notMem hub hp₂_not_w)
              · by_cases hubEq : u.length = b
                · by_cases huw : u = w
                  · subst huw; rw [hγ'_b1]; simp [τ, padMax_append_of_le (Nat.le_of_eq hwlen.symm),
                      padMax_eq_self hwlen, hwval]
                  · rw [hγ'_other_b1 [] u p₂star hubEq huw]
                    exact hτ_diff_ne u p₂star (by
                      rw [padMax_append_of_le (Nat.le_of_eq hubEq.symm), padMax_eq_self hubEq]; exact huw)
                · have hub1 : u.length = b + 1 := by omega
                  have hsplit : ∃ u' q, u = u' ++ [q] ∧ u'.length = b := by
                    have hne_u : u ≠ [] := fun he => by rw [he] at hub1; simp at hub1
                    refine ⟨u.dropLast, u.getLast hne_u, (dropLast_append_getLast hne_u).symm, ?_⟩
                    rw [List.length_dropLast, hub1]; omega
                  obtain ⟨u', q, rfl, hu'⟩ := hsplit
                  have hassoc : (u' ++ [q]) ++ [p₂star] = u' ++ [q, p₂star] := by simp
                  rw [hassoc]
                  by_cases huw : u' = w
                  · subst huw; rw [hγ'_b2]
                    have hpad : padMax n hn0 b (w ++ [q, p₂star]) = w := by
                      have h1 : w ++ [q, p₂star] = (w ++ [q]) ++ [p₂star] := by simp
                      rw [h1, padMax_append_of_le (by simp [hwlen]),
                        padMax_append_of_le (Nat.le_of_eq hwlen.symm), padMax_eq_self hwlen]
                    simp [τ, hpad, hwval]
                  · rw [hγ'_other_b2 [] u' q p₂star hu' huw, ← hassoc]
                    exact hτ_diff_ne (u' ++ [q]) p₂star (by
                      rw [padMax_append_of_le (by simp [hu']), padMax_append_of_le (Nat.le_of_eq hu'.symm),
                        padMax_eq_self hu']; exact huw)
            have hγ'_chain2 : ∀ S : List (Fin n), S.length ≤ d → (∀ q ∈ S, B_all q = false) →
                ∀ p : Fin n, B_w p = false → F p (viewOf (γ' S) (b + 2) p) = v₂ := by
              intro S
              induction S with
              | nil =>
                intro _ _ p hp
                have hbase : F p₂star (viewOf (γ' []) (b + 2) p₂star) = v₂ := by rw [hview_g'0]
                rw [← hbase]
                exact hsol.agreement (γ' []) B_w (fun z => decide (z = r_star))
                  (hγ'_adm [] (Nat.zero_le _)) p hp p₂star hp₂_not_Bw
              | cons s_star tl ihS =>
                intro hlen hsub
                have htl := ihS (by simp at hlen; omega) (fun q hq => hsub q (List.mem_cons_of_mem _ hq))
                have hs_nBall : B_all s_star = false := hsub s_star (List.mem_cons_self ..)
                have hs_nBw : B_w s_star = false := by
                  cases h : B_w s_star
                  · rfl
                  · exfalso; have := hBw_sub_Ball _ h; rw [hs_nBall] at this; cases this
                have hs_ner : s_star ≠ r_star := fun he => by
                  subst he; have := hBall_eq r_star; simp [PSet.insert, hs_nBall] at this
                have hex : ∃ p₁ p₂ : Fin n, PSet.insert s_star B_all p₁ = false ∧
                    PSet.insert s_star B_all p₂ = false ∧ p₁ ≠ p₂ := by
                  refine exists_two_outside (PSet.insert s_star B_all) ?_
                  have := PSet.card_insert_le s_star B_all; omega
                obtain ⟨p₁, p₂, hp₁, hp₂, hp₁₂⟩ := hex
                have hp₂_ne : p₂ ≠ s_star := fun he => by subst he; simp [PSet.insert] at hp₂
                have hp₁_nBall : B_all p₁ = false := (Bool.or_eq_false_iff.mp hp₁).2
                have hp₂_nBall : B_all p₂ = false := (Bool.or_eq_false_iff.mp hp₂).2
                have hp₁_nBw : B_w p₁ = false := by
                  cases h : B_w p₁
                  · rfl
                  · exfalso; have := hBw_sub_Ball _ h; rw [hp₁_nBall] at this; cases this
                have hp₂_nBw : B_w p₂ = false := by
                  cases h : B_w p₂
                  · rfl
                  · exfalso; have := hBw_sub_Ball _ h; rw [hp₂_nBall] at this; cases this
                let μ : Scenario (Fin n) V := fun u => if u = w ++ [s_star, p₂] then v₁ else γ' tl u
                let Dμ : PSet (Fin n) := PSet.insert s_star (fun z => decide (z = r_star))
                have hμ_adm : IsScenarioWith p₀ m d b (b + 2) B_w Dμ μ := by
                  refine ⟨?_, hBw_card, ?_, ?_, ?_⟩
                  · intro z hz
                    simp only [Dμ, PSet.insert, Bool.or_eq_false_iff, decide_eq_false_iff_not]
                    exact ⟨(fun he => by subst he; rw [hz] at hs_nBw; cases hs_nBw),
                      (fun he => by subst he; rw [hz] at hr_not_Bw; cases hr_not_Bw)⟩
                  · dsimp only [Dμ]
                    have h1 := PSet.card_insert_le s_star (fun z => decide (z = r_star))
                    rw [PSet.card_singleton] at h1; omega
                  · intro u hu hxB hxD q
                    have hu_ne : u ≠ w ++ [s_star, p₂] := fun he => by
                      have := congrArg List.length he; simp [hwlen] at this; omega
                    by_cases huq : u ++ [q] = w ++ [s_star, p₂]
                    · exfalso
                      have h1 : u ++ [q] = (w ++ [s_star]) ++ [p₂] := by simpa using huq
                      have hu_eq : u = w ++ [s_star] := (List.append_inj h1 (by
                        have := congrArg List.length huq; simp [hwlen] at this ⊢; omega)).1
                      subst hu_eq; simp [Dμ, PSet.insert] at hxD
                    · simp only [μ, hu_ne, huq, ↓reduceIte]
                      exact (hγ'_adm tl (by simp at hlen; omega)).correct_honest u hu hxB
                        (Bool.or_eq_false_iff.mp hxD).2 q
                  · intro p hpD l hl
                    simp only [Dμ, PSet.insert, Bool.or_eq_true, decide_eq_true_eq] at hpD
                    rcases hpD with hps | hpr
                    · subst p
                      refine ⟨fun z => decide (z = p₂), by rw [PSet.card_singleton]; exact hd,
                        fun u hu hlast q hq => ?_⟩
                      have hqp₂ : q ≠ p₂ := by simpa using hq
                      have hu_ne : u ≠ w ++ [s_star, p₂] := fun he => by
                        have := congrArg List.length he; simp [hwlen] at this; omega
                      have huq_ne : u ++ [q] ≠ w ++ [s_star, p₂] := fun he => by
                        have h1 : u ++ [q] = (w ++ [s_star]) ++ [p₂] := by simpa using he
                        have h2 := (List.append_inj h1 (by
                          have := congrArg List.length he; simp [hwlen] at this ⊢; omega)).2
                        cases h2; exact hqp₂ rfl
                      simp only [μ, hu_ne, huq_ne, ↓reduceIte]
                      exact (hγ'_adm tl (by simp at hlen; omega)).correct_honest u (by omega)
                        (by rwa [hlast]) (by simp [hlast, hs_ner]) q
                    · subst p
                      obtain ⟨T, hT, hrel⟩ := (hγ'_adm tl (by simp at hlen; omega)).partial_honest
                        r_star (by simp) l hl
                      refine ⟨T, hT, fun u hu hlast q hq => ?_⟩
                      have hu_ne : u ≠ w ++ [s_star, p₂] := fun he => by
                        have := congrArg List.length he; simp [hwlen] at this; omega
                      have huq_ne : u ++ [q] ≠ w ++ [s_star, p₂] := fun he => by
                        have h1 : u ++ [q] = (w ++ [s_star]) ++ [p₂] := by simpa using he
                        have hu_eq : u = w ++ [s_star] := (List.append_inj h1 (by
                          have := congrArg List.length he; simp [hwlen] at this ⊢; omega)).1
                        subst hu_eq; simp at hlast; exact hs_ner hlast
                      simp only [μ, hu_ne, huq_ne, ↓reduceIte]
                      exact hrel u hu hlast q hq
                have hv1 : viewOf μ (b + 2) p₁ = viewOf (γ' tl) (b + 2) p₁ := by
                  funext u hu
                  have hne_u : u ++ [p₁] ≠ w ++ [s_star, p₂] := fun he => by
                    have h1 : u ++ [p₁] = (w ++ [s_star]) ++ [p₂] := by simpa using he
                    have h2 := (List.append_inj h1 (by
                      have := congrArg List.length he; simp [hwlen] at this ⊢; omega)).2
                    cases h2; exact hp₁₂ rfl
                  simp [viewOf, μ, hne_u]
                have hv2 : viewOf μ (b + 2) p₂ = viewOf (γ' (s_star :: tl)) (b + 2) p₂ := by
                  funext u hu
                  dsimp only [viewOf]
                  by_cases hub : u.length < b
                  · have hne_u : u ++ [p₂] ≠ w ++ [s_star, p₂] := fun he => by
                      have := congrArg List.length he; simp [hwlen] at this; omega
                    simp only [μ, hne_u, ↓reduceIte]
                    have hp2nw : p₂ ∉ w := fun hm => by
                      have : B_all p₂ = true := by simp [B_all, PSet.insert, PSet.ofList, hm]
                      rw [hp₂_nBall] at this; cases this
                    have hne_w' : u ++ [p₂] ≠ w := fun he => hp2nw (he ▸ by simp)
                    by_cases heqb : (u ++ [p₂]).length = b
                    · rw [hγ'_other_b tl _ heqb hne_w', hγ'_other_b (s_star :: tl) _ heqb hne_w']
                    · rw [hγ'_lt tl _ (by simp at heqb ⊢; omega), hγ'_lt (s_star :: tl) _ (by simp at heqb ⊢; omega)]
                  · by_cases hubEq : u.length = b
                    · have hne_u : u ++ [p₂] ≠ w ++ [s_star, p₂] := fun he => by
                        have := congrArg List.length he; simp [hwlen] at this; omega
                      simp only [μ, hne_u, ↓reduceIte]
                      by_cases huw : u = w
                      · subst huw; rw [hγ'_b1, hγ'_b1]; simp [hp₂_ne]
                      · rw [hγ'_other_b1 tl u p₂ hubEq huw, hγ'_other_b1 (s_star :: tl) u p₂ hubEq huw]
                    · have hub1 : u.length = b + 1 := by omega
                      have hsplit : ∃ u' q, u = u' ++ [q] ∧ u'.length = b := by
                        have hne_u : u ≠ [] := fun he => by rw [he] at hub1; simp at hub1
                        refine ⟨u.dropLast, u.getLast hne_u, (dropLast_append_getLast hne_u).symm, ?_⟩
                        rw [List.length_dropLast, hub1]; omega
                      obtain ⟨u', q, rfl, hu'⟩ := hsplit
                      have hassoc : (u' ++ [q]) ++ [p₂] = u' ++ [q, p₂] := by simp
                      rw [hassoc]
                      by_cases huw : u' = w
                      · subst huw
                        by_cases hqs : q = s_star
                        · subst hqs; simp [μ, hγ'_b2]
                        · have hne_u : w ++ [q, p₂] ≠ w ++ [s_star, p₂] := fun he => by
                            have : [q, p₂] = [s_star, p₂] := List.append_cancel_left he
                            cases this; exact hqs rfl
                          simp only [μ, hne_u, ↓reduceIte]
                          rw [hγ'_b2, hγ'_b2]; simp [hqs]
                      · have hne_u : u' ++ [q, p₂] ≠ w ++ [s_star, p₂] := fun he => by
                          have h1 : (u' ++ [q]) ++ [p₂] = (w ++ [s_star]) ++ [p₂] := by simpa using he
                          have h2 := (List.append_inj h1 (by simp [hu', hwlen])).1
                          exact huw ((List.append_inj h2 (by simp [hu', hwlen])).1)
                        simp only [μ, hne_u, ↓reduceIte]
                        rw [hγ'_other_b2 tl u' q p₂ hu' huw, hγ'_other_b2 (s_star :: tl) u' q p₂ hu' huw]
                have hs1 : F p₁ (viewOf μ (b + 2) p₁) = v₂ := by rw [hv1]; exact htl p₁ hp₁_nBw
                have hs2 : F p₂ (viewOf μ (b + 2) p₂) = v₂ := by
                  rw [← hs1]; exact (hsol.agreement μ B_w Dμ hμ_adm p₁ hp₁_nBw p₂ hp₂_nBw).symm
                have hs3 : F p₂ (viewOf (γ' (s_star :: tl)) (b + 2) p₂) = v₂ := by rwa [← hv2]
                intro p hp
                rw [← hs3]
                exact hsol.agreement (γ' (s_star :: tl)) B_w (fun z => decide (z = r_star))
                  (hγ'_adm (s_star :: tl) hlen) p hp p₂ hp₂_nBw
            have hγ'J_v2 : ∀ p, B_w p = false → F p (viewOf (γ' J_list) (b + 2) p) = v₂ :=
              hγ'_chain2 J_list hJlen (fun q hq => hBall_disj_R q (Or.inr (Or.inr (Or.inr hq))))
            -- Final gluing via α and β!
            let α : Scenario (Fin n) V := fun u =>
              if ∃ q r : Fin n, u = w ++ [q, r] ∧ (B_all q || G q) = true ∧ I r = true then v₀
              else γ I_list u
            let β : Scenario (Fin n) V := fun u =>
              if ∃ q r : Fin n, u = w ++ [q, r] ∧ H q = true ∧ I r = true then v₁
              else γ' J_list u
            have hα_adm : IsScenarioWith p₀ m d b (b + 2) B_w (PSet.insert r_star G) α := by
              refine ⟨?_, hBw_card, ?_, ?_, ?_⟩
              · intro z hz
                simp only [PSet.insert, Bool.or_eq_false_iff, decide_eq_false_iff_not]
                exact ⟨(fun he => by subst he; rw [hz] at hr_not_Bw; cases hr_not_Bw), hdisj_Bw_G z hz⟩
              · have := PSet.card_insert_le r_star G; omega
              · intro u hu hxB hxD q
                have hne_u : ¬ ∃ q₁ r₁, u = w ++ [q₁, r₁] ∧ (B_all q₁ || G q₁) = true ∧ I r₁ = true := by
                  rintro ⟨q₁, r₁, rfl, _, _⟩; simp [hwlen] at hu
                have hne_uq : ¬ ∃ q₁ r₁, u ++ [q] = w ++ [q₁, r₁] ∧ (B_all q₁ || G q₁) = true ∧ I r₁ = true := by
                  rintro ⟨q₁, r₁, he, hq1, _⟩
                  have h1 : u ++ [q] = (w ++ [q₁]) ++ [r₁] := by simpa using he
                  have hu_eq : u = w ++ [q₁] := (List.append_inj h1 (by
                    have := congrArg List.length he; simp [hwlen] at this ⊢; omega)).1
                  subst hu_eq
                  simp only [lastProc_append_singleton] at hxB hxD
                  have ⟨hnr, hnG⟩ := Bool.or_eq_false_iff.mp hxD
                  have hq1_nBall : B_all q₁ = false := by rw [hBall_eq]; simp [PSet.insert, hnr, hxB]
                  rw [hq1_nBall, hnG] at hq1; simp at hq1
                simp only [α, hne_u, hne_uq, ↓reduceIte]
                exact (hγ_adm1 I_list hIlen).correct_honest u hu hxB (Bool.or_eq_false_iff.mp hxD).1 q
              · intro p hpD l hl
                refine ⟨I, hIcard, fun u hu hlast q hqI => ?_⟩
                have hne_u : ¬ ∃ q₁ r₁, u = w ++ [q₁, r₁] ∧ (B_all q₁ || G q₁) = true ∧ I r₁ = true := by
                  rintro ⟨q₁, r₁, rfl, _, _⟩; simp [hwlen] at hu; omega
                have hne_uq : ¬ ∃ q₁ r₁, u ++ [q] = w ++ [q₁, r₁] ∧ (B_all q₁ || G q₁) = true ∧ I r₁ = true := by
                  rintro ⟨q₁, r₁, he, _, hr1⟩
                  have h1 : u ++ [q] = (w ++ [q₁]) ++ [r₁] := by simpa using he
                  have h2 := (List.append_inj h1 (by
                    have := congrArg List.length he; simp [hwlen] at this ⊢; omega)).2
                  cases h2; rw [hr1] at hqI; cases hqI
                simp only [α, hne_u, hne_uq, ↓reduceIte]
                simp only [PSet.insert, Bool.or_eq_true, decide_eq_true_eq] at hpD
                rcases hpD with rfl | hpG
                · by_cases hlb : l = b
                  · have hqnI : q ∉ I_list := by simpa [I, PSet.ofList] using hqI
                    by_cases huw : u = w
                    · subst huw; rw [hγ_val_b1, ite_eq_right hqnI, hγ_val_len_lt I_list w (by omega), hτx_w]
                    · rw [hγ_val_other_b1 I_list u q (hu.trans hlb) huw, hγ_val_len_lt I_list u (by omega)]
                      dsimp only [τ]; rw [padMax_append_of_le (by omega)]
                  · obtain ⟨T, _, hrel⟩ := (hγ_adm1 I_list hIlen).partial_honest r_star (by simp) l hl
                    by_cases hub : u.length < b
                    · rw [hγ_val_len_lt I_list (u ++ [q]) (by simp; omega), hγ_val_len_lt I_list u (by omega)]
                      have hBset_r : Bset x (lastProc p₀ u) = false := by
                        cases h : Bset x (lastProc p₀ u); · rfl
                        · exfalso; have := hBset_sub_Bw _ h; rw [hlast, hr_not_Bw] at this; cases this
                      exact (hτ_admiss x).correct_honest u (by omega) hBset_r rfl q
                    · exact hγ_rel_b1 I_list u q (by omega)
                · have hp_nBw : B_w p = false := PSet.disjoint_symm hdisj_Bw_G p hpG
                  have hp_ner : p ≠ r_star := fun he => by
                    subst he
                    have : B_all r_star = true := by rw [hBall_eq]; simp [PSet.insert]
                    have h2 := hBall_disj_R r_star (Or.inl (by simpa [G, PSet.ofList] using hpG))
                    rw [h2] at this; cases this
                  exact (hγ_adm1 I_list hIlen).correct_honest u (by omega)
                    (by rwa [hlast]) (by simp [hlast, hp_ner]) q
            have hβ_adm : IsScenarioWith p₀ m d b (b + 2) B_w (PSet.insert r_star H) β := by
              refine ⟨?_, hBw_card, ?_, ?_, ?_⟩
              · intro z hz
                simp only [PSet.insert, Bool.or_eq_false_iff, decide_eq_false_iff_not]
                exact ⟨(fun he => by subst he; rw [hz] at hr_not_Bw; cases hr_not_Bw), hdisj_Bw_H z hz⟩
              · have := PSet.card_insert_le r_star H; omega
              · intro u hu hxB hxD q
                have hne_u : ¬ ∃ q₁ r₁, u = w ++ [q₁, r₁] ∧ H q₁ = true ∧ I r₁ = true := by
                  rintro ⟨q₁, r₁, rfl, _, _⟩; simp [hwlen] at hu
                have hne_uq : ¬ ∃ q₁ r₁, u ++ [q] = w ++ [q₁, r₁] ∧ H q₁ = true ∧ I r₁ = true := by
                  rintro ⟨q₁, r₁, he, hq1, _⟩
                  have h1 : u ++ [q] = (w ++ [q₁]) ++ [r₁] := by simpa using he
                  have hu_eq : u = w ++ [q₁] := (List.append_inj h1 (by
                    have := congrArg List.length he; simp [hwlen] at this ⊢; omega)).1
                  subst hu_eq
                  simp only [lastProc_append_singleton] at hxD
                  have hnH := (Bool.or_eq_false_iff.mp hxD).2
                  rw [hq1] at hnH; cases hnH
                simp only [β, hne_u, hne_uq, ↓reduceIte]
                exact (hγ'_adm J_list hJlen).correct_honest u hu hxB (Bool.or_eq_false_iff.mp hxD).1 q
              · intro p hpD l hl
                simp only [PSet.insert, Bool.or_eq_true, decide_eq_true_eq] at hpD
                rcases hpD with rfl | hpH
                · obtain ⟨T, hT, hrel⟩ := (hγ'_adm J_list hJlen).partial_honest r_star (by simp) l hl
                  refine ⟨T, hT, fun u hu hlast q hq => ?_⟩
                  have hne_u : ¬ ∃ q₁ r₁, u = w ++ [q₁, r₁] ∧ H q₁ = true ∧ I r₁ = true := by
                    rintro ⟨q₁, r₁, rfl, _, _⟩; simp [hwlen] at hu; omega
                  have hne_uq : ¬ ∃ q₁ r₁, u ++ [q] = w ++ [q₁, r₁] ∧ H q₁ = true ∧ I r₁ = true := by
                    rintro ⟨q₁, r₁, he, hq1, _⟩
                    have h1 : u ++ [q] = (w ++ [q₁]) ++ [r₁] := by simpa using he
                    have hu_eq : u = w ++ [q₁] := (List.append_inj h1 (by
                      have := congrArg List.length he; simp [hwlen] at this ⊢; omega)).1
                    subst hu_eq; simp at hlast; subst hlast
                    have h1' := hBall_disj_R r_star (Or.inr (Or.inl (by simpa [H, PSet.ofList] using hq1)))
                    rw [hBall_eq] at h1'; simp [PSet.insert] at h1'
                  simp only [β, hne_u, hne_uq, ↓reduceIte]
                  exact hrel u hu hlast q hq
                · refine ⟨I, hIcard, fun u hu hlast q hqI => ?_⟩
                  have hne_u : ¬ ∃ q₁ r₁, u = w ++ [q₁, r₁] ∧ H q₁ = true ∧ I r₁ = true := by
                    rintro ⟨q₁, r₁, rfl, _, _⟩; simp [hwlen] at hu; omega
                  have hne_uq : ¬ ∃ q₁ r₁, u ++ [q] = w ++ [q₁, r₁] ∧ H q₁ = true ∧ I r₁ = true := by
                    rintro ⟨q₁, r₁, he, _, hr1⟩
                    have h1 : u ++ [q] = (w ++ [q₁]) ++ [r₁] := by simpa using he
                    have h2 := (List.append_inj h1 (by
                      have := congrArg List.length he; simp [hwlen] at this ⊢; omega)).2
                    cases h2; rw [hr1] at hqI; cases hqI
                  simp only [β, hne_u, hne_uq, ↓reduceIte]
                  have hp_nBw : B_w p = false := PSet.disjoint_symm hdisj_Bw_H p hpH
                  have hp_ner : p ≠ r_star := fun he => by
                    subst he
                    have h1' := hBall_disj_R r_star (Or.inr (Or.inl (by simpa [H, PSet.ofList] using hpH)))
                    rw [hBall_eq] at h1'; simp [PSet.insert] at h1'
                  exact (hγ'_adm J_list hJlen).correct_honest u (by omega)
                    (by rwa [hlast]) (by simp [hlast, hp_ner]) q
            have hi₀_nBw : B_w i₀ = false := by
              cases h : B_w i₀
              · rfl
              · exfalso; have := hBw_sub_Ball _ h; rw [hi₀_nBall] at this; cases this
            have hj₀_nBw : B_w j₀ = false := by
              cases h : B_w j₀
              · rfl
              · exfalso; have := hBw_sub_Ball _ h; rw [hj₀_nBall] at this; cases this
            have hj₀_nI : I j₀ = false := PSet.disjoint_symm hdisj_IJ j₀ (by simp [J, J_list, PSet.ofList])
            have hview_α_j : viewOf α (b + 2) j₀ = viewOf (γ I_list) (b + 2) j₀ := by
              funext u hu
              have hne_uq : ¬ ∃ q₁ r₁, u ++ [j₀] = w ++ [q₁, r₁] ∧ (B_all q₁ || G q₁) = true ∧ I r₁ = true := by
                rintro ⟨q₁, r₁, he, _, hr1⟩
                have h1 : u ++ [j₀] = (w ++ [q₁]) ++ [r₁] := by simpa using he
                have h2 := (List.append_inj h1 (by
                  have := congrArg List.length he; simp [hwlen] at this ⊢; omega)).2
                cases h2; rw [hr1] at hj₀_nI; cases hj₀_nI
              dsimp only [viewOf, α]; rw [ite_eq_right hne_uq]
            have hview_β_j : viewOf β (b + 2) j₀ = viewOf (γ' J_list) (b + 2) j₀ := by
              funext u hu
              have hne_uq : ¬ ∃ q₁ r₁, u ++ [j₀] = w ++ [q₁, r₁] ∧ H q₁ = true ∧ I r₁ = true := by
                rintro ⟨q₁, r₁, he, _, hr1⟩
                have h1 : u ++ [j₀] = (w ++ [q₁]) ++ [r₁] := by simpa using he
                have h2 := (List.append_inj h1 (by
                  have := congrArg List.length he; simp [hwlen] at this ⊢; omega)).2
                cases h2; rw [hr1] at hj₀_nI; cases hj₀_nI
              dsimp only [viewOf, β]; rw [ite_eq_right hne_uq]
            have hi₀_I : I i₀ = true := by simp [I, I_list, PSet.ofList]
            have hi₀_nJ : i₀ ∉ J_list := by
              have := hdisj_IJ i₀ hi₀_I; simpa [J, PSet.ofList] using this
            have hi₀_nw : i₀ ∉ w := fun hm => by
              have : B_all i₀ = true := by simp [B_all, PSet.insert, PSet.ofList, hm]
              rw [hi₀_nBall] at this; cases this
            have hview_αβ : viewOf α (b + 2) i₀ = viewOf β (b + 2) i₀ := by
              funext u hu
              dsimp only [viewOf]
              by_cases hub : u.length < b
              · have hne1 : ¬ ∃ q₁ r₁, u ++ [i₀] = w ++ [q₁, r₁] ∧ (B_all q₁ || G q₁) = true ∧ I r₁ = true := by
                  rintro ⟨q₁, r₁, he, _, _⟩; have := congrArg List.length he; simp [hwlen] at this; omega
                have hne2 : ¬ ∃ q₁ r₁, u ++ [i₀] = w ++ [q₁, r₁] ∧ H q₁ = true ∧ I r₁ = true := by
                  rintro ⟨q₁, r₁, he, _, _⟩; have := congrArg List.length he; simp [hwlen] at this; omega
                simp only [α, β, hne1, hne2, ↓reduceIte]
                rw [hγ_val_len_lt I_list _ (by simp; omega)]
                have hne_w' : u ++ [i₀] ≠ w := fun he => hi₀_nw (he ▸ by simp)
                by_cases heqb : (u ++ [i₀]).length = b
                · rw [hγ'_other_b J_list _ heqb hne_w']
                · rw [hγ'_lt J_list _ (by simp at heqb ⊢; omega)]
              · by_cases hubEq : u.length = b
                · have hne1 : ¬ ∃ q₁ r₁, u ++ [i₀] = w ++ [q₁, r₁] ∧ (B_all q₁ || G q₁) = true ∧ I r₁ = true := by
                    rintro ⟨q₁, r₁, he, _, _⟩; have := congrArg List.length he; simp [hwlen] at this; omega
                  have hne2 : ¬ ∃ q₁ r₁, u ++ [i₀] = w ++ [q₁, r₁] ∧ H q₁ = true ∧ I r₁ = true := by
                    rintro ⟨q₁, r₁, he, _, _⟩; have := congrArg List.length he; simp [hwlen] at this; omega
                  simp only [α, β, hne1, hne2, ↓reduceIte]
                  by_cases huw : u = w
                  · subst huw; rw [hγ_val_b1, hγ'_b1, ite_eq_left (by simp [I_list]), ite_eq_right hi₀_nJ]
                  · rw [hγ_val_other_b1 I_list u i₀ hubEq huw, hγ'_other_b1 J_list u i₀ hubEq huw]
                · have hub1 : u.length = b + 1 := by omega
                  have hsplit : ∃ u' q, u = u' ++ [q] ∧ u'.length = b := by
                    have hne_u : u ≠ [] := fun he => by rw [he] at hub1; simp at hub1
                    refine ⟨u.dropLast, u.getLast hne_u, (dropLast_append_getLast hne_u).symm, ?_⟩
                    rw [List.length_dropLast, hub1]; omega
                  obtain ⟨u', q, rfl, hu'⟩ := hsplit
                  have hassoc : (u' ++ [q]) ++ [i₀] = u' ++ [q, i₀] := by simp
                  rw [hassoc]
                  by_cases huw : u' = w
                  · subst huw
                    have huniq : ∀ q₁ r₁, w ++ [q, i₀] = w ++ [q₁, r₁] → q₁ = q ∧ r₁ = i₀ := by
                      intro q₁ r₁ he
                      have : [q, i₀] = [q₁, r₁] := List.append_cancel_left he
                      cases this; exact ⟨rfl, rfl⟩
                    rcases hcover q with hBa | hG | hH | hI | hJ
                    · have h1 : ∃ q₁ r₁, w ++ [q, i₀] = w ++ [q₁, r₁] ∧ (B_all q₁ || G q₁) = true ∧ I r₁ = true :=
                        ⟨q, i₀, rfl, by simp [hBa], hi₀_I⟩
                      have h2 : ¬ ∃ q₁ r₁, w ++ [q, i₀] = w ++ [q₁, r₁] ∧ H q₁ = true ∧ I r₁ = true := by
                        rintro ⟨q₁, r₁, he, hHq, _⟩
                        obtain ⟨hq1, _⟩ := huniq q₁ r₁ he; rw [hq1] at hHq
                        have := hBall_disj_R q (Or.inr (Or.inl (by simpa [H, PSet.ofList] using hHq)))
                        rw [hBa] at this; cases this
                      have hqnJ : q ∉ J_list := fun hm => by
                        have := hBall_disj_R q (Or.inr (Or.inr (Or.inr hm))); rw [hBa] at this; cases this
                      simp only [α, β, h1, h2, ↓reduceIte]
                      rw [hγ'_b2, ite_eq_right hqnJ]
                    · have h1 : ∃ q₁ r₁, w ++ [q, i₀] = w ++ [q₁, r₁] ∧ (B_all q₁ || G q₁) = true ∧ I r₁ = true :=
                        ⟨q, i₀, rfl, by simp [hG], hi₀_I⟩
                      have h2 : ¬ ∃ q₁ r₁, w ++ [q, i₀] = w ++ [q₁, r₁] ∧ H q₁ = true ∧ I r₁ = true := by
                        rintro ⟨q₁, r₁, he, hHq, _⟩
                        obtain ⟨hq1, _⟩ := huniq q₁ r₁ he; rw [hq1] at hHq
                        have := hdisj_GH q hG; rw [hHq] at this; cases this
                      have hqnJ : q ∉ J_list := by
                        have := hdisj_GJ q hG; simpa [J, PSet.ofList] using this
                      simp only [α, β, h1, h2, ↓reduceIte]
                      rw [hγ'_b2, ite_eq_right hqnJ]
                    · have h1 : ¬ ∃ q₁ r₁, w ++ [q, i₀] = w ++ [q₁, r₁] ∧ (B_all q₁ || G q₁) = true ∧ I r₁ = true := by
                        rintro ⟨q₁, r₁, he, hBG, _⟩
                        obtain ⟨hq1, _⟩ := huniq q₁ r₁ he; rw [hq1] at hBG
                        have hnBa := hBall_disj_R q (Or.inr (Or.inl (by simpa [H, PSet.ofList] using hH)))
                        have hnG := PSet.disjoint_symm hdisj_GH q hH
                        rw [hnBa, hnG] at hBG; simp at hBG
                      have h2 : ∃ q₁ r₁, w ++ [q, i₀] = w ++ [q₁, r₁] ∧ H q₁ = true ∧ I r₁ = true :=
                        ⟨q, i₀, rfl, hH, hi₀_I⟩
                      have hqnI : q ∉ I_list := by
                        have := hdisj_HI q hH; simpa [I, PSet.ofList] using this
                      simp only [α, β, h1, h2, ↓reduceIte]
                      rw [hγ_val_b2, ite_eq_right hqnI]
                    · have h1 : ¬ ∃ q₁ r₁, w ++ [q, i₀] = w ++ [q₁, r₁] ∧ (B_all q₁ || G q₁) = true ∧ I r₁ = true := by
                        rintro ⟨q₁, r₁, he, hBG, _⟩
                        obtain ⟨hq1, _⟩ := huniq q₁ r₁ he; rw [hq1] at hBG
                        have hnBa := hBall_disj_R q (Or.inr (Or.inr (Or.inl (by simpa [I, PSet.ofList] using hI))))
                        have hnG := PSet.disjoint_symm hdisj_GI q hI
                        rw [hnBa, hnG] at hBG; simp at hBG
                      have h2 : ¬ ∃ q₁ r₁, w ++ [q, i₀] = w ++ [q₁, r₁] ∧ H q₁ = true ∧ I r₁ = true := by
                        rintro ⟨q₁, r₁, he, hHq, _⟩
                        obtain ⟨hq1, _⟩ := huniq q₁ r₁ he; rw [hq1] at hHq
                        have := PSet.disjoint_symm hdisj_HI q hI; rw [hHq] at this; cases this
                      have hqI' : q ∈ I_list := by simpa [I, PSet.ofList] using hI
                      have hqnJ : q ∉ J_list := by
                        have := hdisj_IJ q hI; simpa [J, PSet.ofList] using this
                      simp only [α, β, h1, h2, ↓reduceIte]
                      rw [hγ_val_b2, ite_eq_left hqI', hγ'_b2, ite_eq_right hqnJ]
                    · have h1 : ¬ ∃ q₁ r₁, w ++ [q, i₀] = w ++ [q₁, r₁] ∧ (B_all q₁ || G q₁) = true ∧ I r₁ = true := by
                        rintro ⟨q₁, r₁, he, hBG, _⟩
                        obtain ⟨hq1, _⟩ := huniq q₁ r₁ he; rw [hq1] at hBG
                        have hnBa := hBall_disj_R q (Or.inr (Or.inr (Or.inr (by simpa [J, PSet.ofList] using hJ))))
                        have hnG := PSet.disjoint_symm hdisj_GJ q hJ
                        rw [hnBa, hnG] at hBG; simp at hBG
                      have h2 : ¬ ∃ q₁ r₁, w ++ [q, i₀] = w ++ [q₁, r₁] ∧ H q₁ = true ∧ I r₁ = true := by
                        rintro ⟨q₁, r₁, he, hHq, _⟩
                        obtain ⟨hq1, _⟩ := huniq q₁ r₁ he; rw [hq1] at hHq
                        have := PSet.disjoint_symm hdisj_HJ q hJ; rw [hHq] at this; cases this
                      have hqnI : q ∉ I_list := by
                        have := PSet.disjoint_symm hdisj_IJ q hJ; simpa [I, PSet.ofList] using this
                      have hqJ' : q ∈ J_list := by simpa [J, PSet.ofList] using hJ
                      simp only [α, β, h1, h2, ↓reduceIte]
                      rw [hγ_val_b2, ite_eq_right hqnI, hγ'_b2, ite_eq_left hqJ']
                  · have hne1 : ¬ ∃ q₁ r₁, u' ++ [q, i₀] = w ++ [q₁, r₁] ∧ (B_all q₁ || G q₁) = true ∧ I r₁ = true := by
                      rintro ⟨q₁, r₁, he, _, _⟩
                      have h1 : (u' ++ [q]) ++ [i₀] = (w ++ [q₁]) ++ [r₁] := by simpa using he
                      exact huw ((List.append_inj (List.append_inj h1 (by simp [hu', hwlen])).1 (by simp [hu', hwlen])).1)
                    have hne2 : ¬ ∃ q₁ r₁, u' ++ [q, i₀] = w ++ [q₁, r₁] ∧ H q₁ = true ∧ I r₁ = true := by
                      rintro ⟨q₁, r₁, he, _, _⟩
                      have h1 : (u' ++ [q]) ++ [i₀] = (w ++ [q₁]) ++ [r₁] := by simpa using he
                      exact huw ((List.append_inj (List.append_inj h1 (by simp [hu', hwlen])).1 (by simp [hu', hwlen])).1)
                    simp only [α, β, hne1, hne2, ↓reduceIte]
                    rw [hγ_val_other_b2 I_list u' q i₀ hu' huw, hγ'_other_b2 J_list u' q i₀ hu' huw]
            have hα_i : F i₀ (viewOf α (b + 2) i₀) = v₁ := by
              have h1 : F j₀ (viewOf α (b + 2) j₀) = v₁ := by rw [hview_α_j]; exact hγI_v1 j₀ hj₀_nBw
              rw [← h1]
              exact hsol.agreement α B_w (PSet.insert r_star G) hα_adm i₀ hi₀_nBw j₀ hj₀_nBw
            have hβ_i : F i₀ (viewOf β (b + 2) i₀) = v₂ := by
              have h1 : F j₀ (viewOf β (b + 2) j₀) = v₂ := by rw [hview_β_j]; exact hγ'J_v2 j₀ hj₀_nBw
              rw [← h1]
              exact hsol.agreement β B_w (PSet.insert r_star H) hβ_adm i₀ hi₀_nBw j₀ hj₀_nBw
            have hv2_eq_v1 : v₂ = v₁ := by rw [← hβ_i, ← hview_αβ, hα_i]
            intro p hp
            rw [← hv2_eq_v1]
            exact hsol.agreement (τ (x + 1)) (Bset (x + 1)) PSet.empty (hτ_admiss (x + 1)) p hp p₂star hp₂_not_Bsucc
  -- Evaluate at x = n ^ b where τ (n ^ b) ≡ v₀.
  have hτtop : τ (n ^ b) = fun _ => v₀ := by
    funext u
    have hlt := baseVal_lt (padMax n hn0 b u)
    rw [padMax_length] at hlt
    simp [τ, hlt]
  have hBtop : Bset (n ^ b) = PSet.empty := by simp [Bset]
  have hv1 : F p₀ (viewOf (τ (n ^ b)) (b + 2) p₀) = v₁ :=
    hchain (n ^ b) (Nat.le_refl _) p₀ (by simp [hBtop, PSet.empty])
  have hv0 : F p₀ (viewOf (τ (n ^ b)) (b + 2) p₀) = v₀ := by
    have hval := hsol.validity (τ (n ^ b)) PSet.empty PSet.empty (hBtop ▸ hτ_admiss (n ^ b)) rfl p₀ rfl
    simpa [hτtop] using hval
  rw [hv0] at hv1
  exact hne hv1

/-- **Theorem A (`not_solvesBA_b_add_two_of_lt_two_m_add_two_d_add_b`)**:
For ANY finite process type `P` (`n ≥ 2`), ANY nontrivial value domain `V` (`v₀ ≠ v₁`),
and ANY `m ≥ 1`, `d ≥ 1`, `b ≥ 0`:
if **`n < 2 * m + 2 * d + b`**, then **NO `(b + 2)`-round algorithm solves `(n, m, d, b)`-BA**! -/
theorem not_solvesBA_b_add_two_of_lt_two_m_add_two_d_add_b {P : Type u} {V : Type v}
    [FinEnum P] [DecidableEq P] {p₀ : P} {m d b : Nat}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hn2 : 2 ≤ FinEnum.card P)
    (hlt : FinEnum.card P < 2 * m + 2 * d + b)
    {v₀ v₁ : V} (hne : v₀ ≠ v₁) (F : Algorithm P V (b + 2)) :
    ¬ SolvesBA p₀ m d b (b + 2) F := by
  by_cases hb0 : b = 0
  · subst hb0
    by_cases hn3 : 3 ≤ FinEnum.card P
    · exact not_solvesBA_two_rounds_zero_byz hm hd hn3 (by omega) hne F
    · exact not_solvesBA_of_le_two_m_add_d_add_two_b hm hd hn2 (by omega) hne F
  · by_cases hm1 : m = 1
    · subst hm1
      exact not_solvesBA_of_le_two_d_add_m_add_two_b (by omega) hd hn2 (by omega) hne F
    · by_cases hsmall : FinEnum.card P ≤ 2 * b + 3
      · exact not_solvesBA_of_le_two_m_add_d_add_two_b hm hd hn2 (by omega) hne F
      · intro hsol
        obtain ⟨F', hsol'⟩ := solvesBA_fin_of_finEnum hsol
        exact not_solvesBA_b_add_two_fin (toFin p₀) (by omega) (by omega) hd (by omega) hlt hne F' hsol'

end TheoremA

/-! ### Section 4: Generalized `OM(b)` (`omNoSelf`), Proposition 2 (Ancestor-Excluding `LM₂`), and Theorem D -/

section UpperBoundsAndTightness

variable {P : Type u} {V : Type v} [FinEnum P] [DecidableEq P] [DecidableEq V]

omit [FinEnum P] in
private theorem append_nodup_of_mem_S {p₀ l : P} {w : List P}
    (hnd : w.Nodup) (hp₀ : p₀ ∉ w)
    (hlS : PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList w)) l = true) :
    (w ++ [l]).Nodup ∧ p₀ ∉ w ++ [l] := by
  unfold PSet.sdiff PSet.univ PSet.insert PSet.ofList at hlS
  simp only [Bool.true_and, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at hlS
  constructor
  · rw [List.nodup_append]
    refine ⟨hnd, by simp, fun a ha b hb => ?_⟩
    simp at hb; subst hb; exact fun he => hlS.2 (he ▸ ha)
  · intro hm
    rcases List.mem_append.mp hm with h | h
    · exact hp₀ h
    · simp at h; exact hlS.1 h.symm

/-- `OM(r)` without the `if l = p` shortcut: takes `strictMajorityOn` over `P \ ({p₀} ∪ w)`. -/
def omNoSelf (bot : V) (p₀ : P) (val : List P → V) : Nat → List P → V
  | 0, w => val w
  | r + 1, w =>
    strictMajorityOn bot (PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList w))) fun l =>
      omNoSelf bot p₀ val r (w ++ [l])

/-- **Proposition 2 Algorithm (`ancExclAlg`)**: runs `omNoSelf(b)` on leaf values computed by
ancestor-excluding `LM₂` over `P \ ({p₀} ∪ w)` (size `n - b - 1`). -/
def ancExclAlg (bot : V) (p₀ : P) (b : Nat) : Algorithm P V (b + 2) :=
  fun _p v =>
    let leafVal : List P → V := fun w =>
      if hw : w.length ≤ b then
        strictMajorityOn bot (PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList w))) fun q =>
          v (w ++ [q]) (by simp; omega)
      else
        bot
    omNoSelf bot p₀ leafVal b []

omit [FinEnum P] in
private theorem lastProc_mem_anc (p₀ : P) :
    ∀ w : List P, PSet.insert p₀ (PSet.ofList w) (lastProc p₀ w) = true
  | [] => by simp [lastProc_nil, PSet.insert]
  | a :: tl => by
    have hne : a :: tl ≠ [] := List.cons_ne_nil a tl
    have hmem : lastProc p₀ (a :: tl) ∈ a :: tl := by
      rw [lastProc_eq_getLast p₀ hne]; exact List.getLast_mem hne
    simp only [PSet.insert, PSet.ofList, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inr hmem

omit [DecidableEq P] in
private theorem card_sdiff_union_sub {A B C : PSet P} (hsub : ∀ x, C x = true → PSet.union A B x = true) :
    PSet.card (PSet.sdiff (PSet.union A B) C) + PSet.card C = PSet.card (PSet.union A B) := by
  have hpart := PSet.card_partition (PSet.union A B) C
  have hinter : PSet.card (PSet.inter (PSet.union A B) C) = PSet.card C :=
    PSet.card_congr fun x => by
      unfold PSet.inter
      cases hCx : C x
      · simp
      · simp [hsub x hCx]
  omega

/-- Ancestor-excluding `LM₂` at leaf `w` (`|w| = b`):
(1) if `lastProc p₀ w ∉ B ∪ D` and `2(b + m) < n - b - 1`, recovers `σ w`;
(2) if `lastProc p₀ w ∈ D`, `{p₀} ∪ w ⊆ B ∪ D`, and `2m + 2d + b ≤ n`, recovers `σ w`! -/
private theorem ancExcl_leaf_valid {bot : V} {p₀ : P} {m d b : Nat} {B D : PSet P}
    {σ : Scenario P V} (hσ : IsScenarioWith p₀ m d b (b + 2) B D σ)
    {w : List P} (hnd : w.Nodup) (hp₀ : p₀ ∉ w) (hw : w.length = b) (p : P)
    (hxB : B (lastProc p₀ w) = false)
    (hcase : (D (lastProc p₀ w) = false ∧ 2 * (b + m) < FinEnum.card P - b - 1) ∨
             (D (lastProc p₀ w) = true ∧ (∀ z, PSet.insert p₀ (PSet.ofList w) z = true →
               PSet.union B D z = true) ∧ 2 * m + 2 * d + b ≤ FinEnum.card P)) :
    strictMajorityOn bot (PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList w)))
      (fun q => σ (w ++ [q, p])) = σ w := by
  let S := PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList w))
  change strictMajorityOn bot S (fun q => σ (w ++ [q, p])) = σ w
  have hScard : PSet.card S + b + 1 = FinEnum.card P := by
    have := PSet.card_sdiff_insert_nodup p₀ w hnd hp₀; dsimp only [S]; omega
  rcases hcase with ⟨hxD, hcard⟩ | ⟨hxD, hanc, h2m2db⟩
  · refine strictMajorityOn_eq_of_bad (bad := PSet.union B D) (fun q _ hnot => ?_) ?_
    · have ⟨hqB, hqD⟩ := Bool.or_eq_false_iff.mp hnot
      have hs1 := hσ.correct_honest w (by omega) hxB hxD q
      have hs2 := hσ.correct_honest (w ++ [q]) (by simp; omega) (by simp [hqB]) (by simp [hqD]) p
      exact (by simpa [List.append_assoc] using hs2 : σ (w ++ [q, p]) = σ (w ++ [q])).trans hs1
    · have h1 : PSet.card (PSet.inter S (PSet.union B D)) ≤ PSet.card (PSet.union B D) :=
        PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
      have h2 := PSet.card_union_le B D
      have hB := hσ.card_B; have hD := hσ.card_D
      omega
  · obtain ⟨T, hT, hrel⟩ := hσ.partial_honest (lastProc p₀ w) hxD w.length (by omega)
    let anc := PSet.insert p₀ (PSet.ofList w)
    refine strictMajorityOn_eq_of_bad (bad := PSet.union (PSet.sdiff (PSet.union B D) anc) T)
      (fun q hSq hnot => ?_) ?_
    · have ⟨h1, hqT⟩ := Bool.or_eq_false_iff.mp hnot
      have hq_nanc : anc q = false := by
        dsimp only [S, PSet.sdiff, PSet.univ] at hSq; simpa [anc] using hSq
      have hqBD : PSet.union B D q = false := by
        unfold PSet.sdiff at h1; rw [hq_nanc] at h1; simpa using h1
      have ⟨hqB, hqD⟩ := Bool.or_eq_false_iff.mp hqBD
      have hs1 := hrel w rfl rfl q hqT
      have hs2 := hσ.correct_honest (w ++ [q]) (by simp; omega) (by simp [hqB]) (by simp [hqD]) p
      exact (by simpa [List.append_assoc] using hs2 : σ (w ++ [q, p]) = σ (w ++ [q])).trans hs1
    · have h1 : PSet.card (PSet.inter S (PSet.union (PSet.sdiff (PSet.union B D) anc) T)) ≤
          PSet.card (PSet.union (PSet.sdiff (PSet.union B D) anc) T) :=
        PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
      have h2 := PSet.card_union_le (PSet.sdiff (PSet.union B D) anc) T
      have h3 := card_sdiff_union_sub (A := B) (B := D) (C := anc) hanc
      have hanc_card : PSet.card anc = b + 1 := by
        have hnot : PSet.ofList w p₀ = false := by simp [PSet.ofList, hp₀]
        rw [PSet.card_insert_of_false hnot, PSet.card_ofList_nodup w hnd, hw]
      have hBD : PSet.card (PSet.union B D) ≤ b + m := by
        have := PSet.card_union_le B D; have hB := hσ.card_B; have hD := hσ.card_D; omega
      omega

/-- **Proposition 2 (`solvesBA_ancExclAlg`)**:
Whenever `m ≥ b + 1`, `d ≥ b + 1`, and **`2 * m + 2 * d + b ≤ n`**,
ancestor-excluding `OM(b) ∘ LM₂_bottom` (`ancExclAlg`) solves `(n, m, d, b)`-BA in **`b + 2` rounds**
(beating `fastRoundBound = 2m + 2d + 2b` by `b` full processes!). -/
theorem solvesBA_ancExclAlg {bot : V} {p₀ : P} {m d b : Nat}
    (hm : b + 1 ≤ m) (hd : b + 1 ≤ d) (hn : 2 * m + 2 * d + b ≤ FinEnum.card P) :
    SolvesBA p₀ m d b (b + 2) (ancExclAlg bot p₀ b) := by
  have hV : ∀ (σ : Scenario P V) (B D : PSet P), IsScenarioWith p₀ m d b (b + 2) B D σ →
      ∀ (p : P) (r : Nat) (w : List P), w.Nodup → p₀ ∉ w → w.length + r = b →
      B (lastProc p₀ w) = false →
      (D (lastProc p₀ w) = false ∨
        ∀ z, PSet.insert p₀ (PSet.ofList w) z = true → PSet.union B D z = true) →
      omNoSelf bot p₀ (fun u => if hu : u.length ≤ b then
          strictMajorityOn bot (PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList u)))
            (fun q => viewOf σ (b + 2) p (u ++ [q]) (by simp; omega)) else bot) r w = σ w := by
    intro σ B D hσ p r
    induction r with
    | zero =>
      intro w hnd hp₀ hlen hxB hor
      simp only [omNoSelf, show w.length ≤ b by omega, ↓reduceDIte, viewOf]
      have heq : (fun q => σ (w ++ [q] ++ [p])) = (fun q => σ (w ++ [q, p])) := by
        funext q; simp [List.append_assoc]
      rw [heq]
      rcases hor with hxD | hanc
      · exact ancExcl_leaf_valid hσ hnd hp₀ (by omega) p hxB (Or.inl ⟨hxD, by omega⟩)
      · cases hxD : D (lastProc p₀ w)
        · exact ancExcl_leaf_valid hσ hnd hp₀ (by omega) p hxB (Or.inl ⟨hxD, by omega⟩)
        · exact ancExcl_leaf_valid hσ hnd hp₀ (by omega) p hxB (Or.inr ⟨hxD, hanc, hn⟩)
    | succ r ih =>
      intro w hnd hp₀ hlen hxB hor
      unfold omNoSelf
      let S := PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList w))
      change strictMajorityOn bot S _ = σ w
      have hScard : PSet.card S + w.length + 1 = FinEnum.card P :=
        PSet.card_sdiff_insert_nodup p₀ w hnd hp₀
      cases hxD : D (lastProc p₀ w)
      · refine strictMajorityOn_eq_of_bad (bad := PSet.union B D) (fun l hSl hnot => ?_) ?_
        · have ⟨hnd', hp₀'⟩ := append_nodup_of_mem_S hnd hp₀ hSl
          have ⟨hlB, hlD⟩ := Bool.or_eq_false_iff.mp hnot
          rw [ih (w ++ [l]) hnd' hp₀' (by simp; omega) (by simpa using hlB) (Or.inl (by simpa using hlD))]
          exact hσ.correct_honest w (by omega) hxB hxD l
        · have h1 : PSet.card (PSet.inter S (PSet.union B D)) ≤ PSet.card (PSet.union B D) :=
            PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
          have h2 := PSet.card_union_le B D
          have hB := hσ.card_B; have hD := hσ.card_D
          omega
      · have hanc : ∀ z, PSet.insert p₀ (PSet.ofList w) z = true → PSet.union B D z = true := by
          rcases hor with h | h
          · rw [hxD] at h; cases h
          · exact h
        obtain ⟨T, hT, hrel⟩ := hσ.partial_honest (lastProc p₀ w) hxD w.length (by omega)
        refine strictMajorityOn_eq_of_bad (bad := PSet.union B T) (fun l hSl hnot => ?_) ?_
        · have ⟨hnd', hp₀'⟩ := append_nodup_of_mem_S hnd hp₀ hSl
          have ⟨hlB, hlT⟩ := Bool.or_eq_false_iff.mp hnot
          have hor' : D (lastProc p₀ (w ++ [l])) = false ∨
              ∀ z, PSet.insert p₀ (PSet.ofList (w ++ [l])) z = true → PSet.union B D z = true := by
            cases hlD : D l
            · exact Or.inl (by simpa using hlD)
            · refine Or.inr fun z hz => ?_
              simp only [PSet.insert, PSet.ofList, List.mem_append, List.mem_singleton,
                Bool.or_eq_true, decide_eq_true_eq] at hz
              rcases hz with hzp | (hzw | hzl)
              · rw [hzp]; exact hanc p₀ (by simp [PSet.insert])
              · exact hanc z (by simp [PSet.insert, PSet.ofList, hzw])
              · rw [hzl]; simp [PSet.union, hlD]
          rw [ih (w ++ [l]) hnd' hp₀' (by simp; omega) (by simpa using hlB) hor']
          exact hrel w rfl rfl l hlT
        · have h1 : PSet.card (PSet.inter S (PSet.union B T)) ≤ PSet.card (PSet.union B T) :=
            PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
          have h2 := PSet.card_union_le B T
          have hB := hσ.card_B
          omega
  have hA : ∀ (σ : Scenario P V) (B D : PSet P), IsScenarioWith p₀ m d b (b + 2) B D σ →
      ∀ (p q : P) (r : Nat) (w : List P), w.Nodup → p₀ ∉ w → w.length + r = b →
      (∀ z, PSet.insert p₀ (PSet.ofList w) z = true → B z = true) →
      omNoSelf bot p₀ (fun u => if hu : u.length ≤ b then
          strictMajorityOn bot (PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList u)))
            (fun x => viewOf σ (b + 2) p (u ++ [x]) (by simp; omega)) else bot) r w =
      omNoSelf bot p₀ (fun u => if hu : u.length ≤ b then
          strictMajorityOn bot (PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList u)))
            (fun x => viewOf σ (b + 2) q (u ++ [x]) (by simp; omega)) else bot) r w := by
    intro σ B D hσ p q r
    induction r with
    | zero =>
      intro w hnd hp₀ hlen hancB
      exfalso
      have h1 : PSet.card (PSet.insert p₀ (PSet.ofList w)) ≤ PSet.card B :=
        PSet.card_mono hancB
      have hnot : PSet.ofList w p₀ = false := by simp [PSet.ofList, hp₀]
      rw [PSet.card_insert_of_false hnot, PSet.card_ofList_nodup w hnd] at h1
      have hB := hσ.card_B
      omega
    | succ r ih =>
      intro w hnd hp₀ hlen hancB
      unfold omNoSelf
      refine strictMajorityOn_congr fun l hSl => ?_
      have ⟨hnd', hp₀'⟩ := append_nodup_of_mem_S hnd hp₀ hSl
      cases hlB : B l
      · have hor' : D (lastProc p₀ (w ++ [l])) = false ∨
            ∀ z, PSet.insert p₀ (PSet.ofList (w ++ [l])) z = true → PSet.union B D z = true := by
          cases hlD : D l
          · exact Or.inl (by simpa using hlD)
          · refine Or.inr fun z hz => ?_
            simp only [PSet.insert, PSet.ofList, List.mem_append, List.mem_singleton,
              Bool.or_eq_true, decide_eq_true_eq] at hz
            rcases hz with hzp | (hzw | hzl)
            · rw [hzp]; simp [PSet.union, hancB p₀ (by simp [PSet.insert])]
            · simp [PSet.union, hancB z (by simp [PSet.insert, PSet.ofList, hzw])]
            · rw [hzl]; simp [PSet.union, hlD]
        rw [hV σ B D hσ p r (w ++ [l]) hnd' hp₀' (by simp; omega) (by simpa using hlB) hor',
            hV σ B D hσ q r (w ++ [l]) hnd' hp₀' (by simp; omega) (by simpa using hlB) hor']
      · refine ih (w ++ [l]) hnd' hp₀' (by simp; omega) fun z hz => ?_
        simp only [PSet.insert, PSet.ofList, List.mem_append, List.mem_singleton,
          Bool.or_eq_true, decide_eq_true_eq] at hz
        rcases hz with hzp | (hzw | hzl)
        · rw [hzp]; exact hancB p₀ (by simp [PSet.insert])
        · exact hancB z (by simp [PSet.insert, PSet.ofList, hzw])
        · rw [hzl]; exact hlB
  refine ⟨?_, ?_⟩
  · intro σ B D hσ hp₀ p _
    unfold ancExclAlg
    have hor : D (lastProc p₀ []) = false ∨
        ∀ z, PSet.insert p₀ (PSet.ofList []) z = true → PSet.union B D z = true := by
      cases hD0 : D p₀
      · exact Or.inl hD0
      · refine Or.inr fun z hz => ?_
        have : z = p₀ := by simpa [PSet.insert, PSet.ofList] using hz
        subst this; simp [PSet.union, hD0]
    exact hV σ B D hσ p b [] List.nodup_nil (by simp) (by simp) hp₀ hor
  · intro σ B D hσ p _ q _
    unfold ancExclAlg
    cases hp₀B : B p₀
    · have hor : D (lastProc p₀ []) = false ∨
          ∀ z, PSet.insert p₀ (PSet.ofList []) z = true → PSet.union B D z = true := by
        cases hD0 : D p₀
        · exact Or.inl hD0
        · refine Or.inr fun z hz => ?_
          have : z = p₀ := by simpa [PSet.insert, PSet.ofList] using hz
          subst this; simp [PSet.union, hD0]
      rw [hV σ B D hσ p b [] List.nodup_nil (by simp) (by simp) hp₀B hor,
          hV σ B D hσ q b [] List.nodup_nil (by simp) (by simp) hp₀B hor]
    · exact hA σ B D hσ p q b [] List.nodup_nil (by simp) (by simp) fun z hz => by
        have : z = p₀ := by simpa [PSet.insert, PSet.ofList] using hz
        subst this; exact hp₀B

/-- **Exact `(b + 2)`-Round Threshold for `m, d ≥ b + 1` (ALL `b ≥ 0`)**:
For `m ≥ b + 1`, `d ≥ b + 1`, `n ≥ 2`, `v₀ ≠ v₁`:
`(b + 2)`-round BA is solvable **if and only if** `2 * m + 2 * d + b ≤ n`! -/
theorem solvableBA_b_add_two_iff_of_ge {p₀ : P} {m d b : Nat}
    (hm : b + 1 ≤ m) (hd : b + 1 ≤ d) (hn2 : 2 ≤ FinEnum.card P)
    {v₀ v₁ : V} (hne : v₀ ≠ v₁) :
    SolvableBAIn P V p₀ m d b (b + 2) ↔ 2 * m + 2 * d + b ≤ FinEnum.card P := by
  constructor
  · rintro ⟨F, hF⟩
    by_cases hge : 2 * m + 2 * d + b ≤ FinEnum.card P
    · exact hge
    · exfalso
      exact not_solvesBA_b_add_two_of_lt_two_m_add_two_d_add_b
        (by omega) (by omega) hn2 (by omega) hne F hF
  · intro hn
    exact ⟨ancExclAlg v₀ p₀ b, solvesBA_ancExclAlg hm hd hn⟩

/-! #### Theorem D: Exact `(b + 2)`-Round Characterization for ALL `b ∈ {0, 1, 2}` and ALL `m, d ≥ 1` -/

/-- `lemma_lm2_step_valid` for standard `lm2Step` over `P \ {x}`. -/
theorem lemma_lm2_step_valid {bot : V} {p₀ : P} {m d b k : Nat} {B D : PSet P}
    {σ : Scenario P V} {pref : List P} (hσ : IsScenarioWith p₀ m d b k B D σ)
    (hn1 : 2 * m + 2 * d + 2 * b ≤ FinEnum.card P) (hn2 : 2 * b + 1 < FinEnum.card P)
    (hlen : pref.length + 2 ≤ k) (hpB : B (lastProc p₀ pref) = false) (p : P) :
    lm2Step bot (lastProc p₀ pref) (fun p₁ => σ (pref ++ [p₁, p])) = σ pref := by
  let x := lastProc p₀ pref
  change lm2Step bot x (fun p₁ => σ (pref ++ [p₁, p])) = σ pref
  have her : PSet.card (PSet.erase PSet.univ x) + 1 = FinEnum.card P := by
    have h := PSet.card_erase (A := PSet.univ (P := P)) (y := x) rfl
    rwa [PSet.card_univ] at h
  by_cases hd0 : d = 0
  · refine strictMajorityOn_eq_of_bad (bad := B) (fun p₁ _ hp₁B => ?_) ?_
    · have hs1 : σ (pref ++ [p₁]) = σ pref := by
        cases hxD : D x
        · exact hσ.correct_honest pref (by omega) hpB hxD p₁
        · obtain ⟨T, hT, hrel⟩ := hσ.partial_honest x hxD pref.length (by omega)
          have hT0 : T p₁ = false := by
            cases hTp : T p₁
            · rfl
            · exfalso
              have h1 : PSet.card (fun z => decide (z = p₁)) ≤ PSet.card T :=
                PSet.card_mono fun z hz => by have := of_decide_eq_true hz; subst this; exact hTp
              rw [PSet.card_singleton] at h1; omega
          exact hrel pref rfl rfl p₁ hT0
      have hs2 : σ (pref ++ [p₁, p]) = σ (pref ++ [p₁]) := by
        cases hp₁D : D p₁
        · have h2 := hσ.correct_honest (pref ++ [p₁]) (by simp; omega) (by simp [hp₁B]) (by simp [hp₁D]) p
          simpa [List.append_assoc] using h2
        · obtain ⟨T, hT, hrel⟩ := hσ.partial_honest p₁ hp₁D (pref.length + 1) (by omega)
          have hT0 : T p = false := by
            cases hTp : T p
            · rfl
            · exfalso
              have h1 : PSet.card (fun z => decide (z = p)) ≤ PSet.card T :=
                PSet.card_mono fun z hz => by have := of_decide_eq_true hz; subst this; exact hTp
              rw [PSet.card_singleton] at h1; omega
          have h2 := hrel (pref ++ [p₁]) (by simp) (by simp) p hT0
          simpa [List.append_assoc] using h2
      exact hs2.trans hs1
    · have hle : PSet.card (PSet.inter (PSet.erase PSet.univ x) B) ≤ PSet.card B :=
        PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
      have hB := hσ.card_B; omega
  · cases hxD : D x
    · refine strictMajorityOn_eq_of_bad (bad := PSet.union B D) (fun p₁ _ hnot => ?_) ?_
      · have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hnot
        have hs1 := hσ.correct_honest pref (by omega) hpB hxD p₁
        have hs2 := hσ.correct_honest (pref ++ [p₁]) (by simp; omega) (by simp [h1]) (by simp [h2]) p
        exact (by simpa [List.append_assoc] using hs2 : σ (pref ++ [p₁, p]) = σ (pref ++ [p₁])).trans hs1
      · have hle : PSet.card (PSet.inter (PSet.erase PSet.univ x) (PSet.union B D)) ≤
            PSet.card (PSet.union B D) := PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
        have hu := PSet.card_union_le B D; have hB := hσ.card_B; have hD := hσ.card_D; omega
    · obtain ⟨T₀, hT₀, hrel₀⟩ := hσ.partial_honest x hxD pref.length (by omega)
      refine strictMajorityOn_eq_of_bad
        (bad := PSet.union (PSet.union B (PSet.erase D x)) T₀) (fun p₁ hp₁ hnot => ?_) ?_
      · have hp₁ne : p₁ ≠ x := by
          unfold PSet.erase PSet.univ at hp₁; simpa using hp₁
        have ⟨h1, hp₁T⟩ := Bool.or_eq_false_iff.mp hnot
        have ⟨hp₁B, hp₁De⟩ := Bool.or_eq_false_iff.mp h1
        have hp₁D : D p₁ = false := by unfold PSet.erase at hp₁De; simpa [hp₁ne] using hp₁De
        have hs1 := hrel₀ pref rfl rfl p₁ hp₁T
        have hs2 := hσ.correct_honest (pref ++ [p₁]) (by simp; omega) (by simp [hp₁B]) (by simp [hp₁D]) p
        exact (by simpa [List.append_assoc] using hs2 : σ (pref ++ [p₁, p]) = σ (pref ++ [p₁])).trans hs1
      · have hle : PSet.card (PSet.inter (PSet.erase PSet.univ x)
            (PSet.union (PSet.union B (PSet.erase D x)) T₀)) ≤
            PSet.card (PSet.union (PSet.union B (PSet.erase D x)) T₀) :=
          PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
        have hu1 := PSet.card_union_le (PSet.union B (PSet.erase D x)) T₀
        have hu2 := PSet.card_union_le B (PSet.erase D x)
        have hDer := PSet.card_erase hxD
        have hB := hσ.card_B; have hD := hσ.card_D; omega

/-- Plain `omNoSelf(b) ∘ LM₂_bottom` (works for `b = 0`, `b = 1`, `b = 2` under `fastRoundBound ≤ n`). -/
def plainLM2BottomAlg (bot : V) (p₀ : P) (b : Nat) : Algorithm P V (b + 2) :=
  fun _p v =>
    omNoSelf bot p₀ (fun w =>
      if hw : w.length ≤ b then
        lm2Step bot (lastProc p₀ w) (fun q => v (w ++ [q]) (by simp; omega))
      else bot) b []

/-- `b = 0`: `plainLM2BottomAlg` solves `(n, m, d, 0)`-BA in `2` rounds when `2m + 2d ≤ n` and `2 ≤ n`. -/
theorem solvesBA_b0_two_rounds {bot : V} {p₀ : P} {m d : Nat}
    (hn1 : 2 * m + 2 * d ≤ FinEnum.card P) (hn2 : 2 ≤ FinEnum.card P) :
    SolvesBA p₀ m d 0 2 (plainLM2BottomAlg bot p₀ 0) := by
  refine ⟨?_, ?_⟩
  · intro σ B D hσ hp₀ p _
    unfold plainLM2BottomAlg omNoSelf; simp only [List.length_nil, Nat.le_refl, ↓reduceDIte, viewOf]
    have heq : (fun q => σ ([] ++ [q] ++ [p])) = (fun q => σ ([] ++ [q, p])) := by
      funext q; simp
    rw [heq]
    exact lemma_lm2_step_valid (pref := []) hσ (by omega) (by omega) (by simp) hp₀ p
  · intro σ B D hσ p _ q _
    have hB0 : B p₀ = false := by
      cases h : B p₀
      · rfl
      · exfalso
        have h1 : PSet.card (fun z => decide (z = p₀)) ≤ PSet.card B :=
          PSet.card_mono fun z hz => by have := of_decide_eq_true hz; subst this; exact h
        rw [PSet.card_singleton] at h1; have hB := hσ.card_B; omega
    have hp := (by
      unfold plainLM2BottomAlg omNoSelf; simp only [List.length_nil, Nat.le_refl, ↓reduceDIte, viewOf]
      have heq : (fun x => σ ([] ++ [x] ++ [p])) = (fun x => σ ([] ++ [x, p])) := by funext x; simp
      rw [heq]; exact lemma_lm2_step_valid (pref := []) hσ (by omega) (by omega) (by simp) hB0 p :
      plainLM2BottomAlg bot p₀ 0 p (viewOf σ 2 p) = σ [])
    have hq := (by
      unfold plainLM2BottomAlg omNoSelf; simp only [List.length_nil, Nat.le_refl, ↓reduceDIte, viewOf]
      have heq : (fun x => σ ([] ++ [x] ++ [q])) = (fun x => σ ([] ++ [x, q])) := by funext x; simp
      rw [heq]; exact lemma_lm2_step_valid (pref := []) hσ (by omega) (by omega) (by simp) hB0 q :
      plainLM2BottomAlg bot p₀ 0 q (viewOf σ 2 q) = σ [])
    rw [hp, hq]

/-- `b = 1` under `fastRoundBound m d 1 ≤ n`: `plainLM2BottomAlg` solves in `3` rounds. -/
theorem solvesBA_b1_fastRoundBound {bot : V} {p₀ : P} {m d : Nat}
    (hn : fastRoundBound m d 1 ≤ FinEnum.card P) :
    SolvesBA p₀ m d 1 3 (plainLM2BottomAlg bot p₀ 1) := by
  have ⟨h2m2d, h3b1⟩ := fastRoundBound_le_iff.mp hn
  have hS0 : PSet.card (PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList []))) + 1 = FinEnum.card P := by
    have := PSet.card_sdiff_insert_nodup p₀ [] List.nodup_nil (by simp); simpa using this
  have hleaf : ∀ (σ : Scenario P V) (B D : PSet P), IsScenarioWith p₀ m d 1 3 B D σ →
      ∀ (p l : P), B l = false →
      lm2Step bot l (fun q => viewOf σ 3 p ([l] ++ [q]) (by simp)) = σ [l] := by
    intro σ B D hσ p l hlB
    have heq : (fun q => viewOf σ 3 p ([l] ++ [q]) (by simp)) = (fun q => σ ([l] ++ [q, p])) := by
      funext q; simp [viewOf]
    rw [heq]
    exact lemma_lm2_step_valid (pref := [l]) hσ h2m2d (by omega) (by simp) (by simpa using hlB) p
  refine ⟨?_, ?_⟩
  · intro σ B D hσ hp₀ p _
    unfold plainLM2BottomAlg
    simp only [omNoSelf, List.nil_append, List.length_singleton, Nat.le_refl, ↓reduceDIte, lastProc_cons, lastProc_nil]
    cases hp₀D : D p₀
    · refine strictMajorityOn_eq_of_bad (bad := B) (fun l _ hlB => ?_) ?_
      · rw [hleaf σ B D hσ p l hlB]; exact hσ.correct_honest [] (by simp) hp₀ hp₀D l
      · have h1 : PSet.card (PSet.inter (PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList []))) B) ≤ PSet.card B :=
          PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
        have hB := hσ.card_B; omega
    · obtain ⟨T, hT, hrel⟩ := hσ.partial_honest p₀ hp₀D 0 (by simp)
      have hm1 : 1 ≤ m := by
        have h1 : PSet.card (fun z => decide (z = p₀)) ≤ PSet.card D :=
          PSet.card_mono fun z hz => by have := of_decide_eq_true hz; subst this; exact hp₀D
        rw [PSet.card_singleton] at h1; have hD := hσ.card_D; omega
      refine strictMajorityOn_eq_of_bad (bad := PSet.union B T) (fun l _ hnot => ?_) ?_
      · have ⟨hlB, hlT⟩ := Bool.or_eq_false_iff.mp hnot
        rw [hleaf σ B D hσ p l hlB]; exact hrel [] rfl rfl l hlT
      · have h1 : PSet.card (PSet.inter (PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList []))) (PSet.union B T)) ≤ PSet.card (PSet.union B T) :=
          PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
        have h2 := PSet.card_union_le B T; have hB := hσ.card_B; omega
  · intro σ B D hσ p _ q _
    cases hp₀B : B p₀
    · have hp : plainLM2BottomAlg bot p₀ 1 p (viewOf σ 3 p) = σ [] := by
        unfold plainLM2BottomAlg
        simp only [omNoSelf, List.nil_append, List.length_singleton, Nat.le_refl, ↓reduceDIte, lastProc_cons, lastProc_nil]
        cases hp₀D : D p₀
        · refine strictMajorityOn_eq_of_bad (bad := B) (fun l _ hlB => ?_) ?_
          · rw [hleaf σ B D hσ p l hlB]; exact hσ.correct_honest [] (by simp) hp₀B hp₀D l
          · have h1 : PSet.card (PSet.inter (PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList []))) B) ≤ PSet.card B :=
              PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
            have hB := hσ.card_B; omega
        · obtain ⟨T, hT, hrel⟩ := hσ.partial_honest p₀ hp₀D 0 (by simp)
          have hm1 : 1 ≤ m := by
            have h1 : PSet.card (fun z => decide (z = p₀)) ≤ PSet.card D :=
              PSet.card_mono fun z hz => by have := of_decide_eq_true hz; subst this; exact hp₀D
            rw [PSet.card_singleton] at h1; have hD := hσ.card_D; omega
          refine strictMajorityOn_eq_of_bad (bad := PSet.union B T) (fun l _ hnot => ?_) ?_
          · have ⟨hlB, hlT⟩ := Bool.or_eq_false_iff.mp hnot
            rw [hleaf σ B D hσ p l hlB]; exact hrel [] rfl rfl l hlT
          · have h1 : PSet.card (PSet.inter (PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList []))) (PSet.union B T)) ≤ PSet.card (PSet.union B T) :=
              PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
            have h2 := PSet.card_union_le B T; have hB := hσ.card_B; omega
      have hq : plainLM2BottomAlg bot p₀ 1 q (viewOf σ 3 q) = σ [] := by
        unfold plainLM2BottomAlg
        simp only [omNoSelf, List.nil_append, List.length_singleton, Nat.le_refl, ↓reduceDIte, lastProc_cons, lastProc_nil]
        cases hp₀D : D p₀
        · refine strictMajorityOn_eq_of_bad (bad := B) (fun l _ hlB => ?_) ?_
          · rw [hleaf σ B D hσ q l hlB]; exact hσ.correct_honest [] (by simp) hp₀B hp₀D l
          · have h1 : PSet.card (PSet.inter (PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList []))) B) ≤ PSet.card B :=
              PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
            have hB := hσ.card_B; omega
        · obtain ⟨T, hT, hrel⟩ := hσ.partial_honest p₀ hp₀D 0 (by simp)
          have hm1 : 1 ≤ m := by
            have h1 : PSet.card (fun z => decide (z = p₀)) ≤ PSet.card D :=
              PSet.card_mono fun z hz => by have := of_decide_eq_true hz; subst this; exact hp₀D
            rw [PSet.card_singleton] at h1; have hD := hσ.card_D; omega
          refine strictMajorityOn_eq_of_bad (bad := PSet.union B T) (fun l _ hnot => ?_) ?_
          · have ⟨hlB, hlT⟩ := Bool.or_eq_false_iff.mp hnot
            rw [hleaf σ B D hσ q l hlB]; exact hrel [] rfl rfl l hlT
          · have h1 : PSet.card (PSet.inter (PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList []))) (PSet.union B T)) ≤ PSet.card (PSet.union B T) :=
              PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
            have h2 := PSet.card_union_le B T; have hB := hσ.card_B; omega
      rw [hp, hq]
    · unfold plainLM2BottomAlg
      simp only [omNoSelf, List.nil_append, List.length_singleton, Nat.le_refl, ↓reduceDIte, lastProc_cons, lastProc_nil]
      refine strictMajorityOn_congr fun l hSl => ?_
      have hlne : l ≠ p₀ := by
        unfold PSet.sdiff PSet.univ PSet.insert PSet.ofList at hSl; simpa using hSl
      have hlB : B l = false := by
        cases h : B l
        · rfl
        · exfalso
          have her := PSet.card_erase (A := B) (y := p₀) hp₀B
          have h1 : PSet.card (fun z => decide (z = l)) ≤ PSet.card (PSet.erase B p₀) :=
            PSet.card_mono fun z hz => by
              have := of_decide_eq_true hz; subst this; simp [PSet.erase, h, hlne]
          rw [PSet.card_singleton] at h1; have hB := hσ.card_B; omega
      rw [hleaf σ B D hσ p l hlB, hleaf σ B D hσ q l hlB]

/-- `b = 2` under `fastRoundBound m d 2 ≤ n`: `plainLM2BottomAlg` solves in `4` rounds. -/
theorem solvesBA_b2_fastRoundBound {bot : V} {p₀ : P} {m d : Nat}
    (hn : fastRoundBound m d 2 ≤ FinEnum.card P) :
    SolvesBA p₀ m d 2 4 (plainLM2BottomAlg bot p₀ 2) := by
  have ⟨h2m2d, h3b1⟩ := fastRoundBound_le_iff.mp hn
  have hleaf : ∀ (σ : Scenario P V) (B D : PSet P), IsScenarioWith p₀ m d 2 4 B D σ →
      ∀ (p l₁ l₂ : P), B l₂ = false →
      lm2Step bot l₂ (fun q => viewOf σ 4 p [l₁, l₂, q] (by simp)) = σ [l₁, l₂] := by
    intro σ B D hσ p l₁ l₂ hl₂B
    have heq : (fun q => viewOf σ 4 p [l₁, l₂, q] (by simp)) = (fun q => σ ([l₁, l₂] ++ [q, p])) := by
      funext q; simp [viewOf]
    rw [heq]
    exact lemma_lm2_step_valid (pref := [l₁, l₂]) hσ h2m2d (by omega) (by simp) (by simpa using hl₂B) p
  have hS0 : PSet.card (PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList []))) + 1 = FinEnum.card P := by
    have := PSet.card_sdiff_insert_nodup p₀ [] List.nodup_nil (by simp); simpa using this
  have hS1 : ∀ l₁ : P, l₁ ≠ p₀ →
      PSet.card (PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList [l₁]))) + 2 = FinEnum.card P := by
    intro l₁ hne
    have := PSet.card_sdiff_insert_nodup p₀ [l₁] (by simp) (by simp [hne.symm])
    simpa using this
  -- Depth-1 validity helper: if l₁ ∉ B and either l₁ ∉ D, or p₀ ∈ B, or m ≥ 2, or d = 0, then v₁ = σ [l₁].
  have hv1 : ∀ (σ : Scenario P V) (B D : PSet P), IsScenarioWith p₀ m d 2 4 B D σ →
      ∀ (p l₁ : P), l₁ ≠ p₀ → B l₁ = false →
      (D l₁ = false ∨ B p₀ = true ∨ 2 ≤ m ∨ d = 0) →
      strictMajorityOn bot (PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList [l₁])))
        (fun l₂ => lm2Step bot l₂ (fun q => viewOf σ 4 p [l₁, l₂, q] (by simp))) = σ [l₁] := by
    intro σ B D hσ p l₁ hne hl₁B hcond
    let S₁ := PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList [l₁]))
    change strictMajorityOn bot S₁ _ = σ [l₁]
    have hSc : PSet.card S₁ + 2 = FinEnum.card P := hS1 l₁ hne
    cases hl₁D : D l₁
    · refine strictMajorityOn_eq_of_bad (bad := B) (fun l₂ _ hl₂B => ?_) ?_
      · rw [hleaf σ B D hσ p l₁ l₂ hl₂B]
        exact hσ.correct_honest [l₁] (by simp) (by simpa using hl₁B) (by simpa using hl₁D) l₂
      · have h1 : PSet.card (PSet.inter S₁ B) ≤ PSet.card B :=
          PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
        have hB := hσ.card_B; omega
    · obtain ⟨T, hT, hrel⟩ := hσ.partial_honest l₁ hl₁D 1 (by simp)
      have hm1 : 1 ≤ m := by
        have h1 : PSet.card (fun z => decide (z = l₁)) ≤ PSet.card D :=
          PSet.card_mono fun z hz => by have := of_decide_eq_true hz; subst this; exact hl₁D
        rw [PSet.card_singleton] at h1; have hD := hσ.card_D; omega
      refine strictMajorityOn_eq_of_bad (bad := PSet.union (PSet.erase B p₀) (if B p₀ then T else PSet.union B T))
        (fun l₂ hSl₂ hnot => ?_) ?_
      · have hl₂_nep₀ : l₂ ≠ p₀ := by
          dsimp only [S₁, PSet.sdiff, PSet.univ, PSet.insert, PSet.ofList] at hSl₂
          simp only [Bool.true_and, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at hSl₂
          exact hSl₂.1
        have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hnot
        have hl₂B : B l₂ = false := by unfold PSet.erase at h1; simpa [hl₂_nep₀] using h1
        have hl₂T : T l₂ = false := by
          cases hp₀B : B p₀
          · rw [hp₀B] at h2; simpa using (Bool.or_eq_false_iff.mp h2).2
          · rw [hp₀B] at h2; simpa using h2
        rw [hleaf σ B D hσ p l₁ l₂ hl₂B]
        exact hrel [l₁] rfl rfl l₂ hl₂T
      · cases hp₀B : B p₀
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rcases hcond with h | h | hm2 | hd0
          · rw [hl₁D] at h; cases h
          · rw [hp₀B] at h; cases h
          · have h1 : PSet.card (PSet.inter S₁ (PSet.union (PSet.erase B p₀) (PSet.union B T))) ≤
                PSet.card (PSet.union B T) :=
              PSet.card_mono fun z hz => by
                have h2 := (Bool.and_eq_true .. |>.mp hz).2
                unfold PSet.union at h2 ⊢; unfold PSet.erase at h2
                cases hBz : B z <;> cases hTz : T z <;> simp_all
            have h2 := PSet.card_union_le B T; have hB := hσ.card_B; omega
          · have h1 : PSet.card (PSet.inter S₁ (PSet.union (PSet.erase B p₀) (PSet.union B T))) ≤
                PSet.card (PSet.union B T) :=
              PSet.card_mono fun z hz => by
                have h2 := (Bool.and_eq_true .. |>.mp hz).2
                unfold PSet.union at h2 ⊢; unfold PSet.erase at h2
                cases hBz : B z <;> cases hTz : T z <;> simp_all
            have h2 := PSet.card_union_le B T; have hB := hσ.card_B; omega
        · simp only [↓reduceIte]
          have h1 : PSet.card (PSet.inter S₁ (PSet.union (PSet.erase B p₀) T)) ≤
              PSet.card (PSet.union (PSet.erase B p₀) T) :=
            PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
          have h2 := PSet.card_union_le (PSet.erase B p₀) T
          have her := PSet.card_erase hp₀B
          have hB := hσ.card_B; omega
  -- Helper for validity (used in both validity and agreement when p₀ ∉ B).
  have hval : ∀ (σ : Scenario P V) (B D : PSet P), IsScenarioWith p₀ m d 2 4 B D σ →
      B p₀ = false → ∀ p : P, plainLM2BottomAlg bot p₀ 2 p (viewOf σ 4 p) = σ [] := by
    intro σ B D hσ hp₀ p
    unfold plainLM2BottomAlg
    simp only [omNoSelf, List.nil_append, List.cons_append, List.length_cons, List.length_nil, Nat.le_refl,
      ↓reduceDIte, lastProc_cons, lastProc_nil]
    by_cases hm2d : 2 ≤ m ∨ d = 0
    · cases hp₀D : D p₀
      · refine strictMajorityOn_eq_of_bad (bad := B) (fun l₁ hSl₁ hl₁B => ?_) ?_
        · have hne : l₁ ≠ p₀ := by unfold PSet.sdiff PSet.univ PSet.insert PSet.ofList at hSl₁; simpa using hSl₁
          rw [hv1 σ B D hσ p l₁ hne hl₁B (Or.inr (Or.inr hm2d))]
          exact hσ.correct_honest [] (by simp) hp₀ hp₀D l₁
        · have h1 : PSet.card (PSet.inter (PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList []))) B) ≤ PSet.card B :=
            PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
          have hB := hσ.card_B; omega
      · obtain ⟨T, hT, hrel⟩ := hσ.partial_honest p₀ hp₀D 0 (by simp)
        have hm1 : 1 ≤ m := by
          have h1 : PSet.card (fun z => decide (z = p₀)) ≤ PSet.card D :=
            PSet.card_mono fun z hz => by have := of_decide_eq_true hz; subst this; exact hp₀D
          rw [PSet.card_singleton] at h1; have hD := hσ.card_D; omega
        refine strictMajorityOn_eq_of_bad (bad := PSet.union B T) (fun l₁ hSl₁ hnot => ?_) ?_
        · have hne : l₁ ≠ p₀ := by unfold PSet.sdiff PSet.univ PSet.insert PSet.ofList at hSl₁; simpa using hSl₁
          have ⟨hl₁B, hl₁T⟩ := Bool.or_eq_false_iff.mp hnot
          rw [hv1 σ B D hσ p l₁ hne hl₁B (Or.inr (Or.inr hm2d))]
          exact hrel [] rfl rfl l₁ hl₁T
        · have h1 : PSet.card (PSet.inter (PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList []))) (PSet.union B T)) ≤ PSet.card (PSet.union B T) :=
            PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
          have h2 := PSet.card_union_le B T; have hB := hσ.card_B; omega
    · -- m ≤ 1 ∧ d ≥ 1
      have hmle1 : m ≤ 1 := by omega
      have hd1 : 1 ≤ d := by omega
      cases hp₀D : D p₀
      · -- p₀ ∉ D: every l₁ ∉ B ∪ D has D l₁ = false!
        refine strictMajorityOn_eq_of_bad (bad := PSet.union B D) (fun l₁ hSl₁ hnot => ?_) ?_
        · have hne : l₁ ≠ p₀ := by unfold PSet.sdiff PSet.univ PSet.insert PSet.ofList at hSl₁; simpa using hSl₁
          have ⟨hl₁B, hl₁D⟩ := Bool.or_eq_false_iff.mp hnot
          rw [hv1 σ B D hσ p l₁ hne hl₁B (Or.inl hl₁D)]
          exact hσ.correct_honest [] (by simp) hp₀ hp₀D l₁
        · have h1 : PSet.card (PSet.inter (PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList []))) (PSet.union B D)) ≤ PSet.card (PSet.union B D) :=
            PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
          have h2 := PSet.card_union_le B D; have hB := hσ.card_B; have hD := hσ.card_D
          by_cases hm0 : m = 0
          · omega
          · omega
      · -- p₀ ∈ D and m ≤ 1 ⇒ D = {p₀}, so every l₁ ≠ p₀ has D l₁ = false!
        obtain ⟨T, hT, hrel⟩ := hσ.partial_honest p₀ hp₀D 0 (by simp)
        have hm1 : m = 1 := by
          have h1 : PSet.card (fun z => decide (z = p₀)) ≤ PSet.card D :=
            PSet.card_mono fun z hz => by have := of_decide_eq_true hz; subst this; exact hp₀D
          rw [PSet.card_singleton] at h1; have hD := hσ.card_D; omega
        refine strictMajorityOn_eq_of_bad (bad := PSet.union B T) (fun l₁ hSl₁ hnot => ?_) ?_
        · have hne : l₁ ≠ p₀ := by unfold PSet.sdiff PSet.univ PSet.insert PSet.ofList at hSl₁; simpa using hSl₁
          have ⟨hl₁B, hl₁T⟩ := Bool.or_eq_false_iff.mp hnot
          have hl₁D : D l₁ = false := by
            cases h : D l₁
            · rfl
            · exfalso
              have her := PSet.card_erase hp₀D
              have h1 : PSet.card (fun z => decide (z = l₁)) ≤ PSet.card (PSet.erase D p₀) :=
                PSet.card_mono fun z hz => by have := of_decide_eq_true hz; subst this; simp [PSet.erase, h, hne]
              rw [PSet.card_singleton] at h1; have hD := hσ.card_D; omega
          rw [hv1 σ B D hσ p l₁ hne hl₁B (Or.inl hl₁D)]
          exact hrel [] rfl rfl l₁ hl₁T
        · have h1 : PSet.card (PSet.inter (PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList []))) (PSet.union B T)) ≤ PSet.card (PSet.union B T) :=
            PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
          have h2 := PSet.card_union_le B T; have hB := hσ.card_B; omega
  refine ⟨fun σ B D hσ hp₀ p _ => hval σ B D hσ hp₀ p, ?_⟩
  intro σ B D hσ p _ q _
  cases hp₀B : B p₀
  · rw [hval σ B D hσ hp₀B p, hval σ B D hσ hp₀B q]
  · unfold plainLM2BottomAlg
    simp only [omNoSelf, List.nil_append, List.cons_append, List.length_cons, List.length_nil, Nat.le_refl,
      ↓reduceDIte, lastProc_cons, lastProc_nil]
    refine strictMajorityOn_congr fun l₁ hSl₁ => ?_
    have hne : l₁ ≠ p₀ := by unfold PSet.sdiff PSet.univ PSet.insert PSet.ofList at hSl₁; simpa using hSl₁
    cases hl₁B : B l₁
    · rw [hv1 σ B D hσ p l₁ hne hl₁B (Or.inr (Or.inl hp₀B)),
          hv1 σ B D hσ q l₁ hne hl₁B (Or.inr (Or.inl hp₀B))]
    · refine strictMajorityOn_congr fun l₂ hSl₂ => ?_
      have ⟨hl₂_nep₀, hl₂_nel₁⟩ : l₂ ≠ p₀ ∧ l₂ ≠ l₁ := by
        unfold PSet.sdiff PSet.univ PSet.insert PSet.ofList at hSl₂
        simp only [Bool.true_and, Bool.not_eq_true', Bool.or_eq_false_iff,
          List.mem_singleton, decide_eq_false_iff_not] at hSl₂
        exact hSl₂
      have hl₂B : B l₂ = false := by
        cases h : B l₂
        · rfl
        · exfalso
          have h1 := PSet.card_erase hp₀B
          have hl₁e : PSet.erase B p₀ l₁ = true := by simp [PSet.erase, hl₁B, hne]
          have h2 := PSet.card_erase hl₁e
          have h3 : PSet.card (fun z => decide (z = l₂)) ≤ PSet.card (PSet.erase (PSet.erase B p₀) l₁) :=
            PSet.card_mono fun z hz => by
              have := of_decide_eq_true hz; subst this; simp [PSet.erase, h, hl₂_nep₀, hl₂_nel₁]
          rw [PSet.card_singleton] at h3; have hB := hσ.card_B; omega
      rw [hleaf σ B D hσ p l₁ l₂ hl₂B, hleaf σ B D hσ q l₁ l₂ hl₂B]

/-- `b = 2`, `m = 2 ∨ d = 2`: `p₀`-excluding `LM₂` (`P \ {p₀, l₂}`) solves in `4` rounds whenever
`n ≥ max (2m + 2d + 3) (max (2m + 7) (2d + 7))` (covering `(11, 2, 2, 2)`, `(2d + 7, 2, d, 2)`, `(2m + 7, m, 2, 2)`!). -/
def b2ExclP0Alg (bot : V) (p₀ : P) : Algorithm P V 4 :=
  fun _p v =>
    omNoSelf bot p₀ (fun w =>
      if hw : w.length ≤ 2 then
        strictMajorityOn bot (PSet.erase (PSet.erase PSet.univ p₀) (lastProc p₀ w))
          (fun q => v (w ++ [q]) (by simp; omega))
      else bot) 2 []

theorem solvesBA_b2ExclP0Alg {bot : V} {p₀ : P} {m d : Nat}
    (hm : 2 ≤ m) (_hd : 2 ≤ d)
    (hn1 : 2 * m + 2 * d + 3 ≤ FinEnum.card P)
    (hn2 : 2 * m + 7 ≤ FinEnum.card P)
    (hn3 : 2 * d + 7 ≤ FinEnum.card P) :
    SolvesBA p₀ m d 2 4 (b2ExclP0Alg bot p₀) := by
  have hS0 : PSet.card (PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList []))) + 1 = FinEnum.card P := by
    have := PSet.card_sdiff_insert_nodup p₀ [] List.nodup_nil (by simp); simpa using this
  have hS1 : ∀ l₁ : P, l₁ ≠ p₀ →
      PSet.card (PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList [l₁]))) + 2 = FinEnum.card P := by
    intro l₁ hne
    have := PSet.card_sdiff_insert_nodup p₀ [l₁] (by simp) (by simp [hne.symm]); simpa using this
  have hSp0l2 : ∀ l₂ : P, l₂ ≠ p₀ →
      PSet.card (PSet.erase (PSet.erase PSet.univ p₀) l₂) + 2 = FinEnum.card P := by
    intro l₂ hne
    have h1 := PSet.card_erase (A := PSet.univ (P := P)) (y := p₀) rfl
    rw [PSet.card_univ] at h1
    have hl2 : PSet.erase (PSet.univ (P := P)) p₀ l₂ = true := by simp [PSet.erase, PSet.univ, hne]
    have h2 := PSet.card_erase hl2
    omega
  have hleaf : ∀ (σ : Scenario P V) (B D : PSet P), IsScenarioWith p₀ m d 2 4 B D σ →
      ∀ (p l₁ l₂ : P), l₂ ≠ p₀ → B l₂ = false →
      (D l₂ = false ∨ B p₀ = true ∨ D p₀ = true) →
      strictMajorityOn bot (PSet.erase (PSet.erase PSet.univ p₀) l₂)
        (fun q => viewOf σ 4 p [l₁, l₂, q] (by simp)) = σ [l₁, l₂] := by
    intro σ B D hσ p l₁ l₂ hne hl₂B hor
    let S := PSet.erase (PSet.erase PSet.univ p₀) l₂
    change strictMajorityOn bot S _ = σ [l₁, l₂]
    have hSc : PSet.card S + 2 = FinEnum.card P := hSp0l2 l₂ hne
    have heq : (fun q => viewOf σ 4 p [l₁, l₂, q] (by simp)) = (fun q => σ ([l₁, l₂] ++ [q, p])) := by
      funext q; simp [viewOf]
    rw [heq]
    cases hl₂D : D l₂
    · refine strictMajorityOn_eq_of_bad (bad := PSet.union B D) (fun q _ hnot => ?_) ?_
      · have ⟨hqB, hqD⟩ := Bool.or_eq_false_iff.mp hnot
        have hs1 := hσ.correct_honest [l₁, l₂] (by simp) (by simpa using hl₂B) (by simpa using hl₂D) q
        have hs2 := hσ.correct_honest ([l₁, l₂] ++ [q]) (by simp) (by simp [hqB]) (by simp [hqD]) p
        exact (by simpa [List.append_assoc] using hs2 : σ ([l₁, l₂] ++ [q, p]) = σ ([l₁, l₂] ++ [q])).trans hs1
      · have h1 : PSet.card (PSet.inter S (PSet.union B D)) ≤ PSet.card (PSet.union B D) :=
          PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
        have h2 := PSet.card_union_le B D; have hB := hσ.card_B; have hD := hσ.card_D; omega
    · obtain ⟨T, hT, hrel⟩ := hσ.partial_honest l₂ hl₂D 2 (by simp)
      rcases hor with h | hp₀B | hp₀D
      · rw [hl₂D] at h; cases h
      · refine strictMajorityOn_eq_of_bad
          (bad := PSet.union (PSet.union (PSet.erase B p₀) (PSet.erase D l₂)) T) (fun q hSq hnot => ?_) ?_
        · have ⟨hqnp₀, hqnl₂⟩ : q ≠ p₀ ∧ q ≠ l₂ := by
            dsimp only [S, PSet.erase, PSet.univ] at hSq; simp at hSq; exact ⟨hSq.1, hSq.2⟩
          have ⟨h1, hqT⟩ := Bool.or_eq_false_iff.mp hnot
          have ⟨hBe, hDe⟩ := Bool.or_eq_false_iff.mp h1
          have hqB : B q = false := by unfold PSet.erase at hBe; simpa [hqnp₀] using hBe
          have hqD : D q = false := by unfold PSet.erase at hDe; simpa [hqnl₂] using hDe
          have hs1 := hrel [l₁, l₂] rfl rfl q hqT
          have hs2 := hσ.correct_honest ([l₁, l₂] ++ [q]) (by simp) (by simp [hqB]) (by simp [hqD]) p
          exact (by simpa [List.append_assoc] using hs2 : σ ([l₁, l₂] ++ [q, p]) = σ ([l₁, l₂] ++ [q])).trans hs1
        · have h1 : PSet.card (PSet.inter S _) ≤
              PSet.card (PSet.union (PSet.union (PSet.erase B p₀) (PSet.erase D l₂)) T) :=
            PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
          have hu1 := PSet.card_union_le (PSet.union (PSet.erase B p₀) (PSet.erase D l₂)) T
          have hu2 := PSet.card_union_le (PSet.erase B p₀) (PSet.erase D l₂)
          have heB := PSet.card_erase hp₀B
          have heD := PSet.card_erase hl₂D
          have hB := hσ.card_B; have hD := hσ.card_D; omega
      · refine strictMajorityOn_eq_of_bad
          (bad := PSet.union (PSet.union B (PSet.erase (PSet.erase D p₀) l₂)) T) (fun q hSq hnot => ?_) ?_
        · have ⟨hqnp₀, hqnl₂⟩ : q ≠ p₀ ∧ q ≠ l₂ := by
            dsimp only [S, PSet.erase, PSet.univ] at hSq; simp at hSq; exact ⟨hSq.1, hSq.2⟩
          have ⟨h1, hqT⟩ := Bool.or_eq_false_iff.mp hnot
          have ⟨hqB, hDe⟩ := Bool.or_eq_false_iff.mp h1
          have hqD : D q = false := by unfold PSet.erase at hDe; simpa [hqnp₀, hqnl₂] using hDe
          have hs1 := hrel [l₁, l₂] rfl rfl q hqT
          have hs2 := hσ.correct_honest ([l₁, l₂] ++ [q]) (by simp) (by simp [hqB]) (by simp [hqD]) p
          exact (by simpa [List.append_assoc] using hs2 : σ ([l₁, l₂] ++ [q, p]) = σ ([l₁, l₂] ++ [q])).trans hs1
        · have h1 : PSet.card (PSet.inter S _) ≤
              PSet.card (PSet.union (PSet.union B (PSet.erase (PSet.erase D p₀) l₂)) T) :=
            PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
          have hu1 := PSet.card_union_le (PSet.union B (PSet.erase (PSet.erase D p₀) l₂)) T
          have hu2 := PSet.card_union_le B (PSet.erase (PSet.erase D p₀) l₂)
          have heD1 := PSet.card_erase hp₀D
          have hl₂e : PSet.erase D p₀ l₂ = true := by simp [PSet.erase, hl₂D, hne]
          have heD2 := PSet.card_erase hl₂e
          have hB := hσ.card_B; have hD := hσ.card_D; omega
  have hv1 : ∀ (σ : Scenario P V) (B D : PSet P), IsScenarioWith p₀ m d 2 4 B D σ →
      ∀ (p l₁ : P), l₁ ≠ p₀ → B l₁ = false →
      (D l₁ = false ∨ B p₀ = true ∨ D p₀ = true) →
      strictMajorityOn bot (PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList [l₁])))
        (fun l₂ => strictMajorityOn bot (PSet.erase (PSet.erase PSet.univ p₀) l₂)
          (fun q => viewOf σ 4 p [l₁, l₂, q] (by simp))) = σ [l₁] := by
    intro σ B D hσ p l₁ hne hl₁B hor
    let S₁ := PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList [l₁]))
    change strictMajorityOn bot S₁ _ = σ [l₁]
    have hSc : PSet.card S₁ + 2 = FinEnum.card P := hS1 l₁ hne
    rcases hor with hl₁D | hp₀B | hp₀D
    · refine strictMajorityOn_eq_of_bad (bad := PSet.union B D) (fun l₂ hSl₂ hnot => ?_) ?_
      · have hl₂_ne : l₂ ≠ p₀ := by
          dsimp only [S₁, PSet.sdiff, PSet.univ, PSet.insert, PSet.ofList] at hSl₂
          simp only [Bool.true_and, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at hSl₂
          exact hSl₂.1
        have ⟨hl₂B, hl₂D⟩ := Bool.or_eq_false_iff.mp hnot
        rw [hleaf σ B D hσ p l₁ l₂ hl₂_ne hl₂B (Or.inl hl₂D)]
        exact hσ.correct_honest [l₁] (by simp) (by simpa using hl₁B) (by simpa using hl₁D) l₂
      · have h1 : PSet.card (PSet.inter S₁ (PSet.union B D)) ≤ PSet.card (PSet.union B D) :=
          PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
        have h2 := PSet.card_union_le B D; have hB := hσ.card_B; have hD := hσ.card_D; omega
    · cases hl₁D : D l₁
      · refine strictMajorityOn_eq_of_bad (bad := B) (fun l₂ hSl₂ hl₂B => ?_) ?_
        · have hl₂_ne : l₂ ≠ p₀ := by
            dsimp only [S₁, PSet.sdiff, PSet.univ, PSet.insert, PSet.ofList] at hSl₂
            simp only [Bool.true_and, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at hSl₂
            exact hSl₂.1
          rw [hleaf σ B D hσ p l₁ l₂ hl₂_ne hl₂B (Or.inr (Or.inl hp₀B))]
          exact hσ.correct_honest [l₁] (by simp) (by simpa using hl₁B) (by simpa using hl₁D) l₂
        · have h1 : PSet.card (PSet.inter S₁ B) ≤ PSet.card B :=
            PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
          have hB := hσ.card_B; omega
      · obtain ⟨T, hT, hrel⟩ := hσ.partial_honest l₁ hl₁D 1 (by simp)
        refine strictMajorityOn_eq_of_bad (bad := PSet.union B T) (fun l₂ hSl₂ hnot => ?_) ?_
        · have hl₂_ne : l₂ ≠ p₀ := by
            dsimp only [S₁, PSet.sdiff, PSet.univ, PSet.insert, PSet.ofList] at hSl₂
            simp only [Bool.true_and, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at hSl₂
            exact hSl₂.1
          have ⟨hl₂B, hl₂T⟩ := Bool.or_eq_false_iff.mp hnot
          rw [hleaf σ B D hσ p l₁ l₂ hl₂_ne hl₂B (Or.inr (Or.inl hp₀B))]
          exact hrel [l₁] rfl rfl l₂ hl₂T
        · have h1 : PSet.card (PSet.inter S₁ (PSet.union B T)) ≤ PSet.card (PSet.union B T) :=
            PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
          have h2 := PSet.card_union_le B T; have hB := hσ.card_B; omega
    · cases hl₁D : D l₁
      · refine strictMajorityOn_eq_of_bad (bad := B) (fun l₂ hSl₂ hl₂B => ?_) ?_
        · have hl₂_ne : l₂ ≠ p₀ := by
            dsimp only [S₁, PSet.sdiff, PSet.univ, PSet.insert, PSet.ofList] at hSl₂
            simp only [Bool.true_and, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at hSl₂
            exact hSl₂.1
          rw [hleaf σ B D hσ p l₁ l₂ hl₂_ne hl₂B (Or.inr (Or.inr hp₀D))]
          exact hσ.correct_honest [l₁] (by simp) (by simpa using hl₁B) (by simpa using hl₁D) l₂
        · have h1 : PSet.card (PSet.inter S₁ B) ≤ PSet.card B :=
            PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
          have hB := hσ.card_B; omega
      · obtain ⟨T, hT, hrel⟩ := hσ.partial_honest l₁ hl₁D 1 (by simp)
        refine strictMajorityOn_eq_of_bad (bad := PSet.union B T) (fun l₂ hSl₂ hnot => ?_) ?_
        · have hl₂_ne : l₂ ≠ p₀ := by
            dsimp only [S₁, PSet.sdiff, PSet.univ, PSet.insert, PSet.ofList] at hSl₂
            simp only [Bool.true_and, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at hSl₂
            exact hSl₂.1
          have ⟨hl₂B, hl₂T⟩ := Bool.or_eq_false_iff.mp hnot
          rw [hleaf σ B D hσ p l₁ l₂ hl₂_ne hl₂B (Or.inr (Or.inr hp₀D))]
          exact hrel [l₁] rfl rfl l₂ hl₂T
        · have h1 : PSet.card (PSet.inter S₁ (PSet.union B T)) ≤ PSet.card (PSet.union B T) :=
            PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
          have h2 := PSet.card_union_le B T; have hB := hσ.card_B; omega
  have hval : ∀ (σ : Scenario P V) (B D : PSet P), IsScenarioWith p₀ m d 2 4 B D σ →
      B p₀ = false → ∀ p : P, b2ExclP0Alg bot p₀ p (viewOf σ 4 p) = σ [] := by
    intro σ B D hσ hp₀ p
    unfold b2ExclP0Alg
    simp only [omNoSelf, List.nil_append, List.cons_append, List.length_cons, List.length_nil, Nat.le_refl,
      ↓reduceDIte, lastProc_cons, lastProc_nil]
    cases hp₀D : D p₀
    · refine strictMajorityOn_eq_of_bad (bad := PSet.union B D) (fun l₁ hSl₁ hnot => ?_) ?_
      · have hne : l₁ ≠ p₀ := by unfold PSet.sdiff PSet.univ PSet.insert PSet.ofList at hSl₁; simpa using hSl₁
        have ⟨hl₁B, hl₁D⟩ := Bool.or_eq_false_iff.mp hnot
        rw [hv1 σ B D hσ p l₁ hne hl₁B (Or.inl hl₁D)]
        exact hσ.correct_honest [] (by simp) hp₀ hp₀D l₁
      · have h1 : PSet.card (PSet.inter (PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList []))) (PSet.union B D)) ≤ PSet.card (PSet.union B D) :=
          PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
        have h2 := PSet.card_union_le B D; have hB := hσ.card_B; have hD := hσ.card_D; omega
    · obtain ⟨T, hT, hrel⟩ := hσ.partial_honest p₀ hp₀D 0 (by simp)
      refine strictMajorityOn_eq_of_bad (bad := PSet.union B T) (fun l₁ hSl₁ hnot => ?_) ?_
      · have hne : l₁ ≠ p₀ := by unfold PSet.sdiff PSet.univ PSet.insert PSet.ofList at hSl₁; simpa using hSl₁
        have ⟨hl₁B, hl₁T⟩ := Bool.or_eq_false_iff.mp hnot
        rw [hv1 σ B D hσ p l₁ hne hl₁B (Or.inr (Or.inr hp₀D))]
        exact hrel [] rfl rfl l₁ hl₁T
      · have h1 : PSet.card (PSet.inter (PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList []))) (PSet.union B T)) ≤ PSet.card (PSet.union B T) :=
          PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
        have h2 := PSet.card_union_le B T; have hB := hσ.card_B; omega
  refine ⟨fun σ B D hσ hp₀ p _ => hval σ B D hσ hp₀ p, ?_⟩
  intro σ B D hσ p _ q _
  cases hp₀B : B p₀
  · rw [hval σ B D hσ hp₀B p, hval σ B D hσ hp₀B q]
  · unfold b2ExclP0Alg
    simp only [omNoSelf, List.nil_append, List.cons_append, List.length_cons, List.length_nil, Nat.le_refl,
      ↓reduceDIte, lastProc_cons, lastProc_nil]
    refine strictMajorityOn_congr fun l₁ hSl₁ => ?_
    have hne : l₁ ≠ p₀ := by unfold PSet.sdiff PSet.univ PSet.insert PSet.ofList at hSl₁; simpa using hSl₁
    cases hl₁B : B l₁
    · rw [hv1 σ B D hσ p l₁ hne hl₁B (Or.inr (Or.inl hp₀B)),
          hv1 σ B D hσ q l₁ hne hl₁B (Or.inr (Or.inl hp₀B))]
    · refine strictMajorityOn_congr fun l₂ hSl₂ => ?_
      have ⟨hl₂_nep₀, hl₂_nel₁⟩ : l₂ ≠ p₀ ∧ l₂ ≠ l₁ := by
        unfold PSet.sdiff PSet.univ PSet.insert PSet.ofList at hSl₂
        simp only [Bool.true_and, Bool.not_eq_true', Bool.or_eq_false_iff,
          List.mem_singleton, decide_eq_false_iff_not] at hSl₂
        exact hSl₂
      have hl₂B : B l₂ = false := by
        cases h : B l₂
        · rfl
        · exfalso
          have h1 := PSet.card_erase hp₀B
          have hl₁e : PSet.erase B p₀ l₁ = true := by simp [PSet.erase, hl₁B, hne]
          have h2 := PSet.card_erase hl₁e
          have h3 : PSet.card (fun z => decide (z = l₂)) ≤ PSet.card (PSet.erase (PSet.erase B p₀) l₁) :=
            PSet.card_mono fun z hz => by
              have := of_decide_eq_true hz; subst this; simp [PSet.erase, h, hl₂_nep₀, hl₂_nel₁]
          rw [PSet.card_singleton] at h3; have hB := hσ.card_B; omega
      rw [hleaf σ B D hσ p l₁ l₂ hl₂_nep₀ hl₂B (Or.inr (Or.inl hp₀B)),
          hleaf σ B D hσ q l₁ l₂ hl₂_nep₀ hl₂B (Or.inr (Or.inl hp₀B))]

/-- **Theorem D (`b = 0`)**: Exact 2-round characterization for all `m, d ≥ 1`, `n ≥ 2`. -/
theorem solvableBA_b_add_two_iff_b0 {p₀ : P} {m d : Nat} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hn2 : 2 ≤ FinEnum.card P) {v₀ v₁ : V} (hne : v₀ ≠ v₁) :
    SolvableBAIn P V p₀ m d 0 2 ↔
      resilienceBound m d 0 < FinEnum.card P ∧ 2 * m + 2 * d ≤ FinEnum.card P := by
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨?_, ?_⟩
    · rw [resilienceBound_lt_iff]
      refine ⟨?_, ?_, by omega⟩
      · by_cases h : 2 * m + d + 2 * 0 < FinEnum.card P; · exact h
        · exfalso; exact not_solvesBA_of_le_two_m_add_d_add_two_b hm hd hn2 (by omega) hne F hF
      · by_cases h : 2 * d + m + 2 * 0 < FinEnum.card P; · exact h
        · exfalso; exact not_solvesBA_of_le_two_d_add_m_add_two_b hm hd hn2 (by omega) hne F hF
    · by_cases h : 2 * m + 2 * d ≤ FinEnum.card P; · exact h
      · exfalso; exact not_solvesBA_b_add_two_of_lt_two_m_add_two_d_add_b hm hd hn2 (by omega) hne F hF
  · rintro ⟨_, h2m2d⟩
    exact ⟨plainLM2BottomAlg v₀ p₀ 0, solvesBA_b0_two_rounds h2m2d hn2⟩

/-- **Theorem D (`b = 1`)**: Exact 3-round characterization for ALL `m, d ≥ 1`, `n ≥ 3`:
solvable in `3` rounds **if and only if** `resilienceBound m d 1 < n ∧ 2m + 2d + 1 ≤ n`! -/
theorem solvableBA_b_add_two_iff_b1 {p₀ : P} {m d : Nat} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hn3 : 3 ≤ FinEnum.card P) {v₀ v₁ : V} (hne : v₀ ≠ v₁) :
    SolvableBAIn P V p₀ m d 1 3 ↔
      resilienceBound m d 1 < FinEnum.card P ∧ 2 * m + 2 * d + 1 ≤ FinEnum.card P := by
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨?_, ?_⟩
    · rw [resilienceBound_lt_iff]
      refine ⟨?_, ?_, ?_⟩
      · by_cases h : 2 * m + d + 2 * 1 < FinEnum.card P; · exact h
        · exfalso; exact not_solvesBA_of_le_two_m_add_d_add_two_b hm hd (by omega) (by omega) hne F hF
      · by_cases h : 2 * d + m + 2 * 1 < FinEnum.card P; · exact h
        · exfalso; exact not_solvesBA_of_le_two_d_add_m_add_two_b hm hd (by omega) (by omega) hne F hF
      · by_cases h : 3 * 1 < FinEnum.card P; · exact h
        · exfalso; exact not_solvesBA_of_le_three_b hn3 (by omega) hne F hF
    · by_cases h : 2 * m + 2 * d + 1 ≤ FinEnum.card P; · exact h
      · exfalso; exact not_solvesBA_b_add_two_of_lt_two_m_add_two_d_add_b hm hd (by omega) (by omega) hne F hF
  · rintro ⟨hres, h2m2d1⟩
    have ⟨h2md, h2dm, h3b⟩ := resilienceBound_lt_iff.mp hres
    by_cases hbig : 2 ≤ m ∧ 2 ≤ d
    · exact ⟨ancExclAlg v₀ p₀ 1, solvesBA_ancExclAlg hbig.1 hbig.2 h2m2d1⟩
    · have hfrb : fastRoundBound m d 1 ≤ FinEnum.card P := by
        rw [fastRoundBound_le_iff]; omega
      exact ⟨plainLM2BottomAlg v₀ p₀ 1, solvesBA_b1_fastRoundBound hfrb⟩

/-- **Theorem D (`b = 2`)**: Exact 4-round characterization for ALL `m, d ≥ 1`, `n ≥ 3`:
solvable in `4` rounds **if and only if** `resilienceBound m d 2 < n ∧ 2m + 2d + 2 ≤ n`! -/
theorem solvableBA_b_add_two_iff_b2 {p₀ : P} {m d : Nat} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hn3 : 3 ≤ FinEnum.card P) {v₀ v₁ : V} (hne : v₀ ≠ v₁) :
    SolvableBAIn P V p₀ m d 2 4 ↔
      resilienceBound m d 2 < FinEnum.card P ∧ 2 * m + 2 * d + 2 ≤ FinEnum.card P := by
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨?_, ?_⟩
    · rw [resilienceBound_lt_iff]
      refine ⟨?_, ?_, ?_⟩
      · by_cases h : 2 * m + d + 2 * 2 < FinEnum.card P; · exact h
        · exfalso; exact not_solvesBA_of_le_two_m_add_d_add_two_b hm hd (by omega) (by omega) hne F hF
      · by_cases h : 2 * d + m + 2 * 2 < FinEnum.card P; · exact h
        · exfalso; exact not_solvesBA_of_le_two_d_add_m_add_two_b hm hd (by omega) (by omega) hne F hF
      · by_cases h : 3 * 2 < FinEnum.card P; · exact h
        · exfalso; exact not_solvesBA_of_le_three_b hn3 (by omega) hne F hF
    · by_cases h : 2 * m + 2 * d + 2 ≤ FinEnum.card P; · exact h
      · exfalso; exact not_solvesBA_b_add_two_of_lt_two_m_add_two_d_add_b hm hd (by omega) (by omega) hne F hF
  · rintro ⟨hres, h2m2d2⟩
    have ⟨h2md, h2dm, h3b⟩ := resilienceBound_lt_iff.mp hres
    by_cases hge3 : 3 ≤ m ∧ 3 ≤ d
    · exact ⟨ancExclAlg v₀ p₀ 2, solvesBA_ancExclAlg hge3.1 hge3.2 h2m2d2⟩
    · by_cases hge2 : 2 ≤ m ∧ 2 ≤ d
      · exact ⟨b2ExclP0Alg v₀ p₀, solvesBA_b2ExclP0Alg hge2.1 hge2.2 (by omega) (by omega) (by omega)⟩
      · have hfrb : fastRoundBound m d 2 ≤ FinEnum.card P := by
          rw [fastRoundBound_le_iff]; omega
        exact ⟨plainLM2BottomAlg v₀ p₀ 2, solvesBA_b2_fastRoundBound hfrb⟩

/-- Concrete disproofs of necessity of `fastRoundBound` (`2m + 2d + 2b ≤ n`):
`(9, 2, 2, 1)` in 3 rounds, `(11, 2, 2, 2)` in 4 rounds, `(14, 3, 3, 2)` in 4 rounds! -/
theorem fastRoundBound_not_necessary_witnesses :
    (FinEnum.card (Fin 9) < fastRoundBound 2 2 1 ∧ SolvableBAIn (Fin 9) Bool 0 2 2 1 3) ∧
    (FinEnum.card (Fin 11) < fastRoundBound 2 2 2 ∧ SolvableBAIn (Fin 11) Bool 0 2 2 2 4) ∧
    (FinEnum.card (Fin 14) < fastRoundBound 3 3 2 ∧ SolvableBAIn (Fin 14) Bool 0 3 3 2 4) := by
  refine ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩⟩
  · exact (solvableBA_b_add_two_iff_b1 (p₀ := (0 : Fin 9)) (v₀ := false) (v₁ := true)
      (by decide) (by decide) (by decide) (by decide)).mpr (by decide)
  · exact (solvableBA_b_add_two_iff_b2 (p₀ := (0 : Fin 11)) (v₀ := false) (v₁ := true)
      (by decide) (by decide) (by decide) (by decide)).mpr (by decide)
  · exact (solvableBA_b_add_two_iff_b2 (p₀ := (0 : Fin 14)) (v₀ := false) (v₁ := true)
      (by decide) (by decide) (by decide) (by decide)).mpr (by decide)

/-! ### Section 5: `OM(b) ∘ LM₃_bottom` (`b + 3` Rounds) and Exact Three-Way Phase Transition at `(n, b + 2, b + 2, b)` -/

private theorem lm3_inner_correct {p₀ : P} {m d b k : Nat} {B D : PSet P} {σ : Scenario P V}
    {pref : List P} (hσ : IsScenarioWith p₀ m d b k B D σ)
    (hn : resilienceBound m d b < FinEnum.card P) (hdpos : 1 ≤ d)
    (hlen : pref.length + 3 ≤ k) (p : P) {p₁ : P} (hp₁B : B p₁ = false) (hp₁D : D p₁ = false) :
    uniqueAtLeastOn (PSet.erase PSet.univ p₁) (fun p₂ => σ (pref ++ [p₁, p₂, p]))
      (FinEnum.card P - m - b - 1) = some (σ (pref ++ [p₁])) := by
  have ⟨h2md, h2dm, h3b⟩ := resilienceBound_lt_iff.mp hn
  have her : PSet.card (PSet.erase PSet.univ p₁) + 1 = FinEnum.card P := by
    have h := PSet.card_erase (A := PSet.univ (P := P)) (y := p₁) rfl
    rwa [PSet.card_univ] at h
  refine uniqueAtLeastOn_eq_some_of_gt_half (by omega) ?_
  have hsub : PSet.card (PSet.sdiff (PSet.erase PSet.univ p₁) (PSet.union B D)) ≤
      PSet.card (fun p₂ => PSet.erase PSet.univ p₁ p₂ &&
        decide (σ (pref ++ [p₁, p₂, p]) = σ (pref ++ [p₁]))) :=
    PSet.card_mono fun p₂ hp₂ => by
      unfold PSet.sdiff at hp₂
      have ⟨h1, h2⟩ := Bool.and_eq_true .. |>.mp hp₂
      have ⟨hp₂B, hp₂D⟩ := Bool.or_eq_false_iff.mp (Bool.not_eq_true' .. |>.mp h2)
      have hs1 : σ (pref ++ [p₁, p₂]) = σ (pref ++ [p₁]) := by
        have h := hσ.correct_honest (pref ++ [p₁]) (by simp; omega) (by simpa using hp₁B) (by simpa using hp₁D) p₂
        simpa [List.append_assoc] using h
      have hs2 : σ (pref ++ [p₁, p₂, p]) = σ (pref ++ [p₁, p₂]) := by
        have h := hσ.correct_honest ((pref ++ [p₁]) ++ [p₂]) (by simp; omega)
          (by rw [lastProc_append_singleton]; exact hp₂B)
          (by rw [lastProc_append_singleton]; exact hp₂D) p
        simpa [List.append_assoc] using h
      simp [h1, hs2.trans hs1]
  have hpart := PSet.card_partition (PSet.erase PSet.univ p₁) (PSet.union B D)
  have hinter : PSet.card (PSet.inter (PSet.erase PSet.univ p₁) (PSet.union B D)) ≤
      PSet.card (PSet.union B D) := PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
  have hu := PSet.card_union_le B D; have hB := hσ.card_B; have hD := hσ.card_D
  omega

private theorem lm3_inner_dfaulty {p₀ : P} {m d b k : Nat} {B D : PSet P} {σ : Scenario P V}
    {pref : List P} (hσ : IsScenarioWith p₀ m d b k B D σ)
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
    have hsub : PSet.card (fun p₂ => PSet.erase PSet.univ p₁ p₂ && decide (σ (pref ++ [p₁, p₂, p]) = w)) ≤
        PSet.card (PSet.union (PSet.union B (PSet.erase D p₁)) T) :=
      PSet.card_mono fun p₂ hp₂ => by
        have ⟨h1, h2⟩ := Bool.and_eq_true .. |>.mp hp₂
        have hp₂ne : p₂ ≠ p₁ := by unfold PSet.erase PSet.univ at h1; simpa using h1
        have hw2 : σ (pref ++ [p₁, p₂, p]) = w := of_decide_eq_true h2
        cases hres : PSet.union (PSet.union B (PSet.erase D p₁)) T p₂
        · exfalso
          have ⟨hBD, hp₂T⟩ := Bool.or_eq_false_iff.mp hres
          have ⟨hp₂B, hp₂De⟩ := Bool.or_eq_false_iff.mp hBD
          have hp₂D : D p₂ = false := by unfold PSet.erase at hp₂De; simpa [hp₂ne] using hp₂De
          have hs1 : σ (pref ++ [p₁, p₂]) = σ (pref ++ [p₁]) := by
            have h := hrel (pref ++ [p₁]) (by simp) (by simp) p₂ hp₂T
            simpa [List.append_assoc] using h
          have hs2 : σ (pref ++ [p₁, p₂, p]) = σ (pref ++ [p₁, p₂]) := by
            have h := hσ.correct_honest ((pref ++ [p₁]) ++ [p₂]) (by simp; omega)
              (by rw [lastProc_append_singleton]; exact hp₂B)
              (by rw [lastProc_append_singleton]; exact hp₂D) p
            simpa [List.append_assoc] using h
          exact hEq (hw2.symm.trans (hs2.trans hs1))
        · rfl
    have hu1 := PSet.card_union_le (PSet.union B (PSet.erase D p₁)) T
    have hu2 := PSet.card_union_le B (PSet.erase D p₁)
    have hDer := PSet.card_erase hp₁D
    have hB := hσ.card_B; have hD := hσ.card_D
    omega

/-- `lemma_lm3_step_valid` (for `d ≥ 1`, `resilienceBound m d b < n`). -/
theorem lemma_lm3_step_valid {bot : V} {p₀ : P} {m d b k : Nat} {B D : PSet P}
    {σ : Scenario P V} {pref : List P} (hσ : IsScenarioWith p₀ m d b k B D σ)
    (hn : resilienceBound m d b < FinEnum.card P) (hdpos : 1 ≤ d)
    (hlen : pref.length + 3 ≤ k) (hpB : B (lastProc p₀ pref) = false) (p : P) :
    lm3Step bot m b (lastProc p₀ pref) (fun p₁ p₂ => σ (pref ++ [p₁, p₂, p])) = σ pref := by
  have ⟨h2md, h2dm, h3b⟩ := resilienceBound_lt_iff.mp hn
  let x := lastProc p₀ pref
  let S := PSet.erase PSet.univ x
  let g : P → Option V := fun p₁ =>
    uniqueAtLeastOn (PSet.erase PSet.univ p₁) (fun p₂ => σ (pref ++ [p₁, p₂, p]))
      (FinEnum.card P - m - b - 1)
  change strictMajorityOptionOn bot S g = σ pref
  refine strictMajorityOptionOn_eq_of_good_gt_bad ?_
  have hScard : PSet.card S + 1 = FinEnum.card P := by
    have h := PSet.card_erase (A := PSet.univ (P := P)) (y := x) rfl
    rwa [PSet.card_univ] at h
  cases hxD : D x
  · have hgood : PSet.card (PSet.sdiff S (PSet.union B D)) ≤
        PSet.card (fun p₁ => S p₁ && decide (g p₁ = some (σ pref))) :=
      PSet.card_mono fun p₁ hp₁ => by
        unfold PSet.sdiff at hp₁
        have ⟨hSp₁, hnot⟩ := Bool.and_eq_true .. |>.mp hp₁
        have ⟨hp₁B, hp₁D⟩ := Bool.or_eq_false_iff.mp (Bool.not_eq_true' .. |>.mp hnot)
        have h1 : g p₁ = some (σ (pref ++ [p₁])) := lm3_inner_correct hσ hn hdpos hlen p hp₁B hp₁D
        have h2 : σ (pref ++ [p₁]) = σ pref := hσ.correct_honest pref (by omega) hpB hxD p₁
        simp [hSp₁, h1, h2]
    have hbad : PSet.card (fun p₁ => S p₁ && (g p₁).isSome && decide (g p₁ ≠ some (σ pref))) ≤ PSet.card B :=
      PSet.card_mono fun p₁ hp₁ => by
        have ⟨h1, hne⟩ := Bool.and_eq_true .. |>.mp hp₁
        have ⟨_, hsome⟩ := Bool.and_eq_true .. |>.mp h1
        have hne' : g p₁ ≠ some (σ pref) := of_decide_eq_true hne
        cases hp₁B : B p₁
        · exfalso
          have hrel1 : σ (pref ++ [p₁]) = σ pref := hσ.correct_honest pref (by omega) hpB hxD p₁
          cases hp₁D : D p₁
          · have hEq := lm3_inner_correct hσ hn hdpos hlen p hp₁B hp₁D
            rw [hrel1] at hEq; exact hne' hEq
          · cases hg : g p₁ with
            | none => rw [hg] at hsome; cases hsome
            | some w =>
              have hw := lm3_inner_dfaulty hσ hn hlen p hp₁D hg
              exact hne' (by rw [hg, hw, hrel1])
        · rfl
    have hpart := PSet.card_partition S (PSet.union B D)
    have hinter : PSet.card (PSet.inter S (PSet.union B D)) ≤ PSet.card (PSet.union B D) :=
      PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
    have hu := PSet.card_union_le B D; have hB := hσ.card_B; have hD := hσ.card_D; omega
  · obtain ⟨T₀, hT₀, hrel₀⟩ := hσ.partial_honest x hxD pref.length (by omega)
    have hgood : PSet.card (PSet.sdiff PSet.univ (PSet.union (PSet.union B D) T₀)) ≤
        PSet.card (fun p₁ => S p₁ && decide (g p₁ = some (σ pref))) :=
      PSet.card_mono fun p₁ hp₁ => by
        unfold PSet.sdiff PSet.univ at hp₁
        have hnot := Bool.not_eq_true' .. |>.mp (Bool.and_eq_true .. |>.mp hp₁).2
        have ⟨hBD, hp₁T⟩ := Bool.or_eq_false_iff.mp hnot
        have ⟨hp₁B, hp₁D⟩ := Bool.or_eq_false_iff.mp hBD
        have hp₁x : p₁ ≠ x := fun he => by subst he; rw [hxD] at hp₁D; cases hp₁D
        have h1 : g p₁ = some (σ (pref ++ [p₁])) := lm3_inner_correct hσ hn hdpos hlen p hp₁B hp₁D
        have h2 : σ (pref ++ [p₁]) = σ pref := hrel₀ pref rfl rfl p₁ hp₁T
        simp [S, PSet.erase, PSet.univ, hp₁x, h1, h2]
    have hbad : PSet.card (fun p₁ => S p₁ && (g p₁).isSome && decide (g p₁ ≠ some (σ pref))) ≤
        PSet.card (PSet.union B T₀) :=
      PSet.card_mono fun p₁ hp₁ => by
        have ⟨h1, hne⟩ := Bool.and_eq_true .. |>.mp hp₁
        have ⟨_, hsome⟩ := Bool.and_eq_true .. |>.mp h1
        have hne' : g p₁ ≠ some (σ pref) := of_decide_eq_true hne
        cases hres : PSet.union B T₀ p₁
        · exfalso
          have ⟨hp₁B, hp₁T⟩ := Bool.or_eq_false_iff.mp hres
          have hrel1 : σ (pref ++ [p₁]) = σ pref := hrel₀ pref rfl rfl p₁ hp₁T
          cases hp₁D : D p₁
          · have hEq := lm3_inner_correct hσ hn hdpos hlen p hp₁B hp₁D
            rw [hrel1] at hEq; exact hne' hEq
          · cases hg : g p₁ with
            | none => rw [hg] at hsome; cases hsome
            | some w =>
              have hw := lm3_inner_dfaulty hσ hn hlen p hp₁D hg
              exact hne' (by rw [hg, hw, hrel1])
        · rfl
    have hpart := PSet.card_partition (PSet.univ (P := P)) (PSet.union (PSet.union B D) T₀)
    rw [PSet.card_univ] at hpart
    have hinter : PSet.card (PSet.inter PSet.univ (PSet.union (PSet.union B D) T₀)) ≤
        PSet.card (PSet.union (PSet.union B D) T₀) :=
      PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
    have hu1 := PSet.card_union_le (PSet.union B D) T₀
    have hu2 := PSet.card_union_le B D
    have hu3 := PSet.card_union_le B T₀
    have hB := hσ.card_B; have hD := hσ.card_D; omega

/-- `(b + 3)`-round algorithm `omNoSelf(b) ∘ LM₃_bottom`. -/
def lm3BottomOMAlg (bot : V) (m b : Nat) (p₀ : P) : Algorithm P V (b + 3) :=
  fun _p v =>
    omNoSelf bot p₀ (fun w =>
      if hw : w.length ≤ b then
        lm3Step bot m b (lastProc p₀ w) (fun q₁ q₂ => v (w ++ [q₁, q₂]) (by simp; omega))
      else bot) b []

/-- `omNoSelf(b) ∘ LM₃_bottom` solves `(n, m, d, b)`-BA in `b + 3` rounds whenever
`resilienceBound m d b < n`, `d ≥ 1`, and `3 * b + 2 * d < n`. -/
theorem solvesBA_lm3BottomOMAlg {bot : V} {p₀ : P} {m d b : Nat}
    (hn : resilienceBound m d b < FinEnum.card P) (hdpos : 1 ≤ d)
    (h3b2d : 3 * b + 2 * d < FinEnum.card P) :
    SolvesBA p₀ m d b (b + 3) (lm3BottomOMAlg bot m b p₀) := by
  have hV : ∀ (σ : Scenario P V) (B D : PSet P), IsScenarioWith p₀ m d b (b + 3) B D σ →
      ∀ (p : P) (r : Nat) (w : List P), w.Nodup → p₀ ∉ w → w.length + r = b →
      B (lastProc p₀ w) = false →
      omNoSelf bot p₀ (fun u => if hu : u.length ≤ b then
          lm3Step bot m b (lastProc p₀ u) (fun q₁ q₂ => viewOf σ (b + 3) p (u ++ [q₁, q₂]) (by simp; omega))
          else bot) r w = σ w := by
    intro σ B D hσ p r
    induction r with
    | zero =>
      intro w _ _ hlen hxB
      simp only [omNoSelf, show w.length ≤ b by omega, ↓reduceDIte, viewOf]
      have heq : (fun q₁ q₂ => σ (w ++ [q₁, q₂] ++ [p])) = (fun q₁ q₂ => σ (w ++ [q₁, q₂, p])) := by
        funext q₁ q₂; simp [List.append_assoc]
      rw [heq]
      exact lemma_lm3_step_valid hσ hn hdpos (by omega) hxB p
    | succ r ih =>
      intro w hnd hp₀ hlen hxB
      unfold omNoSelf
      let S := PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList w))
      change strictMajorityOn bot S _ = σ w
      have hScard : PSet.card S + w.length + 1 = FinEnum.card P :=
        PSet.card_sdiff_insert_nodup p₀ w hnd hp₀
      cases hxD : D (lastProc p₀ w)
      · refine strictMajorityOn_eq_of_bad (bad := B) (fun l hSl hlB => ?_) ?_
        · have ⟨hnd', hp₀'⟩ := append_nodup_of_mem_S hnd hp₀ hSl
          rw [ih (w ++ [l]) hnd' hp₀' (by simp; omega) (by simpa using hlB)]
          exact hσ.correct_honest w (by omega) hxB hxD l
        · have h1 : PSet.card (PSet.inter S B) ≤ PSet.card B :=
            PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
          have hB := hσ.card_B; omega
      · obtain ⟨T, hT, hrel⟩ := hσ.partial_honest (lastProc p₀ w) hxD w.length (by omega)
        refine strictMajorityOn_eq_of_bad (bad := PSet.union B T) (fun l hSl hnot => ?_) ?_
        · have ⟨hnd', hp₀'⟩ := append_nodup_of_mem_S hnd hp₀ hSl
          have ⟨hlB, hlT⟩ := Bool.or_eq_false_iff.mp hnot
          rw [ih (w ++ [l]) hnd' hp₀' (by simp; omega) (by simpa using hlB)]
          exact hrel w rfl rfl l hlT
        · have h1 : PSet.card (PSet.inter S (PSet.union B T)) ≤ PSet.card (PSet.union B T) :=
            PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
          have h2 := PSet.card_union_le B T; have hB := hσ.card_B; omega
  have hA : ∀ (σ : Scenario P V) (B D : PSet P), IsScenarioWith p₀ m d b (b + 3) B D σ →
      ∀ (p q : P) (r : Nat) (w : List P), w.Nodup → p₀ ∉ w → w.length + r = b →
      (∀ z, PSet.insert p₀ (PSet.ofList w) z = true → B z = true) →
      omNoSelf bot p₀ (fun u => if hu : u.length ≤ b then
          lm3Step bot m b (lastProc p₀ u) (fun q₁ q₂ => viewOf σ (b + 3) p (u ++ [q₁, q₂]) (by simp; omega))
          else bot) r w =
      omNoSelf bot p₀ (fun u => if hu : u.length ≤ b then
          lm3Step bot m b (lastProc p₀ u) (fun q₁ q₂ => viewOf σ (b + 3) q (u ++ [q₁, q₂]) (by simp; omega))
          else bot) r w := by
    intro σ B D hσ p q r
    induction r with
    | zero =>
      intro w hnd hp₀ hlen hancB
      exfalso
      have h1 : PSet.card (PSet.insert p₀ (PSet.ofList w)) ≤ PSet.card B := PSet.card_mono hancB
      have hnot : PSet.ofList w p₀ = false := by simp [PSet.ofList, hp₀]
      rw [PSet.card_insert_of_false hnot, PSet.card_ofList_nodup w hnd] at h1
      have hB := hσ.card_B; omega
    | succ r ih =>
      intro w hnd hp₀ hlen hancB
      unfold omNoSelf
      refine strictMajorityOn_congr fun l hSl => ?_
      have ⟨hnd', hp₀'⟩ := append_nodup_of_mem_S hnd hp₀ hSl
      cases hlB : B l
      · rw [hV σ B D hσ p r (w ++ [l]) hnd' hp₀' (by simp; omega) (by simpa using hlB),
            hV σ B D hσ q r (w ++ [l]) hnd' hp₀' (by simp; omega) (by simpa using hlB)]
      · refine ih (w ++ [l]) hnd' hp₀' (by simp; omega) fun z hz => ?_
        simp only [PSet.insert, PSet.ofList, List.mem_append, List.mem_singleton,
          Bool.or_eq_true, decide_eq_true_eq] at hz
        rcases hz with hzp | (hzw | hzl)
        · rw [hzp]; exact hancB p₀ (by simp [PSet.insert])
        · exact hancB z (by simp [PSet.insert, PSet.ofList, hzw])
        · rw [hzl]; exact hlB
  refine ⟨?_, ?_⟩
  · intro σ B D hσ hp₀ p _
    exact hV σ B D hσ p b [] List.nodup_nil (by simp) (by simp) hp₀
  · intro σ B D hσ p _ q _
    unfold lm3BottomOMAlg
    cases hp₀B : B p₀
    · rw [hV σ B D hσ p b [] List.nodup_nil (by simp) (by simp) hp₀B,
          hV σ B D hσ q b [] List.nodup_nil (by simp) (by simp) hp₀B]
    · exact hA σ B D hσ p q b [] List.nodup_nil (by simp) (by simp) fun z hz => by
        have : z = p₀ := by simpa [PSet.insert, PSet.ofList] using hz
        subst this; exact hp₀B

/-- **Exact Three-Way Phase Transition for EVERY `b ≥ 0` at `m = d = b + 2`**:
- `n ≤ 5b + 6` (`n ≥ 2`): UNSOLVABLE in any number of rounds;
- `n = 5b + 7`: IMPOSSIBLE in `b + 2` rounds, SOLVABLE in `b + 3` rounds (`b + 3` is exact!);
- `n = 5b + 8`: SOLVABLE in `b + 2` rounds (even though `5b + 8 + b = 6b + 8 = fastRoundBound`). -/
theorem exact_phase_transition_b_add_two (b : Nat) {v₀ v₁ : V} (hne : v₀ ≠ v₁) :
    (∀ (n : Nat) (p₀ : Fin n), 2 ≤ n → n ≤ 5 * b + 6 →
      ∀ k, ¬ SolvableBAIn (Fin n) V p₀ (b + 2) (b + 2) b k) ∧
    (∀ (p₀ : Fin (5 * b + 7)),
      ¬ SolvableBAIn (Fin (5 * b + 7)) V p₀ (b + 2) (b + 2) b (b + 2) ∧
        SolvableBAIn (Fin (5 * b + 7)) V p₀ (b + 2) (b + 2) b (b + 3)) ∧
    (∀ (p₀ : Fin (5 * b + 8)),
      FinEnum.card (Fin (5 * b + 8)) + b = fastRoundBound (b + 2) (b + 2) b ∧
      SolvableBAIn (Fin (5 * b + 8)) V p₀ (b + 2) (b + 2) b (b + 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n p₀ hn2 hle k ⟨F, hF⟩
    exact not_solvesBA_of_le_two_m_add_d_add_two_b (by omega) (by omega)
      (by simp; omega) (by simp; omega) hne F hF
  · intro p₀
    refine ⟨?_, ?_⟩
    · rintro ⟨F, hF⟩
      exact not_solvesBA_b_add_two_of_lt_two_m_add_two_d_add_b (by omega) (by omega)
        (by simp) (by simp; omega) hne F hF
    · refine ⟨lm3BottomOMAlg v₀ (b + 2) b p₀, solvesBA_lm3BottomOMAlg ?_ (by omega) ?_⟩
      · rw [resilienceBound_lt_iff]; simp; omega
      · simp; omega
  · intro p₀
    refine ⟨?_, ?_⟩
    · unfold fastRoundBound; simp; omega
    · exact ⟨ancExclAlg v₀ p₀ b, solvesBA_ancExclAlg (by omega) (by omega) (by simp; omega)⟩

end UpperBoundsAndTightness

end LowerBoundProof

#print axioms LowerBoundProof.not_solvesBA_b_add_two_of_lt_two_m_add_two_d_add_b
#print axioms LowerBoundProof.solvesBA_ancExclAlg
#print axioms LowerBoundProof.solvableBA_b_add_two_iff_of_ge
#print axioms LowerBoundProof.solvableBA_b_add_two_iff_b0
#print axioms LowerBoundProof.solvableBA_b_add_two_iff_b1
#print axioms LowerBoundProof.solvableBA_b_add_two_iff_b2
#print axioms LowerBoundProof.fastRoundBound_not_necessary_witnesses
#print axioms LowerBoundProof.exact_phase_transition_b_add_two
