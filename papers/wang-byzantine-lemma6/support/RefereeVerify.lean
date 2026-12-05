/-
Verification of the two-phase protocol over an arbitrary finite enumeration of processes, including an executable check of the 18-process example.
-/

namespace RefereeVerify

universe u v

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

/-! ### Decidable finite subsets of `P` (exact analogue of `Finset P`) -/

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

theorem PSet.card_sdiff_insert_nodup [DecidableEq P] (p₀ : P) (w : List P) (hnd : w.Nodup) (hp₀ : p₀ ∉ w) :
    PSet.card (PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList w))) + w.length + 1 = FinEnum.card P := by
  have hpart := PSet.card_partition (PSet.univ (P := P)) (PSet.insert p₀ (PSet.ofList w))
  rw [PSet.card_univ] at hpart
  have hnot : PSet.ofList w p₀ = false := by simp [PSet.ofList, hp₀]
  have hinter : PSet.card (PSet.inter PSet.univ (PSet.insert p₀ (PSet.ofList w))) = w.length + 1 := by
    have heq : ∀ x, PSet.inter PSet.univ (PSet.insert p₀ (PSet.ofList w)) x =
        PSet.insert p₀ (PSet.ofList w) x := fun x => by simp [PSet.inter, PSet.univ]
    rw [PSet.card_congr heq, PSet.card_insert_of_false hnot, PSet.card_ofList_nodup w hnd]
  omega

theorem PSet.card_sdiff_insert_append_byz [DecidableEq P] (B : PSet P) (p₀ l : P) (w : List P)
    (hl_not : PSet.insert p₀ (PSet.ofList w) l = false) (hlB : B l = true) :
    PSet.card (PSet.sdiff B (PSet.insert p₀ (PSet.ofList (w ++ [l])))) + 1 =
      PSet.card (PSet.sdiff B (PSet.insert p₀ (PSet.ofList w))) := by
  have hmem : PSet.sdiff B (PSet.insert p₀ (PSet.ofList w)) l = true := by
    simp [PSet.sdiff, hlB, hl_not]
  have heq : ∀ x, PSet.sdiff B (PSet.insert p₀ (PSet.ofList (w ++ [l]))) x =
      PSet.erase (PSet.sdiff B (PSet.insert p₀ (PSet.ofList w))) l x := fun x => by
    unfold PSet.sdiff PSet.erase PSet.insert PSet.ofList
    by_cases hxl : x = l <;> simp [hxl]
  rw [PSet.card_congr heq]
  exact PSet.card_erase hmem

theorem PSet.card_sdiff_insert_append_nonByz [DecidableEq P] (B : PSet P) (p₀ l : P) (w : List P)
    (hlB : B l = false) :
    PSet.card (PSet.sdiff B (PSet.insert p₀ (PSet.ofList (w ++ [l])))) =
      PSet.card (PSet.sdiff B (PSet.insert p₀ (PSet.ofList w))) := by
  refine PSet.card_congr fun x => ?_
  unfold PSet.sdiff PSet.insert PSet.ofList
  by_cases hxl : x = l <;> simp [hxl, hlB]

end PSetOps

/-! ### Exact Model Definitions (universe-polymorphic, generic `P`) -/

def fastRoundBound (m d b : Nat) : Nat :=
  max (2 * m + 2 * d) (b + 1) + 2 * b

theorem fastRoundBound_le_iff {n m d b : Nat} :
    fastRoundBound m d b ≤ n ↔ 2 * m + 2 * d + 2 * b ≤ n ∧ 3 * b + 1 ≤ n := by
  unfold fastRoundBound; omega

def lastProc {P : Type u} (p₀ : P) (u : List P) : P := u.getLastD p₀

@[simp] theorem lastProc_nil {P : Type u} (p₀ : P) : lastProc p₀ [] = p₀ := rfl
@[simp] theorem lastProc_append_singleton {P : Type u} (p₀ : P) (u : List P) (q : P) :
    lastProc p₀ (u ++ [q]) = q := by simp [lastProc]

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

/-! ### Computable Voting Helpers (ZERO `Classical.choice`!) -/

section ComputableVoting
variable {P : Type u} {V : Type v} [FinEnum P] [DecidableEq V]

/-- Computable strict majority: scans `FinEnum.elems` for the unique `x ∈ S` whose value `f x`
occurs strictly more than `|S|/2` times. -/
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

def lm2Step [DecidableEq P] (bot : V) (x : P) (g : P → V) : V :=
  strictMajorityOn bot (PSet.erase PSet.univ x) g

theorem lemma_lm2_step_valid [DecidableEq P] {bot : V} {p₀ : P} {m d b k : Nat} {B D : PSet P}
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
                PSet.card_mono fun z hz => by
                  have : z = p₁ := of_decide_eq_true hz; subst this; exact hTp
              rw [PSet.card_singleton] at h1; omega
          exact hrel pref rfl rfl p₁ hT0
      have hs2 : σ (pref ++ [p₁, p]) = σ (pref ++ [p₁]) := by
        cases hp₁D : D p₁
        · have h2 := hσ.correct_honest (pref ++ [p₁]) (by simp; omega)
            (by simp [hp₁B]) (by simp [hp₁D]) p
          simpa [List.append_assoc] using h2
        · obtain ⟨T, hT, hrel⟩ := hσ.partial_honest p₁ hp₁D (pref.length + 1) (by omega)
          have hT0 : T p = false := by
            cases hTp : T p
            · rfl
            · exfalso
              have h1 : PSet.card (fun z => decide (z = p)) ≤ PSet.card T :=
                PSet.card_mono fun z hz => by
                  have : z = p := of_decide_eq_true hz; subst this; exact hTp
              rw [PSet.card_singleton] at h1; omega
          have h2 := hrel (pref ++ [p₁]) (by simp) (by simp) p hT0
          simpa [List.append_assoc] using h2
      exact hs2.trans hs1
    · have hle : PSet.card (PSet.inter (PSet.erase PSet.univ x) B) ≤ PSet.card B :=
        PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
      have hB := hσ.card_B; omega
  · cases hxD : D x
    · refine strictMajorityOn_eq_of_bad (bad := PSet.union B D) (fun p₁ _ hnot => ?_) ?_
      · have h1 : B p₁ = false ∧ D p₁ = false := Bool.or_eq_false_iff.mp hnot
        have hs1 := hσ.correct_honest pref (by omega) hpB hxD p₁
        have hs2 := hσ.correct_honest (pref ++ [p₁]) (by simp; omega)
          (by simp [h1.1]) (by simp [h1.2]) p
        exact (by simpa [List.append_assoc] using hs2 : σ (pref ++ [p₁, p]) = σ (pref ++ [p₁])).trans hs1
      · have hle : PSet.card (PSet.inter (PSet.erase PSet.univ x) (PSet.union B D)) ≤
            PSet.card (PSet.union B D) :=
          PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
        have hu := PSet.card_union_le B D; have hB := hσ.card_B; have hD := hσ.card_D; omega
    · obtain ⟨T₀, hT₀, hrel₀⟩ := hσ.partial_honest x hxD pref.length (by omega)
      refine strictMajorityOn_eq_of_bad
        (bad := PSet.union (PSet.union B (PSet.erase D x)) T₀) (fun p₁ hp₁ hnot => ?_) ?_
      · unfold PSet.erase PSet.univ at hp₁
        have hp₁ne : p₁ ≠ x := of_decide_eq_true (Bool.and_eq_true .. |>.mp hp₁).2
        unfold PSet.union PSet.erase at hnot
        have h1 := Bool.or_eq_false_iff.mp hnot
        have h2 := Bool.or_eq_false_iff.mp h1.1
        have hp₁B : B p₁ = false := h2.1
        have hp₁D : D p₁ = false := by simpa [hp₁ne] using h2.2
        have hs1 := hrel₀ pref rfl rfl p₁ h1.2
        have hs2 := hσ.correct_honest (pref ++ [p₁]) (by simp; omega)
          (by simp [hp₁B]) (by simp [hp₁D]) p
        exact (by simpa [List.append_assoc] using hs2 : σ (pref ++ [p₁, p]) = σ (pref ++ [p₁])).trans hs1
      · have hle : PSet.card (PSet.inter (PSet.erase PSet.univ x)
            (PSet.union (PSet.union B (PSet.erase D x)) T₀)) ≤
            PSet.card (PSet.union (PSet.union B (PSet.erase D x)) T₀) :=
          PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
        have hu1 := PSet.card_union_le (PSet.union B (PSet.erase D x)) T₀
        have hu2 := PSet.card_union_le B (PSet.erase D x)
        have hDer := PSet.card_erase hxD
        have hB := hσ.card_B; have hD := hσ.card_D; omega

/-- Computable `optVote` (ZERO `Classical.choice`!). -/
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
  unfold optVote
  dsimp only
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

theorem optVote_eq_none_of_forall {S : PSet P} {g : P → Option V} {thresh : Nat}
    (h : ∀ v : V, ¬ (PSet.card (fun x => S x && (g x).isSome) <
        2 * PSet.card (fun x => S x && decide (g x = some v)) ∧
        thresh ≤ PSet.card (fun x => S x && decide (g x = some v)))) :
    optVote S g thresh = none := by
  unfold optVote; dsimp only
  cases hfind : (FinEnum.elems (P := P)).find? (fun x =>
    match g x with
    | none => false
    | some w =>
      let cnt := PSet.card (fun y => S y && decide (g y = some w))
      S x && decide (PSet.card (fun z => S z && (g z).isSome) < 2 * cnt) && decide (thresh ≤ cnt)) with
  | none => rfl
  | some x =>
    exfalso
    have hp := List.find?_some hfind
    cases hgx : g x with
    | none => simp [hgx] at hp
    | some w =>
      simp only [hgx, Bool.and_eq_true, decide_eq_true_eq] at hp
      exact h w ⟨hp.1.2, hp.2⟩

theorem optVote_congr {S : PSet P} {g₁ g₂ : P → Option V} {thresh : Nat}
    (h : ∀ x, S x = true → g₁ x = g₂ x) :
    optVote S g₁ thresh = optVote S g₂ thresh := by
  have hact : PSet.card (fun x => S x && (g₁ x).isSome) =
      PSet.card (fun x => S x && (g₂ x).isSome) :=
    PSet.card_congr fun x => by cases hSx : S x <;> simp [hSx, h]
  have hcnt : ∀ v : V, PSet.card (fun x => S x && decide (g₁ x = some v)) =
      PSet.card (fun x => S x && decide (g₂ x = some v)) := fun v =>
    PSet.card_congr fun x => by cases hSx : S x <;> simp [hSx, h]
  cases hres : optVote S g₁ thresh with
  | some v =>
    unfold optVote at hres; dsimp only at hres
    cases hfind : (FinEnum.elems (P := P)).find? (fun x =>
      match g₁ x with
      | none => false
      | some w =>
        let cnt := PSet.card (fun y => S y && decide (g₁ y = some w))
        S x && decide (PSet.card (fun z => S z && (g₁ z).isSome) < 2 * cnt) && decide (thresh ≤ cnt)) with
    | none => simp [hfind] at hres
    | some x =>
      rw [hfind] at hres
      dsimp only at hres
      have hp := List.find?_some hfind
      rw [hres] at hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      exact (optVote_eq_some (hact ▸ hcnt v ▸ hp.1.2) (hcnt v ▸ hp.2)).symm
  | none =>
    symm
    refine optVote_eq_none_of_forall fun v ⟨hmaj, hth⟩ => ?_
    have h1 := optVote_eq_some (S := S) (g := g₁) (thresh := thresh) (v := v)
      (by rwa [hact, hcnt v]) (by rwa [hcnt v])
    rw [h1] at hres; cases hres

theorem optVote_eq_some_of_good_gt_bad {S : PSet P} {g : P → Option V} {thresh : Nat} {v : V}
    (hgt : PSet.card (fun x => S x && (g x).isSome && decide (g x ≠ some v)) <
      PSet.card (fun x => S x && decide (g x = some v)))
    (hth : thresh ≤ PSet.card (fun x => S x && decide (g x = some v))) :
    optVote S g thresh = some v := by
  refine optVote_eq_some ?_ hth
  have hpart := PSet.card_partition (fun x => S x && (g x).isSome) (fun x => decide (g x = some v))
  have heq1 : PSet.card (PSet.inter (fun x => S x && (g x).isSome) (fun x => decide (g x = some v))) =
      PSet.card (fun x => S x && decide (g x = some v)) :=
    PSet.card_congr fun x => by
      dsimp only [PSet.inter]
      cases S x
      · simp
      · cases g x <;> simp
  have heq2 : PSet.card (PSet.sdiff (fun x => S x && (g x).isSome) (fun x => decide (g x = some v))) =
      PSet.card (fun x => S x && (g x).isSome && decide (g x ≠ some v)) :=
    PSet.card_congr fun x => by
      dsimp only [PSet.sdiff]; cases S x
      · simp
      · cases hgx : g x with
        | none => simp
        | some u => by_cases hEq : u = v <;> simp [hEq]
  omega

theorem optVote_safe_of_bad {S bad : PSet P} {g : P → Option V} {thresh : Nat} {v : V}
    (hsafe : ∀ x, S x = true → bad x = false → g x = some v ∨ g x = none)
    (hbad : PSet.card (PSet.inter S bad) < thresh) :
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
    dsimp only
    have hp := List.find?_some hfind
    cases hgx : g x with
    | none => simp [hgx] at hp
    | some w =>
      simp only [hgx, Bool.and_eq_true, decide_eq_true_eq] at hp
      by_cases hwv : w = v
      · exact Or.inl (congrArg some hwv)
      · exfalso
        have hsub : PSet.card (fun y => S y && decide (g y = some w)) ≤ PSet.card (PSet.inter S bad) :=
          PSet.card_mono fun y hy => by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hy
            unfold PSet.inter
            cases hb : bad y
            · exfalso
              rcases hsafe y hy.1 hb with hv | hn
              · exact hwv (Option.some.inj (hy.2.symm.trans hv))
              · rw [hn] at hy; cases hy.2
            · simp [hy.1]
        omega

end ComputableVoting

/-! ### Computable `abstainResolve`, `fastBAAlg`, and COMPRESSED Proof (NO Part A!) -/

section CompressedFastBA
variable {P : Type u} {V : Type v} [FinEnum P] [DecidableEq P] [DecidableEq V]

def abstainResolve (m d b : Nat) (p₀ : P) (M : List P → V) : Nat → List P → Option V
  | 0, w => some (M w)
  | r + 1, w =>
    let S := PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList w))
    let g := fun l => abstainResolve m d b p₀ M r (w ++ [l])
    let Z := PSet.card (fun l => S l && (g l).isNone)
    if r + 1 ≤ Z then some (M w)
    else optVote S g (if r + 1 ≤ 2 * m - 1 then b + d + 1 else 0)

def fastBAAlg (bot : V) (m d b : Nat) (p₀ : P) : Algorithm P V (b + 2) :=
  fun _p v =>
    let M : List P → V := fun w =>
      if hw : w.length ≤ b then
        lm2Step bot (lastProc p₀ w) fun q => v (w ++ [q]) (by simp; omega)
      else bot
    (abstainResolve m d b p₀ M b []).getD bot

def fastBAAlgAllN (bot : V) (m d b : Nat) (p₀ : P) : Algorithm P V (b + 2) :=
  fun p v => if FinEnum.card P ≤ 1 then v [] (by simp) else fastBAAlg bot m d b p₀ p v

omit [DecidableEq P] in
private theorem cnt_ge_sdiff_sub_Z {S bad : PSet P} {g : P → Option V} {v : V}
    (hsafe : ∀ l, S l = true → bad l = false → g l = some v ∨ g l = none) :
    PSet.card (PSet.sdiff S bad) ≤
      PSet.card (fun l => S l && decide (g l = some v)) +
      PSet.card (fun l => S l && (g l).isNone) := by
  have h1 : PSet.card (PSet.sdiff S bad) ≤
      PSet.card (PSet.union (fun l => S l && decide (g l = some v)) (fun l => S l && (g l).isNone)) :=
    PSet.card_mono fun l hl => by
      unfold PSet.sdiff at hl
      have ⟨hSl, hbl⟩ := Bool.and_eq_true .. |>.mp hl
      unfold PSet.union
      rcases hsafe l hSl (Bool.not_eq_true' .. |>.mp hbl) with hv | hn
      · simp [hSl, hv]
      · simp [hSl, hn]
  have h2 := PSet.card_union_le (fun l => S l && decide (g l = some v)) (fun l => S l && (g l).isNone)
  omega

omit [DecidableEq P] in
private theorem wrong_le_inter_bad {S bad : PSet P} {g : P → Option V} {v : V}
    (hsafe : ∀ l, S l = true → bad l = false → g l = some v ∨ g l = none) :
    PSet.card (fun l => S l && (g l).isSome && decide (g l ≠ some v)) ≤ PSet.card (PSet.inter S bad) :=
  PSet.card_mono fun l hl => by
    have ⟨h1, hne⟩ := Bool.and_eq_true .. |>.mp hl
    have ⟨hSl, hsome⟩ := Bool.and_eq_true .. |>.mp h1
    unfold PSet.inter
    cases hbl : bad l
    · exfalso
      rcases hsafe l hSl hbl with hv | hn
      · exact (of_decide_eq_true hne) hv
      · rw [hn] at hsome; cases hsome
    · simp [hSl]

omit [DecidableEq P] in
private theorem cnt_ge_sdiff_exact {S bad : PSet P} {g : P → Option V} {v : V}
    (hexact : ∀ l, S l = true → bad l = false → g l = some v) :
    PSet.card (PSet.sdiff S bad) ≤ PSet.card (fun l => S l && decide (g l = some v)) :=
  PSet.card_mono fun l hl => by
    unfold PSet.sdiff at hl
    have ⟨hSl, hbl⟩ := Bool.and_eq_true .. |>.mp hl
    simp [hSl, hexact l hSl (Bool.not_eq_true' .. |>.mp hbl)]

omit [DecidableEq P] [DecidableEq V] in
private theorem exists_T_honest {p₀ : P} {m d b k : Nat} {B D : PSet P} {σ : Scenario P V}
    (hσ : IsScenarioWith p₀ m d b k B D σ) {w : List P} (hlen : w.length < k)
    (hxB : B (lastProc p₀ w) = false) :
    ∃ T : PSet P, PSet.card T ≤ (if D (lastProc p₀ w) = true then d else 0) ∧
      ∀ q : P, T q = false → σ (w ++ [q]) = σ w := by
  cases hxD : D (lastProc p₀ w)
  · exact ⟨PSet.empty, by simp [PSet.card_empty], fun q _ => hσ.correct_honest w hlen hxB hxD q⟩
  · obtain ⟨T, hT, hrel⟩ := hσ.partial_honest (lastProc p₀ w) hxD w.length hlen
    exact ⟨T, by simp [hT], fun q hq => hrel w rfl rfl q hq⟩

private theorem inter_S_B_eq_sdiff (B : PSet P) (p₀ : P) (w : List P) :
    PSet.card (PSet.inter (PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList w))) B) =
      PSet.card (PSet.sdiff B (PSet.insert p₀ (PSet.ofList w))) :=
  PSet.card_congr fun x => by
    unfold PSet.inter PSet.sdiff PSet.univ
    cases B x <;> cases PSet.insert p₀ (PSet.ofList w) x <;> simp

omit [FinEnum P] in
private theorem append_nodup_of_mem_S {p₀ l : P} {w : List P} (hnd : w.Nodup) (hp₀ : p₀ ∉ w)
    (hlS : PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList w)) l = true) :
    (w ++ [l]).Nodup ∧ p₀ ∉ w ++ [l] := by
  unfold PSet.sdiff PSet.univ PSet.insert PSet.ofList at hlS
  simp only [Bool.true_and, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at hlS
  constructor
  · rw [List.nodup_append]
    refine ⟨hnd, by simp, fun a ha b hb => ?_⟩
    simp at hb; subst hb; exact fun he => hlS.2 (he ▸ ha)
  · intro hm; rcases List.mem_append.mp hm with h | h
    · exact hp₀ h
    · simp at h; exact hlS.1 h.symm

omit [FinEnum P] [DecidableEq P] in
private theorem lastProc_mem_list : ∀ (p₀ a : P) (tl : List P), lastProc p₀ (a :: tl) ∈ a :: tl
  | _, a, [] => by simp [lastProc]
  | p₀, a, b :: bs => by
    have hstep : lastProc p₀ (a :: b :: bs) = lastProc b (b :: bs) := by
      simp [lastProc, List.getLast?_eq_some_getLast (List.cons_ne_nil b bs)]
    rw [hstep]; exact List.mem_cons_of_mem a (lastProc_mem_list b b bs)

omit [FinEnum P] in
private theorem ne_lastProc_of_mem_S {p₀ l : P} {w : List P}
    (hlS : PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList w)) l = true) :
    l ≠ lastProc p₀ w := by
  intro he; subst he
  have hin : PSet.insert p₀ (PSet.ofList w) (lastProc p₀ w) = true := by
    cases w with
    | nil => simp [PSet.insert]
    | cons a tl => simp [PSet.insert, PSet.ofList, lastProc_mem_list p₀ a tl]
  unfold PSet.sdiff PSet.univ at hlS; simp [hin] at hlS

/-! #### Compressed Non-Byzantine Invariants (Part A REMOVED; C2 Subcases 2 & 3 MERGED!) -/

theorem partB1 {p₀ : P} {m d b : Nat} {B D : PSet P} {σ : Scenario P V} {M : List P → V}
    (hσ : IsScenarioWith p₀ m d b (b + 2) B D σ)
    (hM : ∀ w : List P, w.length ≤ b → B (lastProc p₀ w) = false → M w = σ w) :
    ∀ (h : Nat), h ≤ 2 * m - 1 → ∀ (w : List P),
      w.Nodup → p₀ ∉ w → w.length + h = b → B (lastProc p₀ w) = false →
      abstainResolve m d b p₀ M h w = some (σ w) ∨ abstainResolve m d b p₀ M h w = none := by
  intro h; induction h with
  | zero => intro _ w _ _ hlen hxB; exact Or.inl (by simp [abstainResolve, hM w (by omega) hxB])
  | succ r ih =>
    intro hr w hnd hp₀ hlen hxB
    unfold abstainResolve; dsimp only
    let S := PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList w))
    let g := fun l => abstainResolve m d b p₀ M r (w ++ [l])
    let Z := PSet.card (fun l => S l && (g l).isNone)
    change (if r + 1 ≤ Z then some (M w) else optVote S g (if r + 1 ≤ 2 * m - 1 then b + d + 1 else 0)) = some (σ w) ∨ _
    split
    · exact Or.inl (congrArg some (hM w (by omega) hxB))
    · obtain ⟨T, hT, hrel⟩ := exists_T_honest hσ (by omega) hxB
      have hTle : PSet.card T ≤ d := by cases hD : D (lastProc p₀ w) <;> simp [hD] at hT <;> omega
      refine optVote_safe_of_bad (bad := PSet.union B T) (fun l hSl hbl => ?_) ?_
      · have ⟨hnd', hp₀'⟩ := append_nodup_of_mem_S hnd hp₀ hSl
        have ⟨hlB, hlT⟩ := Bool.or_eq_false_iff.mp hbl
        simpa [g, hrel l hlT] using ih (by omega) (w ++ [l]) hnd' hp₀' (by simp; omega) (by simpa using hlB)
      · have h1 : PSet.card (PSet.inter S (PSet.union B T)) ≤ PSet.card (PSet.union B T) :=
          PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
        have h2 := PSet.card_union_le B T; have hB := hσ.card_B; omega

theorem partB2 {p₀ : P} {m d b : Nat} {B D : PSet P} {σ : Scenario P V} {M : List P → V}
    (hσ : IsScenarioWith p₀ m d b (b + 2) B D σ)
    (hn : fastRoundBound m d b ≤ FinEnum.card P)
    (hM : ∀ w : List P, w.length ≤ b → B (lastProc p₀ w) = false → M w = σ w)
    {h : Nat} (hh : h ≤ 2 * m - 1) {w : List P}
    (hnd : w.Nodup) (hp₀ : p₀ ∉ w) (hlen : w.length + h = b)
    (hxB : B (lastProc p₀ w) = false)
    (hb' : PSet.card (PSet.sdiff B (PSet.insert p₀ (PSet.ofList w))) ≤ h) :
    abstainResolve m d b p₀ M h w = some (σ w) := by
  have ⟨h2m2d, h3b1⟩ := fastRoundBound_le_iff.mp hn
  cases h with
  | zero => simp [abstainResolve, hM w (by omega) hxB]
  | succ r =>
    unfold abstainResolve; dsimp only
    let S := PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList w))
    let g := fun l => abstainResolve m d b p₀ M r (w ++ [l])
    let Z := PSet.card (fun l => S l && (g l).isNone)
    change (if r + 1 ≤ Z then some (M w) else optVote S g (if r + 1 ≤ 2 * m - 1 then b + d + 1 else 0)) = some (σ w)
    split
    · exact congrArg some (hM w (by omega) hxB)
    · rename_i hZlt
      obtain ⟨T, hT, hrel⟩ := exists_T_honest hσ (by omega) hxB
      have hTle : PSet.card T ≤ d := by cases hD : D (lastProc p₀ w) <;> simp [hD] at hT <;> omega
      let bad := PSet.union B T
      have hsafe : ∀ l, S l = true → bad l = false → g l = some (σ w) ∨ g l = none := fun l hSl hbl => by
        have ⟨hnd', hp₀'⟩ := append_nodup_of_mem_S hnd hp₀ hSl
        have ⟨hlB, hlT⟩ := Bool.or_eq_false_iff.mp hbl
        simpa [g, hrel l hlT] using partB1 hσ hM r (by omega) (w ++ [l]) hnd' hp₀' (by simp; omega) (by simpa using hlB)
      have hScard : PSet.card S + w.length + 1 = FinEnum.card P := PSet.card_sdiff_insert_nodup p₀ w hnd hp₀
      have hpart := PSet.card_partition S bad
      have hbad_le : PSet.card (PSet.inter S bad) ≤ (r + 1) + d := by
        have h1 : PSet.card (PSet.inter S bad) ≤ PSet.card (PSet.union (PSet.inter S B) (PSet.inter S T)) :=
          PSet.card_mono fun z hz => by
            dsimp only [PSet.inter, PSet.union, bad] at hz ⊢
            cases hSz : S z <;> cases hBz : B z <;> cases hTz : T z <;> simp_all
        have h2 := PSet.card_union_le (PSet.inter S B) (PSet.inter S T)
        have h3 : PSet.card (PSet.inter S B) = PSet.card (PSet.sdiff B (PSet.insert p₀ (PSet.ofList w))) :=
          inter_S_B_eq_sdiff B p₀ w
        have h4 : PSet.card (PSet.inter S T) ≤ PSet.card T :=
          PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
        omega
      have hcnt : PSet.card (PSet.sdiff S bad) ≤
          PSet.card (fun l => S l && decide (g l = some (σ w))) + Z := cnt_ge_sdiff_sub_Z hsafe
      have hwrong := wrong_le_inter_bad hsafe
      refine optVote_eq_some_of_good_gt_bad ?_ ?_ <;> omega

theorem partB3 {p₀ : P} {m d b : Nat} {B D : PSet P} {σ : Scenario P V} {M : List P → V}
    (hσ : IsScenarioWith p₀ m d b (b + 2) B D σ)
    (hn : fastRoundBound m d b ≤ FinEnum.card P)
    (hM : ∀ w : List P, w.length ≤ b → B (lastProc p₀ w) = false → M w = σ w)
    (hb2m : b = 2 * m) (hmpos : 1 ≤ m) {w : List P}
    (hnd : w.Nodup) (hp₀ : p₀ ∉ w) (hlen : w.length + (2 * m - 1) = b)
    (hxB : B (lastProc p₀ w) = false) (hxD : D (lastProc p₀ w) = false) :
    abstainResolve m d b p₀ M (2 * m - 1) w = some (σ w) := by
  have ⟨h2m2d, h3b1⟩ := fastRoundBound_le_iff.mp hn
  obtain ⟨r, hr⟩ : ∃ r, 2 * m - 1 = r + 1 := ⟨2 * m - 2, by omega⟩
  rw [hr]; unfold abstainResolve; dsimp only
  let S := PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList w))
  let g := fun l => abstainResolve m d b p₀ M r (w ++ [l])
  let Z := PSet.card (fun l => S l && (g l).isNone)
  change (if r + 1 ≤ Z then some (M w) else optVote S g (if r + 1 ≤ 2 * m - 1 then b + d + 1 else 0)) = some (σ w)
  split
  · exact congrArg some (hM w (by omega) hxB)
  · rename_i hZlt
    have hphase : r + 1 ≤ 2 * m - 1 := by omega
    simp only [hphase, ↓reduceIte]
    have hsafe : ∀ l, S l = true → B l = false → g l = some (σ w) ∨ g l = none := fun l hSl hlB => by
      have ⟨hnd', hp₀'⟩ := append_nodup_of_mem_S hnd hp₀ hSl
      have hrel := hσ.correct_honest w (by omega) hxB hxD l
      simpa [g, hrel] using partB1 hσ hM r (by omega) (w ++ [l]) hnd' hp₀' (by simp; omega) (by simpa using hlB)
    have hScard : PSet.card S + w.length + 1 = FinEnum.card P := PSet.card_sdiff_insert_nodup p₀ w hnd hp₀
    have hpart := PSet.card_partition S B
    have hbad_le : PSet.card (PSet.inter S B) ≤ b :=
      Nat.le_trans (PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2) hσ.card_B
    have hcnt : PSet.card (PSet.sdiff S B) ≤
        PSet.card (fun l => S l && decide (g l = some (σ w))) + Z := cnt_ge_sdiff_sub_Z hsafe
    have hwrong := wrong_le_inter_bad hsafe
    refine optVote_eq_some_of_good_gt_bad ?_ ?_ <;> omega

theorem partC1 {p₀ : P} {m d b : Nat} {B D : PSet P} {σ : Scenario P V} {M : List P → V}
    (hσ : IsScenarioWith p₀ m d b (b + 2) B D σ)
    (hn : fastRoundBound m d b ≤ FinEnum.card P)
    (hM : ∀ w : List P, w.length ≤ b → B (lastProc p₀ w) = false → M w = σ w) :
    ∀ (h : Nat), 2 * m ≤ h → ∀ (w : List P),
      w.Nodup → p₀ ∉ w → w.length + h = b →
      B (lastProc p₀ w) = false → D (lastProc p₀ w) = false →
      abstainResolve m d b p₀ M h w = some (σ w) := by
  have ⟨h2m2d, h3b1⟩ := fastRoundBound_le_iff.mp hn
  intro h; induction h with
  | zero => intro _ w _ _ hlen hxB _; simp [abstainResolve, hM w (by omega) hxB]
  | succ r ih =>
    intro hr w hnd hp₀ hlen hxB hxD
    unfold abstainResolve; dsimp only
    let S := PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList w))
    let g := fun l => abstainResolve m d b p₀ M r (w ++ [l])
    let Z := PSet.card (fun l => S l && (g l).isNone)
    change (if r + 1 ≤ Z then some (M w) else optVote S g (if r + 1 ≤ 2 * m - 1 then b + d + 1 else 0)) = some (σ w)
    split
    · exact congrArg some (hM w (by omega) hxB)
    · rename_i hZlt
      have hphase : ¬ (r + 1 ≤ 2 * m - 1) := by omega
      simp only [hphase, ↓reduceIte]
      have hScard : PSet.card S + w.length + 1 = FinEnum.card P := PSet.card_sdiff_insert_nodup p₀ w hnd hp₀
      by_cases hbase : r + 1 = 2 * m
      · have hsafe : ∀ l, S l = true → B l = false → g l = some (σ w) ∨ g l = none := fun l hSl hlB => by
          have ⟨hnd', hp₀'⟩ := append_nodup_of_mem_S hnd hp₀ hSl
          have hrel := hσ.correct_honest w (by omega) hxB hxD l
          simpa [g, hrel] using partB1 hσ hM r (by omega) (w ++ [l]) hnd' hp₀' (by simp; omega) (by simpa using hlB)
        have hpart := PSet.card_partition S B
        have hbad_le : PSet.card (PSet.inter S B) ≤ b :=
          Nat.le_trans (PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2) hσ.card_B
        have hcnt : PSet.card (PSet.sdiff S B) ≤
            PSet.card (fun l => S l && decide (g l = some (σ w))) + Z := cnt_ge_sdiff_sub_Z hsafe
        have hwrong := wrong_le_inter_bad hsafe
        exact optVote_eq_some_of_good_gt_bad (by omega) (Nat.zero_le _)
      · let bad := PSet.union B D
        have hexact : ∀ l, S l = true → bad l = false → g l = some (σ w) := fun l hSl hbl => by
          have ⟨hnd', hp₀'⟩ := append_nodup_of_mem_S hnd hp₀ hSl
          have ⟨hlB, hlD⟩ := Bool.or_eq_false_iff.mp hbl
          have hrec := ih (by omega) (w ++ [l]) hnd' hp₀' (by simp; omega) (by simpa using hlB) (by simpa using hlD)
          change abstainResolve m d b p₀ M r (w ++ [l]) = some (σ w)
          rw [hrec, hσ.correct_honest w (by omega) hxB hxD l]
        have hpart := PSet.card_partition S bad
        have hbad_le : PSet.card (PSet.inter S bad) ≤ b + m := by
          have h1 : PSet.card (PSet.inter S bad) ≤ PSet.card (PSet.union B D) :=
            PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
          have h2 := PSet.card_union_le B D; have hB := hσ.card_B; have hD := hσ.card_D; omega
        have hcnt := cnt_ge_sdiff_exact hexact
        have hwrong := wrong_le_inter_bad (fun l hSl hbl => Or.inl (hexact l hSl hbl))
        exact optVote_eq_some_of_good_gt_bad (by omega) (Nat.zero_le _)

/-- Compressed Part C2: merges `h = 2m = b` and `h ≥ 2m + 1` into a SINGLE proof! -/
theorem partC2_merged {p₀ : P} {m d b : Nat} {B D : PSet P} {σ : Scenario P V} {M : List P → V}
    (hσ : IsScenarioWith p₀ m d b (b + 2) B D σ)
    (hn : fastRoundBound m d b ≤ FinEnum.card P)
    (hM : ∀ w : List P, w.length ≤ b → B (lastProc p₀ w) = false → M w = σ w)
    {h : Nat} (hh : 2 * m ≤ h) {w : List P}
    (hnd : w.Nodup) (hp₀ : p₀ ∉ w) (hlen : w.length + h = b)
    (hxB : B (lastProc p₀ w) = false) (hxD : D (lastProc p₀ w) = true)
    (hb' : PSet.card (PSet.sdiff B (PSet.insert p₀ (PSet.ofList w))) ≤ h) :
    abstainResolve m d b p₀ M h w = some (σ w) := by
  have ⟨h2m2d, h3b1⟩ := fastRoundBound_le_iff.mp hn
  have hmpos : 1 ≤ m := by
    have h1 : PSet.card (fun z => decide (z = lastProc p₀ w)) ≤ PSet.card D :=
      PSet.card_mono fun z hz => by have : z = lastProc p₀ w := of_decide_eq_true hz; subst this; exact hxD
    rw [PSet.card_singleton] at h1; have hD := hσ.card_D; omega
  cases h with
  | zero => omega
  | succ r =>
    unfold abstainResolve; dsimp only
    let S := PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList w))
    let g := fun l => abstainResolve m d b p₀ M r (w ++ [l])
    let Z := PSet.card (fun l => S l && (g l).isNone)
    change (if r + 1 ≤ Z then some (M w) else optVote S g (if r + 1 ≤ 2 * m - 1 then b + d + 1 else 0)) = some (σ w)
    split
    · exact congrArg some (hM w (by omega) hxB)
    · rename_i hZlt
      have hphase : ¬ (r + 1 ≤ 2 * m - 1) := by omega
      simp only [hphase, ↓reduceIte]
      have hScard : PSet.card S + w.length + 1 = FinEnum.card P := PSet.card_sdiff_insert_nodup p₀ w hnd hp₀
      obtain ⟨T, hT, hrel⟩ := hσ.partial_honest (lastProc p₀ w) hxD w.length (by omega)
      by_cases hmid : r + 1 = 2 * m ∧ 2 * m < b
      · -- Entry interior (`h = 2m < b`): children satisfy B1.
        let bad := PSet.union B T
        have hsafe : ∀ l, S l = true → bad l = false → g l = some (σ w) ∨ g l = none := fun l hSl hbl => by
          have ⟨hnd', hp₀'⟩ := append_nodup_of_mem_S hnd hp₀ hSl
          have ⟨hlB, hlT⟩ := Bool.or_eq_false_iff.mp hbl
          simpa [g, hrel w rfl rfl l hlT] using partB1 hσ hM r (by omega) (w ++ [l]) hnd' hp₀' (by simp; omega) (by simpa using hlB)
        have hpart := PSet.card_partition S bad
        have hbad_le : PSet.card (PSet.inter S bad) ≤ 2 * m + d := by
          have h1 : PSet.card (PSet.inter S bad) ≤ PSet.card (PSet.union (PSet.inter S B) (PSet.inter S T)) :=
            PSet.card_mono fun z hz => by
              dsimp only [PSet.inter, PSet.union, bad] at hz ⊢
              cases hSz : S z <;> cases hBz : B z <;> cases hTz : T z <;> simp_all
          have h2 := PSet.card_union_le (PSet.inter S B) (PSet.inter S T)
          have h3 : PSet.card (PSet.inter S B) = PSet.card (PSet.sdiff B (PSet.insert p₀ (PSet.ofList w))) :=
            inter_S_B_eq_sdiff B p₀ w
          have h4 : PSet.card (PSet.inter S T) ≤ PSet.card T :=
            PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
          omega
        have hcnt : PSet.card (PSet.sdiff S bad) ≤
            PSet.card (fun l => S l && decide (g l = some (σ w))) + Z := cnt_ge_sdiff_sub_Z hsafe
        have hwrong := wrong_le_inter_bad hsafe
        exact optVote_eq_some_of_good_gt_bad (by omega) (Nat.zero_le _)
      · -- MERGED case (`h = 2m = b` via B3, OR `h ≥ 2m + 1` via C1): single `bad = B ∪ (D \ {x}) ∪ T`!
        let x := lastProc p₀ w
        let bad := PSet.union (PSet.union B (PSet.erase D x)) T
        have hexact : ∀ l, S l = true → bad l = false → g l = some (σ w) := fun l hSl hbl => by
          have ⟨hnd', hp₀'⟩ := append_nodup_of_mem_S hnd hp₀ hSl
          have h1 := Bool.or_eq_false_iff.mp hbl
          have h2 := Bool.or_eq_false_iff.mp h1.1
          have hlB : B l = false := h2.1
          have hlne : l ≠ x := ne_lastProc_of_mem_S hSl
          have hlD : D l = false := by dsimp only [PSet.erase] at h2; simpa [hlne] using h2.2
          change abstainResolve m d b p₀ M r (w ++ [l]) = some (σ w)
          by_cases hr2m : 2 * m ≤ r
          · rw [partC1 hσ hn hM r hr2m (w ++ [l]) hnd' hp₀' (by simp; omega) (by simpa using hlB) (by simpa using hlD),
                hrel w rfl rfl l h1.2]
          · have hb2m : b = 2 * m := by omega
            have hr_eq : r = 2 * m - 1 := by omega
            rw [hr_eq, partB3 hσ hn hM hb2m hmpos hnd' hp₀' (by simp; omega) (by simpa using hlB) (by simpa using hlD),
                hrel w rfl rfl l h1.2]
        have hpart := PSet.card_partition S bad
        have hbad_le : PSet.card (PSet.inter S bad) ≤
            PSet.card (PSet.sdiff B (PSet.insert p₀ (PSet.ofList w))) + (m - 1) + d := by
          have h1 : PSet.card (PSet.inter S bad) ≤
              PSet.card (PSet.union (PSet.union (PSet.inter S B) (PSet.inter S (PSet.erase D x))) (PSet.inter S T)) :=
            PSet.card_mono fun z hz => by
              dsimp only [PSet.inter, PSet.union, bad] at hz ⊢
              cases hSz : S z <;> cases hBz : B z <;> cases hDz : PSet.erase D x z <;> cases hTz : T z <;> simp_all
          have hu1 := PSet.card_union_le (PSet.union (PSet.inter S B) (PSet.inter S (PSet.erase D x))) (PSet.inter S T)
          have hu2 := PSet.card_union_le (PSet.inter S B) (PSet.inter S (PSet.erase D x))
          have hSB : PSet.card (PSet.inter S B) = PSet.card (PSet.sdiff B (PSet.insert p₀ (PSet.ofList w))) :=
            inter_S_B_eq_sdiff B p₀ w
          have hSD : PSet.card (PSet.inter S (PSet.erase D x)) ≤ PSet.card (PSet.erase D x) :=
            PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
          have hST : PSet.card (PSet.inter S T) ≤ PSet.card T :=
            PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
          have hDer := PSet.card_erase (A := D) (y := x) hxD
          have hD := hσ.card_D
          omega
        have hB_le : PSet.card (PSet.sdiff B (PSet.insert p₀ (PSet.ofList w))) ≤ b :=
          Nat.le_trans (PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).1) hσ.card_B
        have hcnt := cnt_ge_sdiff_exact hexact
        have hwrong := wrong_le_inter_bad (fun l hSl hbl => Or.inl (hexact l hSl hbl))
        exact optVote_eq_some_of_good_gt_bad (by omega) (Nat.zero_le _)

/-- Unified cleanliness WITHOUT Part A! -/
theorem clean_of_le {p₀ : P} {m d b : Nat} {B D : PSet P} {σ : Scenario P V} {M : List P → V}
    (hσ : IsScenarioWith p₀ m d b (b + 2) B D σ)
    (hn : fastRoundBound m d b ≤ FinEnum.card P)
    (hM : ∀ w : List P, w.length ≤ b → B (lastProc p₀ w) = false → M w = σ w)
    {h : Nat} {w : List P} (hnd : w.Nodup) (hp₀ : p₀ ∉ w) (hlen : w.length + h = b)
    (hxB : B (lastProc p₀ w) = false)
    (hb' : PSet.card (PSet.sdiff B (PSet.insert p₀ (PSet.ofList w))) ≤ h) :
    abstainResolve m d b p₀ M h w = some (σ w) := by
  by_cases hh : h ≤ 2 * m - 1
  · exact partB2 hσ hn hM hh hnd hp₀ hlen hxB hb'
  · cases hxD : D (lastProc p₀ w)
    · exact partC1 hσ hn hM h (by omega) w hnd hp₀ hlen hxB hxD
    · exact partC2_merged hσ hn hM (by omega) hnd hp₀ hlen hxB hxD hb'

theorem agree {p₀ : P} {m d b : Nat} {B D : PSet P} {σ : Scenario P V}
    (hσ : IsScenarioWith p₀ m d b (b + 2) B D σ)
    (hn : fastRoundBound m d b ≤ FinEnum.card P)
    {Mp Mq : List P → V}
    (hMp : ∀ w : List P, w.length ≤ b → B (lastProc p₀ w) = false → Mp w = σ w)
    (hMq : ∀ w : List P, w.length ≤ b → B (lastProc p₀ w) = false → Mq w = σ w) :
    ∀ (h : Nat) (w : List P),
      w.Nodup → p₀ ∉ w → w.length + h = b →
      PSet.card (PSet.sdiff B (PSet.insert p₀ (PSet.ofList w))) ≤ h →
      (B (lastProc p₀ w) = true → PSet.card (PSet.sdiff B (PSet.insert p₀ (PSet.ofList w))) < h) →
      abstainResolve m d b p₀ Mp h w = abstainResolve m d b p₀ Mq h w := by
  intro h; induction h with
  | zero =>
    intro w _ _ hlen _ hbyz
    cases hxB : B (lastProc p₀ w)
    · simp [abstainResolve, hMp w (by omega) hxB, hMq w (by omega) hxB]
    · exact absurd (hbyz hxB) (Nat.not_lt_zero _)
  | succ r ih =>
    intro w hnd hp₀ hlen hb' hbyz
    cases hxB : B (lastProc p₀ w)
    · rw [clean_of_le hσ hn hMp hnd hp₀ hlen hxB hb', clean_of_le hσ hn hMq hnd hp₀ hlen hxB hb']
    · have hrem : PSet.card (PSet.sdiff B (PSet.insert p₀ (PSet.ofList w))) ≤ r := by
        have := hbyz hxB; omega
      unfold abstainResolve; dsimp only
      let S := PSet.sdiff PSet.univ (PSet.insert p₀ (PSet.ofList w))
      let gp := fun l => abstainResolve m d b p₀ Mp r (w ++ [l])
      let gq := fun l => abstainResolve m d b p₀ Mq r (w ++ [l])
      change (if r + 1 ≤ PSet.card (fun l => S l && (gp l).isNone) then some (Mp w)
              else optVote S gp (if r + 1 ≤ 2 * m - 1 then b + d + 1 else 0)) =
             (if r + 1 ≤ PSet.card (fun l => S l && (gq l).isNone) then some (Mq w)
              else optVote S gq (if r + 1 ≤ 2 * m - 1 then b + d + 1 else 0))
      have hchildren : ∀ l, S l = true → gp l = gq l := fun l hSl => by
        have ⟨hnd', hp₀'⟩ := append_nodup_of_mem_S hnd hp₀ hSl
        cases hlB : B l
        · have hb'l : PSet.card (PSet.sdiff B (PSet.insert p₀ (PSet.ofList (w ++ [l])))) ≤ r := by
            rw [PSet.card_sdiff_insert_append_nonByz B p₀ l w hlB]; exact hrem
          change abstainResolve m d b p₀ Mp r (w ++ [l]) = abstainResolve m d b p₀ Mq r (w ++ [l])
          rw [clean_of_le hσ hn hMp hnd' hp₀' (by simp; omega) (by simpa using hlB) hb'l,
              clean_of_le hσ hn hMq hnd' hp₀' (by simp; omega) (by simpa using hlB) hb'l]
        · have hl_not : PSet.insert p₀ (PSet.ofList w) l = false := by
            dsimp only [S, PSet.sdiff, PSet.univ] at hSl; simpa using hSl
          have hdrop := PSet.card_sdiff_insert_append_byz B p₀ l w hl_not hlB
          exact ih (w ++ [l]) hnd' hp₀' (by simp; omega) (by omega) (fun _ => by omega)
      have hZp_le : PSet.card (fun l => S l && (gp l).isNone) ≤ r := by
        have hsub : PSet.card (fun l => S l && (gp l).isNone) ≤ PSet.card (PSet.inter S B) :=
          PSet.card_mono fun l hl => by
            have ⟨hSl, hnone⟩ := Bool.and_eq_true .. |>.mp hl
            unfold PSet.inter
            cases hlB : B l
            · have ⟨hnd', hp₀'⟩ := append_nodup_of_mem_S hnd hp₀ hSl
              have hb'l : PSet.card (PSet.sdiff B (PSet.insert p₀ (PSet.ofList (w ++ [l])))) ≤ r := by
                rw [PSet.card_sdiff_insert_append_nonByz B p₀ l w hlB]; exact hrem
              have hcl := clean_of_le hσ hn hMp hnd' hp₀' (by simp; omega) (by simpa using hlB) hb'l
              change (abstainResolve m d b p₀ Mp r (w ++ [l])).isNone = true at hnone
              rw [hcl] at hnone; cases hnone
            · simp [hSl]
        have heqSB : PSet.card (PSet.inter S B) =
            PSet.card (PSet.sdiff B (PSet.insert p₀ (PSet.ofList w))) := inter_S_B_eq_sdiff B p₀ w
        omega
      have hZeq : PSet.card (fun l => S l && (gp l).isNone) =
          PSet.card (fun l => S l && (gq l).isNone) :=
        PSet.card_congr fun l => by cases hSl : S l <;> simp [hSl, hchildren]
      have hnotp : ¬ (r + 1 ≤ PSet.card (fun l => S l && (gp l).isNone)) := by omega
      have hnotq : ¬ (r + 1 ≤ PSet.card (fun l => S l && (gq l).isNone)) := by omega
      simp only [hnotp, hnotq, ↓reduceIte]
      exact optVote_congr hchildren

private theorem lm2_of_viewOf {bot : V} {p₀ : P} {m d b : Nat} {B D : PSet P}
    {σ : Scenario P V} (hσ : IsScenarioWith p₀ m d b (b + 2) B D σ)
    (hn : fastRoundBound m d b ≤ FinEnum.card P) (hn2 : 2 ≤ FinEnum.card P) (p : P)
    {w : List P} (hw : w.length ≤ b) (hxB : B (lastProc p₀ w) = false) :
    (if _ : w.length ≤ b then
      lm2Step bot (lastProc p₀ w) fun q => viewOf σ (b + 2) p (w ++ [q]) (by simp; omega)
    else bot) = σ w := by
  have ⟨h2m2d, h3b1⟩ := fastRoundBound_le_iff.mp hn
  have h2b1 : 2 * b + 1 < FinEnum.card P := by omega
  simp only [hw, ↓reduceDIte, viewOf]
  have heq : (fun q => σ (w ++ [q] ++ [p])) = (fun q => σ (w ++ [q, p])) := by
    funext q; simp [List.append_assoc]
  rw [heq]
  exact lemma_lm2_step_valid hσ h2m2d h2b1 (by omega) hxB p

theorem solvesBA_fastBAAlg {bot : V} {p₀ : P} {m d b : Nat}
    (hn : fastRoundBound m d b ≤ FinEnum.card P) (hn2 : 2 ≤ FinEnum.card P) :
    SolvesBA p₀ m d b (b + 2) (fastBAAlg bot m d b p₀) where
  validity σ B D hσ hp₀ p _ := by
    unfold fastBAAlg; dsimp only
    have hM : ∀ w : List P, w.length ≤ b → B (lastProc p₀ w) = false →
        (if hw : w.length ≤ b then
          lm2Step bot (lastProc p₀ w) fun q => viewOf σ (b + 2) p (w ++ [q]) (by simp; omega)
        else bot) = σ w :=
      fun w hw hxB => lm2_of_viewOf (bot := bot) hσ hn hn2 p hw hxB
    have hb' : PSet.card (PSet.sdiff B (PSet.insert p₀ (PSet.ofList []))) ≤ b :=
      Nat.le_trans (PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).1) hσ.card_B
    rw [clean_of_le hσ hn hM List.nodup_nil (by simp) (by simp) (by simpa using hp₀) hb']; rfl
  agreement σ B D hσ p _ q _ := by
    unfold fastBAAlg; dsimp only
    have hMp : ∀ w : List P, w.length ≤ b → B (lastProc p₀ w) = false →
        (if hw : w.length ≤ b then
          lm2Step bot (lastProc p₀ w) fun q' => viewOf σ (b + 2) p (w ++ [q']) (by simp; omega)
        else bot) = σ w :=
      fun w hw hxB => lm2_of_viewOf (bot := bot) hσ hn hn2 p hw hxB
    have hMq : ∀ w : List P, w.length ≤ b → B (lastProc p₀ w) = false →
        (if hw : w.length ≤ b then
          lm2Step bot (lastProc p₀ w) fun q' => viewOf σ (b + 2) q (w ++ [q']) (by simp; omega)
        else bot) = σ w :=
      fun w hw hxB => lm2_of_viewOf (bot := bot) hσ hn hn2 q hw hxB
    have hb' : PSet.card (PSet.sdiff B (PSet.insert p₀ (PSet.ofList []))) ≤ b :=
      Nat.le_trans (PSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).1) hσ.card_B
    have hbyz : B (lastProc p₀ []) = true →
        PSet.card (PSet.sdiff B (PSet.insert p₀ (PSet.ofList []))) < b := by
      intro hp₀B
      have heq : PSet.card (PSet.sdiff B (PSet.insert p₀ (PSet.ofList []))) =
          PSet.card (PSet.erase B p₀) :=
        PSet.card_congr fun z => by
          dsimp only [PSet.sdiff, PSet.erase, PSet.insert, PSet.ofList]
          by_cases hz : z = p₀ <;> simp [hz]
      rw [heq]
      have her := PSet.card_erase (A := B) (y := p₀) (by simpa using hp₀B)
      have hB := hσ.card_B; omega
    rw [agree hσ hn hMp hMq b [] List.nodup_nil (by simp) (by simp) hb' hbyz]

theorem solvesBA_fastBAAlgAllN {bot : V} {p₀ : P} {m d b : Nat}
    (hn : fastRoundBound m d b ≤ FinEnum.card P) :
    SolvesBA p₀ m d b (b + 2) (fastBAAlgAllN bot m d b p₀) := by
  by_cases hn1 : FinEnum.card P ≤ 1
  · have ⟨h2m2d, h3b1⟩ := fastRoundBound_le_iff.mp hn
    have hm0 : m = 0 := by omega
    refine ⟨?_, ?_⟩
    · intro σ B D hσ hp₀ p _
      unfold fastBAAlgAllN; simp only [hn1, ↓reduceIte, viewOf]
      have hDp₀ : D p₀ = false := by
        cases h : D p₀
        · rfl
        · exfalso
          have h1 : PSet.card (fun z => decide (z = p₀)) ≤ PSet.card D :=
            PSet.card_mono fun z hz => by have : z = p₀ := of_decide_eq_true hz; subst this; exact h
          rw [PSet.card_singleton] at h1; have hD := hσ.card_D; omega
      exact hσ.correct_honest [] (by simp) (by simpa using hp₀) (by simpa using hDp₀) p
    · intro σ B D _ p _ q _
      have hpq : p = q := by
        cases hl : FinEnum.elems (P := P) with
        | nil => exact absurd (FinEnum.complete p) (by simp [hl])
        | cons a tl =>
          have hlen : (a :: tl).length ≤ 1 := by
            have : (FinEnum.elems (P := P)).length ≤ 1 := hn1
            rwa [hl] at this
          cases tl with
          | nil =>
            have hp : p ∈ [a] := hl ▸ FinEnum.complete p
            have hq : q ∈ [a] := hl ▸ FinEnum.complete q
            simp at hp hq; rw [hp, hq]
          | cons _ _ => simp at hlen
      subst hpq; rfl
  · have hsol := solvesBA_fastBAAlg (bot := bot) (p₀ := p₀) hn (by omega)
    refine ⟨?_, ?_⟩
    · intro σ B D hσ hp₀ p hp; unfold fastBAAlgAllN; simp only [hn1, ↓reduceIte]
      exact hsol.validity σ B D hσ hp₀ p hp
    · intro σ B D hσ p hp q hq; unfold fastBAAlgAllN; simp only [hn1, ↓reduceIte]
      exact hsol.agreement σ B D hσ p hp q hq

end CompressedFastBA

/-! ### Direct Executable Check on DeepMind's `(18, 4, 4, 1)` `lm2CounterScenario` -/

private def lm2R1 (q₁ : Fin 18) : Option Bool :=
  if q₁ = 3 ∨ q₁ = 4 ∨ q₁ = 11 ∨ q₁ = 12 ∨ q₁ = 13 ∨ q₁ = 14 ∨ q₁ = 15 ∨ q₁ = 16 ∨ q₁ = 17 then
    some true
  else some false

private def lm2R2 (q₁ q₂ : Fin 18) : Option Bool :=
  if q₁ = 0 then some false
  else if q₁ = 3 then if q₂ = 5 ∨ q₂ = 6 ∨ q₂ = 7 ∨ q₂ = 8 then some false else some true
  else if q₁ = 4 then if q₂ = 5 ∨ q₂ = 9 ∨ q₂ = 10 ∨ q₂ = 11 then some false else some true
  else lm2R1 q₁

private def lm2R3 (q₁ q₂ q₃ : Fin 18) : Option Bool :=
  if q₂ = 0 then some false
  else if q₂ = 1 ∨ q₂ = 2 ∨ q₂ = 3 ∨ q₂ = 4 then
    if q₃ = 5 then some false else if q₃ = 12 then some true else lm2R2 q₁ q₂
  else lm2R2 q₁ q₂

private def lm2CounterScenario : Scenario (Fin 18) (Option Bool)
  | [] => some false
  | [q₁] => lm2R1 q₁
  | [q₁, q₂] => lm2R2 q₁ q₂
  | [q₁, q₂, q₃] => lm2R3 q₁ q₂ q₃
  | _ => some false

#eval (List.finRange 18).map fun p =>
  fastBAAlg (none : Option Bool) 4 4 1 (0 : Fin 18) p (viewOf lm2CounterScenario 3 p)

end RefereeVerify

#print axioms RefereeVerify.solvesBA_fastBAAlg
#print axioms RefereeVerify.solvesBA_fastBAAlgAllN

#print axioms RefereeVerify.fastBAAlg
#print axioms RefereeVerify.fastBAAlgAllN
