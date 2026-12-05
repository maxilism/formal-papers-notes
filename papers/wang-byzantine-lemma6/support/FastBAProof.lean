/-
  Machine-checked standalone Lean 4 (v4.36.0) proof of Lemma 6 (`b + 2` rounds under
  `fastRoundBound m d b ≤ n`) for Wang et al., "Beyond One Third Byzantine Failures"
  (arXiv:1511.08232v1), via Two-Phase Abstention-and-Fallback EIG (`fastBAAlg`).

  Uses ONLY Lean 4 core (no external packages) and standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`), with ZERO `sorry`.
-/

namespace FastBAProof

/-! ### Finite subsets of `Fin n` represented as Boolean predicates -/

abbrev FSet (n : Nat) := Fin n → Bool

def FSet.card {n : Nat} (A : FSet n) : Nat :=
  (List.finRange n).countP A

def FSet.empty {n : Nat} : FSet n := fun _ => false
def FSet.univ {n : Nat} : FSet n := fun _ => true
def FSet.union {n : Nat} (A B : FSet n) : FSet n := fun x => A x || B x
def FSet.inter {n : Nat} (A B : FSet n) : FSet n := fun x => A x && B x
def FSet.sdiff {n : Nat} (A B : FSet n) : FSet n := fun x => A x && !(B x)
def FSet.erase {n : Nat} (A : FSet n) (y : Fin n) : FSet n := fun x => A x && (x != y)
def FSet.insert {n : Nat} (y : Fin n) (A : FSet n) : FSet n := fun x => (x == y) || A x
def FSet.ofList {n : Nat} (w : List (Fin n)) : FSet n := fun x => w.contains x
def FSet.Disjoint {n : Nat} (A B : FSet n) : Prop := ∀ x : Fin n, A x = true → B x = false

private theorem countP_mono {α : Type} (l : List α) {p q : α → Bool}
    (h : ∀ x ∈ l, p x = true → q x = true) : l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.countP_cons]
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    have ha := h a (List.mem_cons_self ..)
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

private theorem countP_congr_bool {α : Type} (l : List α) {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.countP p = l.countP q := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.countP_cons, h a (List.mem_cons_self ..)]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem countP_partition {α : Type} (l : List α) (A P : α → Bool) :
    l.countP A = l.countP (fun x => A x && P x) + l.countP (fun x => A x && !(P x)) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.countP_cons]
    cases hA : A a <;> cases hP : P a <;> simp <;> omega

private theorem countP_union_le {α : Type} (l : List α) (A B : α → Bool) :
    l.countP (fun x => A x || B x) ≤ l.countP A + l.countP B := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.countP_cons]
    cases A a <;> cases B a <;> simp <;> omega

private theorem countP_disj_add {α : Type} (l : List α) (A B : α → Bool)
    (hdisj : ∀ x ∈ l, A x = true → B x = false) :
    l.countP (fun x => A x || B x) = l.countP A + l.countP B := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.countP_cons]
    have htl := ih (fun x hx => hdisj x (List.mem_cons_of_mem a hx))
    have ha := hdisj a (List.mem_cons_self ..)
    cases hA : A a <;> cases hB : B a <;> simp_all <;> omega

private theorem countP_eq_zero_of_all_false {α : Type} (l : List α) (p : α → Bool)
    (h : ∀ x ∈ l, p x = false) : l.countP p = 0 := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.countP_cons, h a (List.mem_cons_self ..)]
    simp [ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem countP_eq_one_of_mem_nodup {α : Type} [DecidableEq α] (l : List α) (y : α)
    (hnd : l.Nodup) (hmem : y ∈ l) : l.countP (fun x => x == y) = 1 := by
  induction l with
  | nil => cases hmem
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.countP_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · have h0 : tl.countP (fun x => x == y) = 0 :=
        countP_eq_zero_of_all_false tl _ (fun x hx => by
          cases hbeq : (x == y)
          · rfl
          · exfalso; exact hnd.1 ((beq_iff_eq.mp hbeq) ▸ hx))
      simp [h0]
    · have hne : (a == y) = false := by
        cases hbeq : (a == y)
        · rfl
        · exfalso; exact hnd.1 ((beq_iff_eq.mp hbeq) ▸ htl)
      simp [hne, ih hnd.2 htl]

theorem FSet.card_univ {n : Nat} : FSet.card (FSet.univ (n := n)) = n := by
  unfold FSet.card FSet.univ
  simp

theorem FSet.card_empty {n : Nat} : FSet.card (FSet.empty (n := n)) = 0 := by
  unfold FSet.card FSet.empty
  simp

theorem FSet.card_mono {n : Nat} {A B : FSet n} (h : ∀ x, A x = true → B x = true) :
    FSet.card A ≤ FSet.card B :=
  countP_mono _ (fun x _ => h x)

theorem FSet.card_congr {n : Nat} {A B : FSet n} (h : ∀ x, A x = B x) :
    FSet.card A = FSet.card B :=
  countP_congr_bool _ (fun x _ => h x)

theorem FSet.card_partition {n : Nat} (A P : FSet n) :
    FSet.card A = FSet.card (FSet.inter A P) + FSet.card (FSet.sdiff A P) :=
  countP_partition _ A P

theorem FSet.card_union_le {n : Nat} (A B : FSet n) :
    FSet.card (FSet.union A B) ≤ FSet.card A + FSet.card B :=
  countP_union_le _ A B

theorem FSet.card_disj_union {n : Nat} {A B : FSet n} (h : FSet.Disjoint A B) :
    FSet.card (FSet.union A B) = FSet.card A + FSet.card B :=
  countP_disj_add _ A B (fun x _ => h x)

theorem FSet.card_singleton {n : Nat} (y : Fin n) :
    FSet.card (fun x : Fin n => x == y) = 1 :=
  countP_eq_one_of_mem_nodup (List.finRange n) y (List.nodup_finRange n) (List.mem_finRange y)

theorem FSet.card_erase {n : Nat} {A : FSet n} {y : Fin n} (hy : A y = true) :
    FSet.card (FSet.erase A y) + 1 = FSet.card A := by
  have hpart := FSet.card_partition A (fun x => x == y)
  have h1 : FSet.card (FSet.inter A (fun x => x == y)) = 1 := by
    have heq : ∀ x, FSet.inter A (fun z => z == y) x = (x == y) := fun x => by
      unfold FSet.inter
      by_cases hxy : x = y
      · subst hxy; simp [hy]
      · simp [beq_eq_false_iff_ne.mpr hxy]
    rw [FSet.card_congr heq, FSet.card_singleton]
  have h2 : FSet.card (FSet.sdiff A (fun x => x == y)) = FSet.card (FSet.erase A y) :=
    FSet.card_congr (fun x => by unfold FSet.sdiff FSet.erase; cases (x == y) <;> simp [bne])
  omega

theorem FSet.card_insert_of_false {n : Nat} {A : FSet n} {y : Fin n} (hy : A y = false) :
    FSet.card (FSet.insert y A) = FSet.card A + 1 := by
  have hdisj : FSet.Disjoint (fun x => x == y) A := fun x hx => by
    have : x = y := beq_iff_eq.mp hx
    subst this; exact hy
  have h := FSet.card_disj_union hdisj
  rw [FSet.card_singleton] at h
  change FSet.card (FSet.union (fun x => x == y) A) = FSet.card A + 1
  omega

theorem FSet.card_ofList_nodup {n : Nat} (w : List (Fin n)) (hnd : w.Nodup) :
    FSet.card (FSet.ofList w) = w.length := by
  induction w with
  | nil =>
    have heq : FSet.ofList (n := n) [] = FSet.empty := rfl
    rw [heq, FSet.card_empty]; rfl
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    have hnot : FSet.ofList tl a = false := by
      unfold FSet.ofList
      cases hc : tl.contains a
      · rfl
      · exfalso; exact hnd.1 (List.contains_iff_mem.mp hc)
    have heq : ∀ x, FSet.ofList (a :: tl) x = FSet.insert a (FSet.ofList tl) x := fun x => by
      unfold FSet.ofList FSet.insert
      by_cases hxa : x = a
      · subst hxa; simp
      · simp [hxa, beq_eq_false_iff_ne.mpr hxa]
    rw [FSet.card_congr heq, FSet.card_insert_of_false hnot, ih hnd.2]
    simp

theorem FSet.card_sdiff_insert_nodup {n : Nat} (p₀ : Fin n) (w : List (Fin n))
    (hnd : w.Nodup) (hp₀ : p₀ ∉ w) :
    FSet.card (FSet.sdiff FSet.univ (FSet.insert p₀ (FSet.ofList w))) + w.length + 1 = n := by
  have hpart := FSet.card_partition (FSet.univ (n := n)) (FSet.insert p₀ (FSet.ofList w))
  rw [FSet.card_univ] at hpart
  have hnot : FSet.ofList w p₀ = false := by
    unfold FSet.ofList
    cases hc : w.contains p₀
    · rfl
    · exfalso; exact hp₀ (List.contains_iff_mem.mp hc)
  have hinter : FSet.card (FSet.inter FSet.univ (FSet.insert p₀ (FSet.ofList w))) = w.length + 1 := by
    have heq : ∀ x, FSet.inter FSet.univ (FSet.insert p₀ (FSet.ofList w)) x =
        FSet.insert p₀ (FSet.ofList w) x := fun x => by unfold FSet.inter FSet.univ; simp
    rw [FSet.card_congr heq, FSet.card_insert_of_false hnot, FSet.card_ofList_nodup w hnd]
  omega

theorem FSet.card_sdiff_insert_append_byz {n : Nat} (B : FSet n) (p₀ l : Fin n) (w : List (Fin n))
    (hl_not : FSet.insert p₀ (FSet.ofList w) l = false) (hlB : B l = true) :
    FSet.card (FSet.sdiff B (FSet.insert p₀ (FSet.ofList (w ++ [l])))) + 1 =
      FSet.card (FSet.sdiff B (FSet.insert p₀ (FSet.ofList w))) := by
  have hmem : FSet.sdiff B (FSet.insert p₀ (FSet.ofList w)) l = true := by
    unfold FSet.sdiff; simp [hlB, hl_not]
  have heq : ∀ x, FSet.sdiff B (FSet.insert p₀ (FSet.ofList (w ++ [l]))) x =
      FSet.erase (FSet.sdiff B (FSet.insert p₀ (FSet.ofList w))) l x := fun x => by
    unfold FSet.sdiff FSet.erase FSet.insert FSet.ofList
    by_cases hxl : x = l
    · subst hxl; simp
    · have hne : (x != l) = true := bne_iff_ne.mpr hxl
      simp [hne, hxl]
  rw [FSet.card_congr heq]
  exact FSet.card_erase hmem

theorem FSet.card_sdiff_insert_append_nonByz {n : Nat} (B : FSet n) (p₀ l : Fin n) (w : List (Fin n))
    (hlB : B l = false) :
    FSet.card (FSet.sdiff B (FSet.insert p₀ (FSet.ofList (w ++ [l])))) =
      FSet.card (FSet.sdiff B (FSet.insert p₀ (FSet.ofList w))) := by
  refine FSet.card_congr fun x => ?_
  unfold FSet.sdiff FSet.insert FSet.ofList
  by_cases hxl : x = l
  · subst hxl; simp [hlB]
  · simp [hxl]

/-! ### Exact Model Definitions (matching `Defs.lean` and `LocalMajority.lean`) -/

def fastRoundBound (m d b : Nat) : Nat :=
  max (2 * m + 2 * d) (b + 1) + 2 * b

theorem fastRoundBound_le_iff {n m d b : Nat} :
    fastRoundBound m d b ≤ n ↔ 2 * m + 2 * d + 2 * b ≤ n ∧ 3 * b + 1 ≤ n := by
  unfold fastRoundBound
  omega

def lastProc {P : Type} (p₀ : P) (u : List P) : P :=
  u.getLastD p₀

@[simp] theorem lastProc_nil {P : Type} (p₀ : P) : lastProc p₀ [] = p₀ := rfl

@[simp] theorem lastProc_append_singleton {P : Type} (p₀ : P) (u : List P) (q : P) :
    lastProc p₀ (u ++ [q]) = q := by
  simp [lastProc]

abbrev Scenario (n : Nat) (V : Type) := List (Fin n) → V
abbrev View (n : Nat) (V : Type) (k : Nat) := (u : List (Fin n)) → u.length < k → V

def viewOf {n : Nat} {V : Type} (σ : Scenario n V) (k : Nat) (p : Fin n) : View n V k :=
  fun u _ => σ (u ++ [p])

abbrev Algorithm (n : Nat) (V : Type) (k : Nat) := Fin n → View n V k → V

structure IsScenarioWith {n : Nat} {V : Type} (p₀ : Fin n) (m d b k : Nat)
    (B D : FSet n) (σ : Scenario n V) : Prop where
  disjoint : FSet.Disjoint B D
  card_B : FSet.card B ≤ b
  card_D : FSet.card D ≤ m
  correct_honest : ∀ (u : List (Fin n)), u.length < k →
    B (lastProc p₀ u) = false → D (lastProc p₀ u) = false →
    ∀ q : Fin n, σ (u ++ [q]) = σ u
  partial_honest : ∀ p : Fin n, D p = true → ∀ l < k,
    ∃ T : FSet n, FSet.card T ≤ d ∧
      ∀ (u : List (Fin n)), u.length = l → lastProc p₀ u = p →
        ∀ q : Fin n, T q = false → σ (u ++ [q]) = σ u

structure SolvesBA {n : Nat} {V : Type} (p₀ : Fin n) (m d b k : Nat)
    (F : Algorithm n V k) : Prop where
  validity : ∀ (σ : Scenario n V) (B D : FSet n),
    IsScenarioWith p₀ m d b k B D σ → B p₀ = false →
    ∀ p : Fin n, B p = false → F p (viewOf σ k p) = σ []
  agreement : ∀ (σ : Scenario n V) (B D : FSet n),
    IsScenarioWith p₀ m d b k B D σ →
    ∀ p : Fin n, B p = false → ∀ q : Fin n, B q = false →
      F p (viewOf σ k p) = F q (viewOf σ k q)

/-! ### Voting helpers: `strictMajorityOn`, `lm2Step`, and `optVote` -/

section Voting

variable {n : Nat} {V : Type} [DecidableEq V]

noncomputable def strictMajorityOn (bot : V) (S : FSet n) (f : Fin n → V) : V :=
  open Classical in
  if h : ∃ v : V, FSet.card S < 2 * FSet.card (fun x => S x && decide (f x = v)) then
    Classical.choose h
  else
    bot

theorem strictMajority_unique {S : FSet n} {f : Fin n → V} {v₁ v₂ : V}
    (h₁ : FSet.card S < 2 * FSet.card (fun x => S x && decide (f x = v₁)))
    (h₂ : FSet.card S < 2 * FSet.card (fun x => S x && decide (f x = v₂))) : v₁ = v₂ := by
  apply Classical.byContradiction
  intro hne
  have hdisj : FSet.Disjoint (fun x => S x && decide (f x = v₁))
      (fun x => S x && decide (f x = v₂)) := fun x hx => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
    simp [hx.1, show f x ≠ v₂ from fun he => hne (hx.2.symm.trans he)]
  have hsub : FSet.card (FSet.union (fun x => S x && decide (f x = v₁))
      (fun x => S x && decide (f x = v₂))) ≤ FSet.card S :=
    FSet.card_mono fun x hx => by
      unfold FSet.union at hx
      cases hSx : S x <;> simp [hSx] at hx ⊢
  rw [FSet.card_disj_union hdisj] at hsub
  omega

theorem strictMajorityOn_eq_of_lt {bot : V} {S : FSet n} {f : Fin n → V} {v : V}
    (hv : FSet.card S < 2 * FSet.card (fun x => S x && decide (f x = v))) :
    strictMajorityOn bot S f = v := by
  unfold strictMajorityOn
  split
  · rename_i hex
    exact strictMajority_unique (Classical.choose_spec hex) hv
  · rename_i hno
    exact absurd ⟨v, hv⟩ hno

theorem strictMajorityOn_eq_of_bad {bot : V} {S bad : FSet n} {f : Fin n → V} {v : V}
    (hgood : ∀ x, S x = true → bad x = false → f x = v)
    (hcard : 2 * FSet.card (FSet.inter S bad) < FSet.card S) :
    strictMajorityOn bot S f = v := by
  refine strictMajorityOn_eq_of_lt ?_
  have hsub : FSet.card (FSet.sdiff S bad) ≤
      FSet.card (fun x => S x && decide (f x = v)) :=
    FSet.card_mono fun x hx => by
      unfold FSet.sdiff at hx
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx
      simp [hx.1, hgood x hx.1 hx.2]
  have hpart := FSet.card_partition S bad
  omega

/-- Single-step `LM₂` aggregation over `P \ {x}`. -/
noncomputable def lm2Step (bot : V) (x : Fin n) (g : Fin n → V) : V :=
  strictMajorityOn bot (FSet.erase FSet.univ x) g

/-- Lemma 5 (`lemma_lm2_step_valid`): if `2m + 2d + 2b ≤ n`, `2b + 1 < n`, and
`lastProc p₀ pref ∉ B`, then `lm2Step` recovers `σ pref` for EVERY recipient `p : Fin n`. -/
theorem lemma_lm2_step_valid {bot : V} {p₀ : Fin n} {m d b k : Nat} {B D : FSet n}
    {σ : Scenario n V} {pref : List (Fin n)} (hσ : IsScenarioWith p₀ m d b k B D σ)
    (hn1 : 2 * m + 2 * d + 2 * b ≤ n) (hn2 : 2 * b + 1 < n)
    (hlen : pref.length + 2 ≤ k) (hpB : B (lastProc p₀ pref) = false) (p : Fin n) :
    lm2Step bot (lastProc p₀ pref) (fun p₁ => σ (pref ++ [p₁, p])) = σ pref := by
  let x := lastProc p₀ pref
  change lm2Step bot x (fun p₁ => σ (pref ++ [p₁, p])) = σ pref
  have her : FSet.card (FSet.erase FSet.univ x) + 1 = n := by
    have h := FSet.card_erase (A := FSet.univ (n := n)) (y := x) rfl
    rwa [FSet.card_univ] at h
  by_cases hd0 : d = 0
  · refine strictMajorityOn_eq_of_bad (bad := B) (fun p₁ _ hp₁B => ?_) ?_
    · have hstep1 : σ (pref ++ [p₁]) = σ pref := by
        cases hxD : D x
        · exact hσ.correct_honest pref (by omega) hpB hxD p₁
        · obtain ⟨T, hT, hrel⟩ := hσ.partial_honest x hxD pref.length (by omega)
          have hT0 : T p₁ = false := by
            cases hTp : T p₁
            · rfl
            · exfalso
              have h1 : FSet.card (fun z => z == p₁) ≤ FSet.card T :=
                FSet.card_mono fun z hz => by
                  have : z = p₁ := beq_iff_eq.mp hz; subst this; exact hTp
              rw [FSet.card_singleton] at h1; omega
          exact hrel pref rfl rfl p₁ hT0
      have hstep2 : σ (pref ++ [p₁, p]) = σ (pref ++ [p₁]) := by
        cases hp₁D : D p₁
        · have h2 := hσ.correct_honest (pref ++ [p₁]) (by simp; omega)
            (by simp [hp₁B]) (by simp [hp₁D]) p
          simpa [List.append_assoc] using h2
        · obtain ⟨T, hT, hrel⟩ := hσ.partial_honest p₁ hp₁D (pref.length + 1) (by omega)
          have hT0 : T p = false := by
            cases hTp : T p
            · rfl
            · exfalso
              have h1 : FSet.card (fun z => z == p) ≤ FSet.card T :=
                FSet.card_mono fun z hz => by
                  have : z = p := beq_iff_eq.mp hz; subst this; exact hTp
              rw [FSet.card_singleton] at h1; omega
          have h2 := hrel (pref ++ [p₁]) (by simp) (by simp) p hT0
          simpa [List.append_assoc] using h2
      exact hstep2.trans hstep1
    · have hle : FSet.card (FSet.inter (FSet.erase FSet.univ x) B) ≤ FSet.card B :=
        FSet.card_mono fun z hz => by unfold FSet.inter at hz; exact (Bool.and_eq_true .. |>.mp hz).2
      have hB := hσ.card_B
      omega
  · cases hxD : D x
    · refine strictMajorityOn_eq_of_bad (bad := FSet.union B D) (fun p₁ _ hnot => ?_) ?_
      · unfold FSet.union at hnot
        have h1 : B p₁ = false ∧ D p₁ = false := Bool.or_eq_false_iff.mp hnot
        have hs1 := hσ.correct_honest pref (by omega) hpB hxD p₁
        have hs2 := hσ.correct_honest (pref ++ [p₁]) (by simp; omega)
          (by simp [h1.1]) (by simp [h1.2]) p
        exact (by simpa [List.append_assoc] using hs2 : σ (pref ++ [p₁, p]) = σ (pref ++ [p₁])).trans hs1
      · have hle : FSet.card (FSet.inter (FSet.erase FSet.univ x) (FSet.union B D)) ≤
            FSet.card (FSet.union B D) :=
          FSet.card_mono fun z hz => by unfold FSet.inter at hz; exact (Bool.and_eq_true .. |>.mp hz).2
        have hu := FSet.card_union_le B D
        have hB := hσ.card_B; have hD := hσ.card_D
        omega
    · obtain ⟨T₀, hT₀, hrel₀⟩ := hσ.partial_honest x hxD pref.length (by omega)
      refine strictMajorityOn_eq_of_bad
        (bad := FSet.union (FSet.union B (FSet.erase D x)) T₀) (fun p₁ hp₁ hnot => ?_) ?_
      · unfold FSet.erase FSet.univ at hp₁
        have hp₁ne : p₁ ≠ x := bne_iff_ne.mp (Bool.and_eq_true .. |>.mp hp₁).2
        unfold FSet.union FSet.erase at hnot
        have h1 := Bool.or_eq_false_iff.mp hnot
        have h2 := Bool.or_eq_false_iff.mp h1.1
        have hp₁B : B p₁ = false := h2.1
        have hp₁D : D p₁ = false := by
          have hbne : (p₁ != x) = true := bne_iff_ne.mpr hp₁ne
          simpa [hbne] using h2.2
        have hp₁T : T₀ p₁ = false := h1.2
        have hs1 := hrel₀ pref rfl rfl p₁ hp₁T
        have hs2 := hσ.correct_honest (pref ++ [p₁]) (by simp; omega)
          (by simp [hp₁B]) (by simp [hp₁D]) p
        exact (by simpa [List.append_assoc] using hs2 : σ (pref ++ [p₁, p]) = σ (pref ++ [p₁])).trans hs1
      · have hle : FSet.card (FSet.inter (FSet.erase FSet.univ x)
            (FSet.union (FSet.union B (FSet.erase D x)) T₀)) ≤
            FSet.card (FSet.union (FSet.union B (FSet.erase D x)) T₀) :=
          FSet.card_mono fun z hz => by unfold FSet.inter at hz; exact (Bool.and_eq_true .. |>.mp hz).2
        have hu1 := FSet.card_union_le (FSet.union B (FSet.erase D x)) T₀
        have hu2 := FSet.card_union_le B (FSet.erase D x)
        have hDer := FSet.card_erase hxD
        have hB := hσ.card_B; have hD := hσ.card_D
        omega

/-- Threshold-guarded strict majority over active (`some`) entries in `g : Fin n → Option V` on `S`:
returns `some v` iff `v` holds a strict majority among active entries AND occurs at least `thresh`
times; otherwise returns `none`. -/
noncomputable def optVote (S : FSet n) (g : Fin n → Option V) (thresh : Nat) : Option V :=
  open Classical in
  let act : FSet n := fun x => S x && (g x).isSome
  if h : ∃ v : V,
      FSet.card act < 2 * FSet.card (fun x => S x && decide (g x = some v)) ∧
      thresh ≤ FSet.card (fun x => S x && decide (g x = some v)) then
    some (Classical.choose h)
  else
    none

theorem optVote_unique {S : FSet n} {g : Fin n → Option V} {v₁ v₂ : V}
    (h₁ : FSet.card (fun x => S x && (g x).isSome) <
      2 * FSet.card (fun x => S x && decide (g x = some v₁)))
    (h₂ : FSet.card (fun x => S x && (g x).isSome) <
      2 * FSet.card (fun x => S x && decide (g x = some v₂))) : v₁ = v₂ := by
  apply Classical.byContradiction
  intro hne
  have hdisj : FSet.Disjoint (fun x => S x && decide (g x = some v₁))
      (fun x => S x && decide (g x = some v₂)) := fun x hx => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
    simp [hx.1, show g x ≠ some v₂ from fun he => hne (Option.some.inj (hx.2.symm.trans he))]
  have hsub : FSet.card (FSet.union (fun x => S x && decide (g x = some v₁))
      (fun x => S x && decide (g x = some v₂))) ≤
      FSet.card (fun x => S x && (g x).isSome) :=
    FSet.card_mono fun x hx => by
      unfold FSet.union at hx
      rcases Bool.or_eq_true .. |>.mp hx with h | h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        simp [h.1, h.2]
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        simp [h.1, h.2]
  rw [FSet.card_disj_union hdisj] at hsub
  omega

theorem optVote_congr {S : FSet n} {g₁ g₂ : Fin n → Option V} {thresh : Nat}
    (h : ∀ x, S x = true → g₁ x = g₂ x) :
    optVote S g₁ thresh = optVote S g₂ thresh := by
  have hact : FSet.card (fun x => S x && (g₁ x).isSome) =
      FSet.card (fun x => S x && (g₂ x).isSome) :=
    FSet.card_congr fun x => by
      cases hSx : S x
      · simp
      · simp [h x hSx]
  have hcnt : ∀ v : V, FSet.card (fun x => S x && decide (g₁ x = some v)) =
      FSet.card (fun x => S x && decide (g₂ x = some v)) := fun v =>
    FSet.card_congr fun x => by
      cases hSx : S x
      · simp
      · simp [h x hSx]
  unfold optVote
  dsimp only
  split <;> split
  · rename_i h₁ h₂
    let v₁ := Classical.choose h₁
    let v₂ := Classical.choose h₂
    have hspec₁ : FSet.card (fun x => S x && (g₁ x).isSome) <
        2 * FSet.card (fun x => S x && decide (g₁ x = some v₁)) := (Classical.choose_spec h₁).1
    have hspec₂ : FSet.card (fun x => S x && (g₂ x).isSome) <
        2 * FSet.card (fun x => S x && decide (g₂ x = some v₂)) := (Classical.choose_spec h₂).1
    rw [hact, hcnt v₁] at hspec₁
    exact congrArg some (optVote_unique hspec₁ hspec₂)
  · rename_i h₁ h₂
    obtain ⟨v, hv1, hv2⟩ := h₁
    rw [hact, hcnt] at hv1
    rw [hcnt] at hv2
    exact absurd ⟨v, hv1, hv2⟩ h₂
  · rename_i h₁ h₂
    obtain ⟨v, hv1, hv2⟩ := h₂
    rw [← hact, ← hcnt] at hv1
    rw [← hcnt] at hv2
    exact absurd ⟨v, hv1, hv2⟩ h₁
  · rfl

theorem optVote_eq_some {S : FSet n} {g : Fin n → Option V} {thresh : Nat} {v : V}
    (hmaj : FSet.card (fun x => S x && (g x).isSome) <
      2 * FSet.card (fun x => S x && decide (g x = some v)))
    (hth : thresh ≤ FSet.card (fun x => S x && decide (g x = some v))) :
    optVote S g thresh = some v := by
  unfold optVote
  dsimp only
  split
  · rename_i hex
    exact congrArg some (optVote_unique (Classical.choose_spec hex).1 hmaj)
  · rename_i hno
    exact absurd ⟨v, hmaj, hth⟩ hno

theorem optVote_eq_some_of_good_gt_bad {S : FSet n} {g : Fin n → Option V} {thresh : Nat} {v : V}
    (hgt : FSet.card (fun x => S x && (g x).isSome && decide (g x ≠ some v)) <
      FSet.card (fun x => S x && decide (g x = some v)))
    (hth : thresh ≤ FSet.card (fun x => S x && decide (g x = some v))) :
    optVote S g thresh = some v := by
  refine optVote_eq_some ?_ hth
  have hpart := FSet.card_partition (fun x => S x && (g x).isSome) (fun x => decide (g x = some v))
  have heq1 : FSet.card (FSet.inter (fun x => S x && (g x).isSome) (fun x => decide (g x = some v))) =
      FSet.card (fun x => S x && decide (g x = some v)) :=
    FSet.card_congr fun x => by
      dsimp only [FSet.inter]
      cases hSx : S x
      · simp
      · cases hgx : g x with
        | none => simp
        | some u => simp
  have heq2 : FSet.card (FSet.sdiff (fun x => S x && (g x).isSome) (fun x => decide (g x = some v))) =
      FSet.card (fun x => S x && (g x).isSome && decide (g x ≠ some v)) :=
    FSet.card_congr fun x => by
      dsimp only [FSet.sdiff]
      cases hSx : S x
      · simp
      · cases hgx : g x with
        | none => simp
        | some u => by_cases hEq : u = v <;> simp [hEq]
  omega

theorem optVote_safe_of_bad {S bad : FSet n} {g : Fin n → Option V} {thresh : Nat} {v : V}
    (hsafe : ∀ x, S x = true → bad x = false → g x = some v ∨ g x = none)
    (hbad : FSet.card (FSet.inter S bad) < thresh) :
    optVote S g thresh = some v ∨ optVote S g thresh = none := by
  unfold optVote
  dsimp only
  split
  · rename_i hex
    let w := Classical.choose hex
    have hw := Classical.choose_spec hex
    by_cases hwv : w = v
    · exact Or.inl (congrArg some hwv)
    · exfalso
      have hsub : FSet.card (fun x => S x && decide (g x = some w)) ≤
          FSet.card (FSet.inter S bad) :=
        FSet.card_mono fun x hx => by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
          unfold FSet.inter
          cases hb : bad x
          · exfalso
            rcases hsafe x hx.1 hb with hv | hn
            · exact hwv (Option.some.inj (hx.2.symm.trans hv))
            · rw [hn] at hx; cases hx.2
          · simp [hx.1]
      have hw2 : thresh ≤ FSet.card (fun x => S x && decide (g x = some w)) := hw.2
      omega
  · exact Or.inr rfl

end Voting

/-! ### Two-Phase Abstention-and-Fallback EIG (`abstainResolve` and `fastBAAlg`) -/

section FastBA

variable {n : Nat} {V : Type} [DecidableEq V]

/-- Recursive tree resolution over `M : List (Fin n) → V` (where `M w` is the 2-round `LM₂`
value at node `w` of depth `|w| ≤ b`):
- Height `0` (leaves `|w| = b`): `some (M w)`.
- Height `h = r + 1` (`1 ≤ h ≤ b`):
  Let `S = univ \ (p₀ :: w)` and `Z = |{l ∈ S : child(l) = none}|`.
  - If `h ≤ Z`: fall back directly to `some (M w)`.
  - If `Z < h`: run `optVote S child thresh`, where
    - **Phase 1 (`h ≤ 2 * m - 1`)**: `thresh = b + d + 1`;
    - **Phase 2 (`2 * m ≤ h`)**: `thresh = 0` (strict majority of active `some` entries). -/
noncomputable def abstainResolve (m d b : Nat) (p₀ : Fin n) (M : List (Fin n) → V) :
    Nat → List (Fin n) → Option V
  | 0, w => some (M w)
  | r + 1, w =>
    let S := FSet.sdiff FSet.univ (FSet.insert p₀ (FSet.ofList w))
    let g := fun l => abstainResolve m d b p₀ M r (w ++ [l])
    let Z := FSet.card (fun l => S l && (g l).isNone)
    if r + 1 ≤ Z then
      some (M w)
    else
      let thresh := if r + 1 ≤ 2 * m - 1 then b + d + 1 else 0
      optVote S g thresh

/-- The `(b + 2)`-round Byzantine agreement algorithm `fastBAAlg` achieving `fastRoundBound m d b ≤ n`. -/
noncomputable def fastBAAlg (bot : V) (m d b : Nat) (p₀ : Fin n) : Algorithm n V (b + 2) :=
  fun _p v =>
    let M : List (Fin n) → V := fun w =>
      if hw : w.length ≤ b then
        lm2Step bot (lastProc p₀ w) fun q => v (w ++ [q]) (by simp; omega)
      else
        bot
    (abstainResolve m d b p₀ M b []).getD bot

private theorem lm2_of_viewOf {bot : V} {p₀ : Fin n} {m d b : Nat} {B D : FSet n}
    {σ : Scenario n V} (hσ : IsScenarioWith p₀ m d b (b + 2) B D σ)
    (hn : fastRoundBound m d b ≤ n) (hn2 : 2 ≤ n) (p : Fin n)
    {w : List (Fin n)} (hw : w.length ≤ b) (hxB : B (lastProc p₀ w) = false) :
    (if _ : w.length ≤ b then
      lm2Step bot (lastProc p₀ w) fun q => viewOf σ (b + 2) p (w ++ [q]) (by simp; omega)
    else bot) = σ w := by
  have ⟨h2m2d, h3b1⟩ := fastRoundBound_le_iff.mp hn
  have h2b1 : 2 * b + 1 < n := by omega
  simp only [hw, ↓reduceDIte, viewOf]
  have heq : (fun q => σ (w ++ [q] ++ [p])) = (fun q => σ (w ++ [q, p])) := by
    funext q; simp [List.append_assoc]
  rw [heq]
  exact lemma_lm2_step_valid hσ h2m2d h2b1 (by omega) hxB p

/-- Helper: counting `good = some v` votes from `S \ bad` when at most `Z` elements of `S` are `none`
and every `l ∈ S \ bad` outputs `some v ∨ none`. -/
private theorem cnt_ge_sdiff_sub_Z {S bad : FSet n} {g : Fin n → Option V} {v : V}
    (hsafe : ∀ l, S l = true → bad l = false → g l = some v ∨ g l = none) :
    FSet.card (FSet.sdiff S bad) ≤
      FSet.card (fun l => S l && decide (g l = some v)) +
      FSet.card (fun l => S l && (g l).isNone) := by
  have h1 : FSet.card (FSet.sdiff S bad) ≤
      FSet.card (FSet.union (fun l => S l && decide (g l = some v))
        (fun l => S l && (g l).isNone)) :=
    FSet.card_mono fun l hl => by
      unfold FSet.sdiff at hl
      have ⟨hSl, hbl⟩ := Bool.and_eq_true .. |>.mp hl
      have hbl' : bad l = false := Bool.not_eq_true' .. |>.mp hbl
      unfold FSet.union
      rcases hsafe l hSl hbl' with hv | hn
      · simp [hSl, hv]
      · simp [hSl, hn]
  have h2 := FSet.card_union_le (fun l => S l && decide (g l = some v))
    (fun l => S l && (g l).isNone)
  omega

/-- Helper: active wrong votes are bounded by `S ∩ bad` whenever every `l ∈ S \ bad` outputs
`some v ∨ none`. -/
private theorem wrong_le_inter_bad {S bad : FSet n} {g : Fin n → Option V} {v : V}
    (hsafe : ∀ l, S l = true → bad l = false → g l = some v ∨ g l = none) :
    FSet.card (fun l => S l && (g l).isSome && decide (g l ≠ some v)) ≤
      FSet.card (FSet.inter S bad) :=
  FSet.card_mono fun l hl => by
    have ⟨h1, hne⟩ := Bool.and_eq_true .. |>.mp hl
    have ⟨hSl, hsome⟩ := Bool.and_eq_true .. |>.mp h1
    have hne' : g l ≠ some v := of_decide_eq_true hne
    unfold FSet.inter
    cases hbl : bad l
    · exfalso
      rcases hsafe l hSl hbl with hv | hn
      · exact hne' hv
      · rw [hn] at hsome; cases hsome
    · simp [hSl]

/-- Helper: when every `l ∈ S \ bad` outputs `some v` directly (no `none`), `cnt(v) ≥ |S \ bad|`. -/
private theorem cnt_ge_sdiff_exact {S bad : FSet n} {g : Fin n → Option V} {v : V}
    (hexact : ∀ l, S l = true → bad l = false → g l = some v) :
    FSet.card (FSet.sdiff S bad) ≤ FSet.card (fun l => S l && decide (g l = some v)) :=
  FSet.card_mono fun l hl => by
    unfold FSet.sdiff at hl
    have ⟨hSl, hbl⟩ := Bool.and_eq_true .. |>.mp hl
    simp [hSl, hexact l hSl (Bool.not_eq_true' .. |>.mp hbl)]

omit [DecidableEq V] in
/-- Helper: existence of faulty-recipient set `T` of size `≤ d` (or `∅` when `x ∉ D`) for non-Byz `x`. -/
private theorem exists_T_honest {p₀ : Fin n} {m d b k : Nat} {B D : FSet n} {σ : Scenario n V}
    (hσ : IsScenarioWith p₀ m d b k B D σ) {w : List (Fin n)} (hlen : w.length < k)
    (hxB : B (lastProc p₀ w) = false) :
    ∃ T : FSet n, FSet.card T ≤ (if D (lastProc p₀ w) = true then d else 0) ∧
      ∀ q : Fin n, T q = false → σ (w ++ [q]) = σ w := by
  cases hxD : D (lastProc p₀ w)
  · refine ⟨FSet.empty, by simp [FSet.card_empty], fun q _ => ?_⟩
    exact hσ.correct_honest w hlen hxB hxD q
  · obtain ⟨T, hT, hrel⟩ := hσ.partial_honest (lastProc p₀ w) hxD w.length hlen
    exact ⟨T, by simp [hT], fun q hq => hrel w rfl rfl q hq⟩

/-- Helper: `S_w ∩ B = B \ (p₀ :: w)`. -/
private theorem inter_S_B_eq_sdiff {B : FSet n} (p₀ : Fin n) (w : List (Fin n)) :
    FSet.card (FSet.inter (FSet.sdiff FSet.univ (FSet.insert p₀ (FSet.ofList w))) B) =
      FSet.card (FSet.sdiff B (FSet.insert p₀ (FSet.ofList w))) :=
  FSet.card_congr fun x => by
    unfold FSet.inter FSet.sdiff FSet.univ
    cases B x <;> cases FSet.insert p₀ (FSet.ofList w) x <;> simp

/-- Helper: for `l ∈ S_w`, `w ++ [l]` preserves `Nodup` and `p₀ ∉ w ++ [l]`. -/
private theorem append_nodup_of_mem_S {p₀ l : Fin n} {w : List (Fin n)}
    (hnd : w.Nodup) (hp₀ : p₀ ∉ w)
    (hlS : FSet.sdiff FSet.univ (FSet.insert p₀ (FSet.ofList w)) l = true) :
    (w ++ [l]).Nodup ∧ p₀ ∉ w ++ [l] := by
  unfold FSet.sdiff FSet.univ FSet.insert FSet.ofList at hlS
  simp only [Bool.true_and, Bool.not_eq_true', Bool.or_eq_false_iff] at hlS
  have hlp₀ : l ≠ p₀ := fun he => by subst he; simp at hlS
  have hlw : l ∉ w := fun hm => by rw [List.contains_iff_mem.mpr hm] at hlS; simp at hlS
  constructor
  · rw [List.nodup_append]
    refine ⟨hnd, by simp, fun a ha b hb => ?_⟩
    simp at hb; subst hb
    exact fun he => hlw (he ▸ ha)
  · intro hm
    rcases List.mem_append.mp hm with h | h
    · exact hp₀ h
    · simp at h; exact hlp₀ h.symm

private theorem lastProc_mem_list {n : Nat} :
    ∀ (p₀ a : Fin n) (tl : List (Fin n)), lastProc p₀ (a :: tl) ∈ a :: tl
  | _, a, [] => by simp [lastProc]
  | p₀, a, b :: bs => by
    have hstep : lastProc p₀ (a :: b :: bs) = lastProc b (b :: bs) := by
      simp [lastProc, List.getLast?_eq_some_getLast (List.cons_ne_nil b bs)]
    rw [hstep]
    exact List.mem_cons_of_mem a (lastProc_mem_list b b bs)

private theorem lastProc_mem_insert (p₀ : Fin n) :
    ∀ w : List (Fin n), FSet.insert p₀ (FSet.ofList w) (lastProc p₀ w) = true
  | [] => by unfold FSet.insert; simp
  | a :: tl => by
    have hmem := lastProc_mem_list p₀ a tl
    dsimp only [FSet.insert, FSet.ofList]
    rw [List.contains_iff_mem.mpr hmem]
    simp

private theorem ne_lastProc_of_mem_S {p₀ l : Fin n} {w : List (Fin n)}
    (hlS : FSet.sdiff FSet.univ (FSet.insert p₀ (FSet.ofList w)) l = true) :
    l ≠ lastProc p₀ w := by
  intro he; subst he
  have hin := lastProc_mem_insert p₀ w
  unfold FSet.sdiff FSet.univ at hlS
  simp [hin] at hlS

/-! ### Theorem 1: Non-Byzantine Node Invariants (Parts A, B, C) -/

section NonByzantineInvariants

variable {p₀ : Fin n} {m d b : Nat} {B D : FSet n} {σ : Scenario n V}
variable {M : List (Fin n) → V}

/-- **Part A (`b ≤ 2 * m - 1`)**: Every non-Byzantine node at every height `h ≤ b` evaluates to
`some (σ w)`. -/
theorem abstainResolve_partA
    (hσ : IsScenarioWith p₀ m d b (b + 2) B D σ)
    (hn : fastRoundBound m d b ≤ n)
    (hM : ∀ w : List (Fin n), w.length ≤ b → B (lastProc p₀ w) = false → M w = σ w)
    (hbm : b ≤ 2 * m - 1) :
    ∀ (h : Nat) (w : List (Fin n)),
      w.Nodup → p₀ ∉ w → w.length + h = b → B (lastProc p₀ w) = false →
      abstainResolve m d b p₀ M h w = some (σ w) := by
  have ⟨h2m2d, h3b1⟩ := fastRoundBound_le_iff.mp hn
  intro h
  induction h with
  | zero =>
    intro w _ _ hlen hxB
    simp [abstainResolve, hM w (by omega) hxB]
  | succ r ih =>
    intro w hnd hp₀ hlen hxB
    unfold abstainResolve
    dsimp only
    let S := FSet.sdiff FSet.univ (FSet.insert p₀ (FSet.ofList w))
    let g := fun l => abstainResolve m d b p₀ M r (w ++ [l])
    let Z := FSet.card (fun l => S l && (g l).isNone)
    change (if r + 1 ≤ Z then some (M w) else optVote S g (if r + 1 ≤ 2 * m - 1 then b + d + 1 else 0)) = some (σ w)
    split
    · exact congrArg some (hM w (by omega) hxB)
    · rename_i hZlt
      have hphase : r + 1 ≤ 2 * m - 1 := by omega
      simp only [hphase, ↓reduceIte]
      obtain ⟨T, hT, hrel⟩ := exists_T_honest hσ (by omega) hxB
      let bad := FSet.union B T
      have hexact : ∀ l, S l = true → bad l = false → g l = some (σ w) := fun l hSl hbl => by
        have ⟨hnd', hp₀'⟩ := append_nodup_of_mem_S hnd hp₀ hSl
        have ⟨hlB, hlT⟩ := Bool.or_eq_false_iff.mp hbl
        have hrec := ih (w ++ [l]) hnd' hp₀' (by simp; omega) (by simpa using hlB)
        change abstainResolve m d b p₀ M r (w ++ [l]) = some (σ w)
        rw [hrec, hrel l hlT]
      have hScard : FSet.card S + w.length + 1 = n := FSet.card_sdiff_insert_nodup p₀ w hnd hp₀
      have hpart := FSet.card_partition S bad
      have hTle : FSet.card T ≤ d := by
        cases hD : D (lastProc p₀ w) <;> simp [hD] at hT <;> omega
      have hbad_le : FSet.card (FSet.inter S bad) ≤ b + d := by
        have h1 : FSet.card (FSet.inter S bad) ≤ FSet.card (FSet.union B T) :=
          FSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
        have h2 := FSet.card_union_le B T
        have hB := hσ.card_B
        omega
      have hcnt := cnt_ge_sdiff_exact hexact
      have hwrong := wrong_le_inter_bad (fun l hSl hbl => Or.inl (hexact l hSl hbl))
      refine optVote_eq_some_of_good_gt_bad ?_ ?_ <;> omega

/-- **Part (B1) (`2 * m ≤ b`, Phase 1: `h ≤ 2 * m - 1`)**: Safety — no non-Byzantine node can
ever output `some v'` for `v' ≠ σ w`. -/
theorem abstainResolve_partB1
    (hσ : IsScenarioWith p₀ m d b (b + 2) B D σ)
    (hM : ∀ w : List (Fin n), w.length ≤ b → B (lastProc p₀ w) = false → M w = σ w) :
    ∀ (h : Nat), h ≤ 2 * m - 1 → ∀ (w : List (Fin n)),
      w.Nodup → p₀ ∉ w → w.length + h = b → B (lastProc p₀ w) = false →
      abstainResolve m d b p₀ M h w = some (σ w) ∨ abstainResolve m d b p₀ M h w = none := by
  intro h
  induction h with
  | zero =>
    intro _ w _ _ hlen hxB
    exact Or.inl (by simp [abstainResolve, hM w (by omega) hxB])
  | succ r ih =>
    intro hr w hnd hp₀ hlen hxB
    unfold abstainResolve
    dsimp only
    let S := FSet.sdiff FSet.univ (FSet.insert p₀ (FSet.ofList w))
    let g := fun l => abstainResolve m d b p₀ M r (w ++ [l])
    let Z := FSet.card (fun l => S l && (g l).isNone)
    change (if r + 1 ≤ Z then some (M w) else optVote S g (if r + 1 ≤ 2 * m - 1 then b + d + 1 else 0)) = some (σ w) ∨
      (if r + 1 ≤ Z then some (M w) else optVote S g (if r + 1 ≤ 2 * m - 1 then b + d + 1 else 0)) = none
    split
    · exact Or.inl (congrArg some (hM w (by omega) hxB))
    · obtain ⟨T, hT, hrel⟩ := exists_T_honest hσ (by omega) hxB
      have hTle : FSet.card T ≤ d := by
        cases hD : D (lastProc p₀ w) <;> simp [hD] at hT <;> omega
      let bad := FSet.union B T
      refine optVote_safe_of_bad (bad := bad) (fun l hSl hbl => ?_) ?_
      · have ⟨hnd', hp₀'⟩ := append_nodup_of_mem_S hnd hp₀ hSl
        have ⟨hlB, hlT⟩ := Bool.or_eq_false_iff.mp hbl
        have hrec := ih (by omega) (w ++ [l]) hnd' hp₀' (by simp; omega) (by simpa using hlB)
        simpa [g, hrel l hlT] using hrec
      · have h1 : FSet.card (FSet.inter S bad) ≤ FSet.card (FSet.union B T) :=
          FSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
        have h2 := FSet.card_union_le B T
        have hB := hσ.card_B
        omega

/-- **Part (B2) (`h ≤ 2 * m - 1`, `b' ≤ h`)**: Cleanliness — every non-Byzantine node with at most
`h` remaining Byzantine processes in `S_w` outputs `some (σ w)`. -/
theorem abstainResolve_partB2
    (hσ : IsScenarioWith p₀ m d b (b + 2) B D σ)
    (hn : fastRoundBound m d b ≤ n)
    (hM : ∀ w : List (Fin n), w.length ≤ b → B (lastProc p₀ w) = false → M w = σ w)
    {h : Nat} (hh : h ≤ 2 * m - 1) {w : List (Fin n)}
    (hnd : w.Nodup) (hp₀ : p₀ ∉ w) (hlen : w.length + h = b)
    (hxB : B (lastProc p₀ w) = false)
    (hb' : FSet.card (FSet.sdiff B (FSet.insert p₀ (FSet.ofList w))) ≤ h) :
    abstainResolve m d b p₀ M h w = some (σ w) := by
  have ⟨h2m2d, h3b1⟩ := fastRoundBound_le_iff.mp hn
  cases h with
  | zero =>
    simp [abstainResolve, hM w (by omega) hxB]
  | succ r =>
    unfold abstainResolve
    dsimp only
    let S := FSet.sdiff FSet.univ (FSet.insert p₀ (FSet.ofList w))
    let g := fun l => abstainResolve m d b p₀ M r (w ++ [l])
    let Z := FSet.card (fun l => S l && (g l).isNone)
    change (if r + 1 ≤ Z then some (M w) else optVote S g (if r + 1 ≤ 2 * m - 1 then b + d + 1 else 0)) = some (σ w)
    split
    · exact congrArg some (hM w (by omega) hxB)
    · rename_i hZlt
      obtain ⟨T, hT, hrel⟩ := exists_T_honest hσ (by omega) hxB
      have hTle : FSet.card T ≤ d := by
        cases hD : D (lastProc p₀ w) <;> simp [hD] at hT <;> omega
      let bad := FSet.union B T
      have hsafe : ∀ l, S l = true → bad l = false → g l = some (σ w) ∨ g l = none :=
        fun l hSl hbl => by
          have ⟨hnd', hp₀'⟩ := append_nodup_of_mem_S hnd hp₀ hSl
          have ⟨hlB, hlT⟩ := Bool.or_eq_false_iff.mp hbl
          have hrec := abstainResolve_partB1 hσ hM r (by omega) (w ++ [l]) hnd' hp₀'
            (by simp; omega) (by simpa using hlB)
          simpa [g, hrel l hlT] using hrec
      have hScard : FSet.card S + w.length + 1 = n := FSet.card_sdiff_insert_nodup p₀ w hnd hp₀
      have hpart := FSet.card_partition S bad
      have hbad_le : FSet.card (FSet.inter S bad) ≤ (r + 1) + d := by
        have h1 : FSet.card (FSet.inter S bad) ≤
            FSet.card (FSet.union (FSet.inter S B) (FSet.inter S T)) :=
          FSet.card_mono fun z hz => by
            dsimp only [FSet.inter, FSet.union, bad] at hz ⊢
            cases hSz : S z <;> cases hBz : B z <;> cases hTz : T z <;> simp_all
        have h2 := FSet.card_union_le (FSet.inter S B) (FSet.inter S T)
        have h3 : FSet.card (FSet.inter S B) =
            FSet.card (FSet.sdiff B (FSet.insert p₀ (FSet.ofList w))) := inter_S_B_eq_sdiff p₀ w
        have h4 : FSet.card (FSet.inter S T) ≤ FSet.card T :=
          FSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
        omega
      have hcnt : FSet.card (FSet.sdiff S bad) ≤
          FSet.card (fun l => S l && decide (g l = some (σ w))) + Z := cnt_ge_sdiff_sub_Z hsafe
      have hwrong := wrong_le_inter_bad hsafe
      refine optVote_eq_some_of_good_gt_bad ?_ ?_ <;> omega

/-- **Part (B3) (Boundary `b = 2 * m`, `h = 2 * m - 1`, `x ∉ D`)**: Every correct node at height
`2 * m - 1` when `b = 2 * m` outputs `some (σ w)`. -/
theorem abstainResolve_partB3
    (hσ : IsScenarioWith p₀ m d b (b + 2) B D σ)
    (hn : fastRoundBound m d b ≤ n)
    (hM : ∀ w : List (Fin n), w.length ≤ b → B (lastProc p₀ w) = false → M w = σ w)
    (hb2m : b = 2 * m) (hmpos : 1 ≤ m) {w : List (Fin n)}
    (hnd : w.Nodup) (hp₀ : p₀ ∉ w) (hlen : w.length + (2 * m - 1) = b)
    (hxB : B (lastProc p₀ w) = false) (hxD : D (lastProc p₀ w) = false) :
    abstainResolve m d b p₀ M (2 * m - 1) w = some (σ w) := by
  have ⟨h2m2d, h3b1⟩ := fastRoundBound_le_iff.mp hn
  obtain ⟨r, hr⟩ : ∃ r, 2 * m - 1 = r + 1 := ⟨2 * m - 2, by omega⟩
  rw [hr]
  unfold abstainResolve
  dsimp only
  let S := FSet.sdiff FSet.univ (FSet.insert p₀ (FSet.ofList w))
  let g := fun l => abstainResolve m d b p₀ M r (w ++ [l])
  let Z := FSet.card (fun l => S l && (g l).isNone)
  change (if r + 1 ≤ Z then some (M w) else optVote S g (if r + 1 ≤ 2 * m - 1 then b + d + 1 else 0)) = some (σ w)
  split
  · exact congrArg some (hM w (by omega) hxB)
  · rename_i hZlt
    have hphase : r + 1 ≤ 2 * m - 1 := by omega
    simp only [hphase, ↓reduceIte]
    have hsafe : ∀ l, S l = true → B l = false → g l = some (σ w) ∨ g l = none :=
      fun l hSl hlB => by
        have ⟨hnd', hp₀'⟩ := append_nodup_of_mem_S hnd hp₀ hSl
        have hrec := abstainResolve_partB1 hσ hM r (by omega) (w ++ [l]) hnd' hp₀'
          (by simp; omega) (by simpa using hlB)
        have hrel := hσ.correct_honest w (by omega) hxB hxD l
        simpa [g, hrel] using hrec
    have hScard : FSet.card S + w.length + 1 = n := FSet.card_sdiff_insert_nodup p₀ w hnd hp₀
    have hpart := FSet.card_partition S B
    have hbad_le : FSet.card (FSet.inter S B) ≤ b :=
      Nat.le_trans (FSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2) hσ.card_B
    have hcnt : FSet.card (FSet.sdiff S B) ≤
        FSet.card (fun l => S l && decide (g l = some (σ w))) + Z := cnt_ge_sdiff_sub_Z hsafe
    have hwrong := wrong_le_inter_bad hsafe
    refine optVote_eq_some_of_good_gt_bad ?_ ?_ <;> omega

/-- **Part (C1) (`2 * m ≤ b`, Phase 2: `2 * m ≤ h ≤ b`, `x ∉ D`)**: Every correct node in Phase 2
outputs `some (σ w)`. -/
theorem abstainResolve_partC1
    (hσ : IsScenarioWith p₀ m d b (b + 2) B D σ)
    (hn : fastRoundBound m d b ≤ n)
    (hM : ∀ w : List (Fin n), w.length ≤ b → B (lastProc p₀ w) = false → M w = σ w)
    (_h2mb : 2 * m ≤ b) :
    ∀ (h : Nat), 2 * m ≤ h → ∀ (w : List (Fin n)),
      w.Nodup → p₀ ∉ w → w.length + h = b →
      B (lastProc p₀ w) = false → D (lastProc p₀ w) = false →
      abstainResolve m d b p₀ M h w = some (σ w) := by
  have ⟨h2m2d, h3b1⟩ := fastRoundBound_le_iff.mp hn
  intro h
  induction h with
  | zero =>
    intro _ w _ _ hlen hxB _
    simp [abstainResolve, hM w (by omega) hxB]
  | succ r ih =>
    intro hr w hnd hp₀ hlen hxB hxD
    unfold abstainResolve
    dsimp only
    let S := FSet.sdiff FSet.univ (FSet.insert p₀ (FSet.ofList w))
    let g := fun l => abstainResolve m d b p₀ M r (w ++ [l])
    let Z := FSet.card (fun l => S l && (g l).isNone)
    change (if r + 1 ≤ Z then some (M w) else optVote S g (if r + 1 ≤ 2 * m - 1 then b + d + 1 else 0)) = some (σ w)
    split
    · exact congrArg some (hM w (by omega) hxB)
    · rename_i hZlt
      have hphase : ¬ (r + 1 ≤ 2 * m - 1) := by omega
      simp only [hphase, ↓reduceIte]
      have hScard : FSet.card S + w.length + 1 = n := FSet.card_sdiff_insert_nodup p₀ w hnd hp₀
      by_cases hbase : r + 1 = 2 * m
      · -- Entry to Phase 2 (`h = 2m`): children at `r = 2m - 1` satisfy (B1) (no false `some`).
        have hsafe : ∀ l, S l = true → B l = false → g l = some (σ w) ∨ g l = none :=
          fun l hSl hlB => by
            have ⟨hnd', hp₀'⟩ := append_nodup_of_mem_S hnd hp₀ hSl
            have hrec := abstainResolve_partB1 hσ hM r (by omega) (w ++ [l]) hnd' hp₀'
              (by simp; omega) (by simpa using hlB)
            have hrel := hσ.correct_honest w (by omega) hxB hxD l
            simpa [g, hrel] using hrec
        have hpart := FSet.card_partition S B
        have hbad_le : FSet.card (FSet.inter S B) ≤ b :=
          Nat.le_trans (FSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2) hσ.card_B
        have hcnt : FSet.card (FSet.sdiff S B) ≤
            FSet.card (fun l => S l && decide (g l = some (σ w))) + Z := cnt_ge_sdiff_sub_Z hsafe
        have hwrong := wrong_le_inter_bad hsafe
        exact optVote_eq_some_of_good_gt_bad (by omega) (Nat.zero_le _)
      · -- Inductive step (`h ≥ 2m + 1`): every correct child in `S \ (B ∪ D)` outputs `some (σ w)`!
        let bad := FSet.union B D
        have hexact : ∀ l, S l = true → bad l = false → g l = some (σ w) := fun l hSl hbl => by
          have ⟨hnd', hp₀'⟩ := append_nodup_of_mem_S hnd hp₀ hSl
          have ⟨hlB, hlD⟩ := Bool.or_eq_false_iff.mp hbl
          have hrec := ih (by omega) (w ++ [l]) hnd' hp₀' (by simp; omega)
            (by simpa using hlB) (by simpa using hlD)
          change abstainResolve m d b p₀ M r (w ++ [l]) = some (σ w)
          rw [hrec, hσ.correct_honest w (by omega) hxB hxD l]
        have hpart := FSet.card_partition S bad
        have hbad_le : FSet.card (FSet.inter S bad) ≤ b + m := by
          have h1 : FSet.card (FSet.inter S bad) ≤ FSet.card (FSet.union B D) :=
            FSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
          have h2 := FSet.card_union_le B D
          have hB := hσ.card_B; have hD := hσ.card_D
          omega
        have hcnt := cnt_ge_sdiff_exact hexact
        have hwrong := wrong_le_inter_bad (fun l hSl hbl => Or.inl (hexact l hSl hbl))
        exact optVote_eq_some_of_good_gt_bad (by omega) (Nat.zero_le _)

/-- **Part (C2) (`2 * m ≤ b`, Phase 2: `2 * m ≤ h ≤ b`, `x ∈ D`, `b' ≤ h`)**: Every `d`-faulty
node in Phase 2 with `b' ≤ h` outputs `some (σ w)`. (Covers BOTH Agreement at `h < b` AND
root Validity at `h = b`!) -/
theorem abstainResolve_partC2
    (hσ : IsScenarioWith p₀ m d b (b + 2) B D σ)
    (hn : fastRoundBound m d b ≤ n)
    (hM : ∀ w : List (Fin n), w.length ≤ b → B (lastProc p₀ w) = false → M w = σ w)
    (h2mb : 2 * m ≤ b) {h : Nat} (hh : 2 * m ≤ h) {w : List (Fin n)}
    (hnd : w.Nodup) (hp₀ : p₀ ∉ w) (hlen : w.length + h = b)
    (hxB : B (lastProc p₀ w) = false) (hxD : D (lastProc p₀ w) = true)
    (hb' : FSet.card (FSet.sdiff B (FSet.insert p₀ (FSet.ofList w))) ≤ h) :
    abstainResolve m d b p₀ M h w = some (σ w) := by
  have ⟨h2m2d, h3b1⟩ := fastRoundBound_le_iff.mp hn
  have hmpos : 1 ≤ m := by
    have h1 : FSet.card (fun z => z == lastProc p₀ w) ≤ FSet.card D :=
      FSet.card_mono fun z hz => by
        have : z = lastProc p₀ w := beq_iff_eq.mp hz; subst this; exact hxD
    rw [FSet.card_singleton] at h1
    have hD := hσ.card_D
    omega
  cases h with
  | zero => omega
  | succ r =>
    unfold abstainResolve
    dsimp only
    let S := FSet.sdiff FSet.univ (FSet.insert p₀ (FSet.ofList w))
    let g := fun l => abstainResolve m d b p₀ M r (w ++ [l])
    let Z := FSet.card (fun l => S l && (g l).isNone)
    change (if r + 1 ≤ Z then some (M w) else optVote S g (if r + 1 ≤ 2 * m - 1 then b + d + 1 else 0)) = some (σ w)
    split
    · exact congrArg some (hM w (by omega) hxB)
    · rename_i hZlt
      have hphase : ¬ (r + 1 ≤ 2 * m - 1) := by omega
      simp only [hphase, ↓reduceIte]
      have hScard : FSet.card S + w.length + 1 = n := FSet.card_sdiff_insert_nodup p₀ w hnd hp₀
      obtain ⟨T, hT, hrel⟩ := hσ.partial_honest (lastProc p₀ w) hxD w.length (by omega)
      by_cases hbase : r + 1 = 2 * m
      · by_cases hltb : 2 * m < b
        · -- Subcase `h = 2m < b` (so `b ≥ 2m + 1`): children satisfy (B1).
          let bad := FSet.union B T
          have hsafe : ∀ l, S l = true → bad l = false → g l = some (σ w) ∨ g l = none :=
            fun l hSl hbl => by
              have ⟨hnd', hp₀'⟩ := append_nodup_of_mem_S hnd hp₀ hSl
              have ⟨hlB, hlT⟩ := Bool.or_eq_false_iff.mp hbl
              have hrec := abstainResolve_partB1 hσ hM r (by omega) (w ++ [l]) hnd' hp₀'
                (by simp; omega) (by simpa using hlB)
              simpa [g, hrel w rfl rfl l hlT] using hrec
          have hpart := FSet.card_partition S bad
          have hbad_le : FSet.card (FSet.inter S bad) ≤ 2 * m + d := by
            have h1 : FSet.card (FSet.inter S bad) ≤
                FSet.card (FSet.union (FSet.inter S B) (FSet.inter S T)) :=
              FSet.card_mono fun z hz => by
                dsimp only [FSet.inter, FSet.union, bad] at hz ⊢
                cases hSz : S z <;> cases hBz : B z <;> cases hTz : T z <;> simp_all
            have h2 := FSet.card_union_le (FSet.inter S B) (FSet.inter S T)
            have h3 : FSet.card (FSet.inter S B) =
                FSet.card (FSet.sdiff B (FSet.insert p₀ (FSet.ofList w))) := inter_S_B_eq_sdiff p₀ w
            have h4 : FSet.card (FSet.inter S T) ≤ FSet.card T :=
              FSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
            omega
          have hcnt : FSet.card (FSet.sdiff S bad) ≤
              FSet.card (fun l => S l && decide (g l = some (σ w))) + Z := cnt_ge_sdiff_sub_Z hsafe
          have hwrong := wrong_le_inter_bad hsafe
          exact optVote_eq_some_of_good_gt_bad (by omega) (Nat.zero_le _)
        · -- Subcase `h = 2m = b` (root boundary): correct children satisfy (B3), `D` children satisfy (B1)!
          have hb2m : b = 2 * m := by omega
          let x := lastProc p₀ w
          let badExact := FSet.union (FSet.union B (FSet.erase D x)) T
          let badWrong := FSet.union B T
          have hexact : ∀ l, S l = true → badExact l = false → g l = some (σ w) :=
            fun l hSl hbl => by
              have ⟨hnd', hp₀'⟩ := append_nodup_of_mem_S hnd hp₀ hSl
              have h1 := Bool.or_eq_false_iff.mp hbl
              have h2 := Bool.or_eq_false_iff.mp h1.1
              have hlB : B l = false := h2.1
              have hlT : T l = false := h1.2
              have hlne : l ≠ x := ne_lastProc_of_mem_S hSl
              have hlD : D l = false := by
                have hbne : (l != x) = true := bne_iff_ne.mpr hlne
                dsimp only [FSet.erase] at h2
                simpa [hbne] using h2.2
              have hr_eq : r = 2 * m - 1 := by omega
              have hrec := abstainResolve_partB3 hσ hn hM hb2m hmpos hnd' hp₀'
                (by simp; omega) (by simpa using hlB) (by simpa using hlD)
              change abstainResolve m d b p₀ M r (w ++ [l]) = some (σ w)
              rw [hr_eq, hrec, hrel w rfl rfl l hlT]
          have hsafe : ∀ l, S l = true → badWrong l = false → g l = some (σ w) ∨ g l = none :=
            fun l hSl hbl => by
              have ⟨hnd', hp₀'⟩ := append_nodup_of_mem_S hnd hp₀ hSl
              have ⟨hlB, hlT⟩ := Bool.or_eq_false_iff.mp hbl
              have hrec := abstainResolve_partB1 hσ hM r (by omega) (w ++ [l]) hnd' hp₀'
                (by simp; omega) (by simpa using hlB)
              simpa [g, hrel w rfl rfl l hlT] using hrec
          have hpart := FSet.card_partition S badExact
          have hbadE_le : FSet.card (FSet.inter S badExact) ≤ b + (m - 1) + d := by
            have h1 : FSet.card (FSet.inter S badExact) ≤
                FSet.card (FSet.union (FSet.union B (FSet.erase D x)) T) :=
              FSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
            have hu1 := FSet.card_union_le (FSet.union B (FSet.erase D x)) T
            have hu2 := FSet.card_union_le B (FSet.erase D x)
            have hDer := FSet.card_erase (A := D) (y := x) hxD
            have hB := hσ.card_B; have hD := hσ.card_D
            omega
          have hbadW_le : FSet.card (FSet.inter S badWrong) ≤ b + d := by
            have h1 : FSet.card (FSet.inter S badWrong) ≤ FSet.card (FSet.union B T) :=
              FSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
            have hu := FSet.card_union_le B T
            have hB := hσ.card_B
            omega
          have hcnt := cnt_ge_sdiff_exact hexact
          have hwrong := wrong_le_inter_bad hsafe
          exact optVote_eq_some_of_good_gt_bad (by omega) (Nat.zero_le _)
      · -- Subcase `2m + 1 ≤ h ≤ b`: every correct child outside `B ∪ (D \ {x}) ∪ T` satisfies (C1)!
        let x := lastProc p₀ w
        let bad := FSet.union (FSet.union B (FSet.erase D x)) T
        have hexact : ∀ l, S l = true → bad l = false → g l = some (σ w) := fun l hSl hbl => by
          have ⟨hnd', hp₀'⟩ := append_nodup_of_mem_S hnd hp₀ hSl
          have h1 := Bool.or_eq_false_iff.mp hbl
          have h2 := Bool.or_eq_false_iff.mp h1.1
          have hlB : B l = false := h2.1
          have hlT : T l = false := h1.2
          have hlne : l ≠ x := ne_lastProc_of_mem_S hSl
          have hlD : D l = false := by
            have hbne : (l != x) = true := bne_iff_ne.mpr hlne
            dsimp only [FSet.erase] at h2
            simpa [hbne] using h2.2
          have hrec := abstainResolve_partC1 hσ hn hM h2mb r (by omega) (w ++ [l]) hnd' hp₀'
            (by simp; omega) (by simpa using hlB) (by simpa using hlD)
          change abstainResolve m d b p₀ M r (w ++ [l]) = some (σ w)
          rw [hrec, hrel w rfl rfl l hlT]
        have hpart := FSet.card_partition S bad
        have hbad_le : FSet.card (FSet.inter S bad) ≤
            FSet.card (FSet.sdiff B (FSet.insert p₀ (FSet.ofList w))) + (m - 1) + d := by
          have h1 : FSet.card (FSet.inter S bad) ≤
              FSet.card (FSet.union (FSet.union (FSet.inter S B) (FSet.inter S (FSet.erase D x)))
                (FSet.inter S T)) :=
            FSet.card_mono fun z hz => by
              dsimp only [FSet.inter, FSet.union, bad] at hz ⊢
              cases hSz : S z <;> cases hBz : B z <;> cases hDz : FSet.erase D x z <;> cases hTz : T z <;> simp_all
          have hu1 := FSet.card_union_le
            (FSet.union (FSet.inter S B) (FSet.inter S (FSet.erase D x))) (FSet.inter S T)
          have hu2 := FSet.card_union_le (FSet.inter S B) (FSet.inter S (FSet.erase D x))
          have hSB : FSet.card (FSet.inter S B) =
              FSet.card (FSet.sdiff B (FSet.insert p₀ (FSet.ofList w))) := inter_S_B_eq_sdiff p₀ w
          have hSD : FSet.card (FSet.inter S (FSet.erase D x)) ≤ FSet.card (FSet.erase D x) :=
            FSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
          have hST : FSet.card (FSet.inter S T) ≤ FSet.card T :=
            FSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).2
          have hDer := FSet.card_erase (A := D) (y := x) hxD
          have hD := hσ.card_D
          omega
        have hB_le : FSet.card (FSet.sdiff B (FSet.insert p₀ (FSet.ofList w))) ≤ b :=
          Nat.le_trans (FSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).1) hσ.card_B
        have hcnt := cnt_ge_sdiff_exact hexact
        have hwrong := wrong_le_inter_bad (fun l hSl hbl => Or.inl (hexact l hSl hbl))
        exact optVote_eq_some_of_good_gt_bad (by omega) (Nat.zero_le _)

/-- Unified non-Byzantine cleanliness lemma: whenever `x ∉ B` and `b' ≤ h`, `abstainResolve`
outputs `some (σ w)`. -/
theorem abstainResolve_clean_of_le
    (hσ : IsScenarioWith p₀ m d b (b + 2) B D σ)
    (hn : fastRoundBound m d b ≤ n)
    (hM : ∀ w : List (Fin n), w.length ≤ b → B (lastProc p₀ w) = false → M w = σ w)
    {h : Nat} {w : List (Fin n)}
    (hnd : w.Nodup) (hp₀ : p₀ ∉ w) (hlen : w.length + h = b)
    (hxB : B (lastProc p₀ w) = false)
    (hb' : FSet.card (FSet.sdiff B (FSet.insert p₀ (FSet.ofList w))) ≤ h) :
    abstainResolve m d b p₀ M h w = some (σ w) := by
  by_cases hbm : b ≤ 2 * m - 1
  · exact abstainResolve_partA hσ hn hM hbm h w hnd hp₀ hlen hxB
  · have h2mb : 2 * m ≤ b := by omega
    by_cases hh : h ≤ 2 * m - 1
    · exact abstainResolve_partB2 hσ hn hM hh hnd hp₀ hlen hxB hb'
    · cases hxD : D (lastProc p₀ w)
      · exact abstainResolve_partC1 hσ hn hM h2mb h (by omega) w hnd hp₀ hlen hxB hxD
      · exact abstainResolve_partC2 hσ hn hM h2mb (by omega) hnd hp₀ hlen hxB hxD hb'

end NonByzantineInvariants

/-! ### Theorem 2: Agreement across ALL processes -/

theorem abstainResolve_agree {p₀ : Fin n} {m d b : Nat} {B D : FSet n} {σ : Scenario n V}
    (hσ : IsScenarioWith p₀ m d b (b + 2) B D σ)
    (hn : fastRoundBound m d b ≤ n)
    {Mp Mq : List (Fin n) → V}
    (hMp : ∀ w : List (Fin n), w.length ≤ b → B (lastProc p₀ w) = false → Mp w = σ w)
    (hMq : ∀ w : List (Fin n), w.length ≤ b → B (lastProc p₀ w) = false → Mq w = σ w) :
    ∀ (h : Nat) (w : List (Fin n)),
      w.Nodup → p₀ ∉ w → w.length + h = b →
      FSet.card (FSet.sdiff B (FSet.insert p₀ (FSet.ofList w))) ≤ h →
      (B (lastProc p₀ w) = true →
        FSet.card (FSet.sdiff B (FSet.insert p₀ (FSet.ofList w))) < h) →
      abstainResolve m d b p₀ Mp h w = abstainResolve m d b p₀ Mq h w := by
  intro h
  induction h with
  | zero =>
    intro w hnd hp₀ hlen hb' hbyz
    cases hxB : B (lastProc p₀ w)
    · simp [abstainResolve, hMp w (by omega) hxB, hMq w (by omega) hxB]
    · exact absurd (hbyz hxB) (Nat.not_lt_zero _)
  | succ r ih =>
    intro w hnd hp₀ hlen hb' hbyz
    cases hxB : B (lastProc p₀ w)
    · rw [abstainResolve_clean_of_le hσ hn hMp hnd hp₀ hlen hxB hb',
          abstainResolve_clean_of_le hσ hn hMq hnd hp₀ hlen hxB hb']
    · have hrem : FSet.card (FSet.sdiff B (FSet.insert p₀ (FSet.ofList w))) ≤ r := by
        have := hbyz hxB; omega
      unfold abstainResolve
      dsimp only
      let S := FSet.sdiff FSet.univ (FSet.insert p₀ (FSet.ofList w))
      let gp := fun l => abstainResolve m d b p₀ Mp r (w ++ [l])
      let gq := fun l => abstainResolve m d b p₀ Mq r (w ++ [l])
      change (if r + 1 ≤ FSet.card (fun l => S l && (gp l).isNone) then some (Mp w)
              else optVote S gp (if r + 1 ≤ 2 * m - 1 then b + d + 1 else 0)) =
             (if r + 1 ≤ FSet.card (fun l => S l && (gq l).isNone) then some (Mq w)
              else optVote S gq (if r + 1 ≤ 2 * m - 1 then b + d + 1 else 0))
      have hchildren : ∀ l, S l = true → gp l = gq l := fun l hSl => by
        have ⟨hnd', hp₀'⟩ := append_nodup_of_mem_S hnd hp₀ hSl
        cases hlB : B l
        · have hb'l : FSet.card (FSet.sdiff B (FSet.insert p₀ (FSet.ofList (w ++ [l])))) ≤ r := by
            rw [FSet.card_sdiff_insert_append_nonByz B p₀ l w hlB]; exact hrem
          change abstainResolve m d b p₀ Mp r (w ++ [l]) = abstainResolve m d b p₀ Mq r (w ++ [l])
          rw [abstainResolve_clean_of_le hσ hn hMp hnd' hp₀' (by simp; omega) (by simpa using hlB) hb'l,
              abstainResolve_clean_of_le hσ hn hMq hnd' hp₀' (by simp; omega) (by simpa using hlB) hb'l]
        · have hl_not : FSet.insert p₀ (FSet.ofList w) l = false := by
            dsimp only [S, FSet.sdiff, FSet.univ] at hSl
            simpa using hSl
          have hdrop := FSet.card_sdiff_insert_append_byz B p₀ l w hl_not hlB
          exact ih (w ++ [l]) hnd' hp₀' (by simp; omega) (by omega) (fun _ => by omega)
      have hnonByz_some : ∀ l, S l = true → B l = false → (gp l).isNone = false :=
        fun l hSl hlB => by
          have ⟨hnd', hp₀'⟩ := append_nodup_of_mem_S hnd hp₀ hSl
          have hb'l : FSet.card (FSet.sdiff B (FSet.insert p₀ (FSet.ofList (w ++ [l])))) ≤ r := by
            rw [FSet.card_sdiff_insert_append_nonByz B p₀ l w hlB]; exact hrem
          change (abstainResolve m d b p₀ Mp r (w ++ [l])).isNone = false
          rw [abstainResolve_clean_of_le hσ hn hMp hnd' hp₀' (by simp; omega) (by simpa using hlB) hb'l]
          rfl
      have hZp_le : FSet.card (fun l => S l && (gp l).isNone) ≤ r := by
        have hsub : FSet.card (fun l => S l && (gp l).isNone) ≤ FSet.card (FSet.inter S B) :=
          FSet.card_mono fun l hl => by
            have ⟨hSl, hnone⟩ := Bool.and_eq_true .. |>.mp hl
            unfold FSet.inter
            cases hlB : B l
            · rw [hnonByz_some l hSl hlB] at hnone; cases hnone
            · simp [hSl]
        have heqSB : FSet.card (FSet.inter S B) =
            FSet.card (FSet.sdiff B (FSet.insert p₀ (FSet.ofList w))) := inter_S_B_eq_sdiff p₀ w
        omega
      have hZeq : FSet.card (fun l => S l && (gp l).isNone) =
          FSet.card (fun l => S l && (gq l).isNone) :=
        FSet.card_congr fun l => by
          cases hSl : S l
          · simp
          · simp [hchildren l hSl]
      have hnotp : ¬ (r + 1 ≤ FSet.card (fun l => S l && (gp l).isNone)) := by omega
      have hnotq : ¬ (r + 1 ≤ FSet.card (fun l => S l && (gq l).isNone)) := by omega
      simp only [hnotp, hnotq, ↓reduceIte]
      exact optVote_congr hchildren

/-! ### Main Theorem: `fastBAAlg` solves `(n, m, d, b)`-BA in `b + 2` rounds! -/

/-- **Main Theorem (Constructive Proof of Wang et al. Section 5 Lemma 6 for ALL `b ≥ 0`)**:
Whenever `fastRoundBound m d b ≤ n` (i.e. `2m + 2d + 2b ≤ n` and `3b + 1 ≤ n`) and `2 ≤ n`,
`fastBAAlg` solves `(n, m, d, b)`-Byzantine agreement in `b + 2` rounds over ANY decidable
value domain `V`. -/
theorem solvesBA_fastBAAlg {bot : V} {p₀ : Fin n} {m d b : Nat}
    (hn : fastRoundBound m d b ≤ n) (hn2 : 2 ≤ n) :
    SolvesBA p₀ m d b (b + 2) (fastBAAlg bot m d b p₀) where
  validity σ B D hσ hp₀ p _ := by
    unfold fastBAAlg
    dsimp only
    have hM : ∀ w : List (Fin n), w.length ≤ b → B (lastProc p₀ w) = false →
        (if hw : w.length ≤ b then
          lm2Step bot (lastProc p₀ w) fun q => viewOf σ (b + 2) p (w ++ [q]) (by simp; omega)
        else bot) = σ w :=
      fun w hw hxB => lm2_of_viewOf (bot := bot) hσ hn hn2 p hw hxB
    have hb' : FSet.card (FSet.sdiff B (FSet.insert p₀ (FSet.ofList []))) ≤ b :=
      Nat.le_trans (FSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).1) hσ.card_B
    rw [abstainResolve_clean_of_le hσ hn hM List.nodup_nil (by simp) (by simp)
      (by simpa using hp₀) hb']
    rfl
  agreement σ B D hσ p _ q _ := by
    unfold fastBAAlg
    dsimp only
    have hMp : ∀ w : List (Fin n), w.length ≤ b → B (lastProc p₀ w) = false →
        (if hw : w.length ≤ b then
          lm2Step bot (lastProc p₀ w) fun q' => viewOf σ (b + 2) p (w ++ [q']) (by simp; omega)
        else bot) = σ w :=
      fun w hw hxB => lm2_of_viewOf (bot := bot) hσ hn hn2 p hw hxB
    have hMq : ∀ w : List (Fin n), w.length ≤ b → B (lastProc p₀ w) = false →
        (if hw : w.length ≤ b then
          lm2Step bot (lastProc p₀ w) fun q' => viewOf σ (b + 2) q (w ++ [q']) (by simp; omega)
        else bot) = σ w :=
      fun w hw hxB => lm2_of_viewOf (bot := bot) hσ hn hn2 q hw hxB
    have hb' : FSet.card (FSet.sdiff B (FSet.insert p₀ (FSet.ofList []))) ≤ b :=
      Nat.le_trans (FSet.card_mono fun z hz => (Bool.and_eq_true .. |>.mp hz).1) hσ.card_B
    have hbyz : B (lastProc p₀ []) = true →
        FSet.card (FSet.sdiff B (FSet.insert p₀ (FSet.ofList []))) < b := by
      intro hp₀B
      have heq : FSet.card (FSet.sdiff B (FSet.insert p₀ (FSet.ofList []))) =
          FSet.card (FSet.erase B p₀) :=
        FSet.card_congr fun z => by
          dsimp only [FSet.sdiff, FSet.erase, FSet.insert, FSet.ofList]
          by_cases hz : z = p₀
          · subst hz; simp
          · simp [beq_eq_false_iff_ne.mpr hz, bne_iff_ne.mpr hz]
      rw [heq]
      have her := FSet.card_erase (A := B) (y := p₀) (by simpa using hp₀B)
      have hB := hσ.card_B
      omega
    rw [abstainResolve_agree hσ hn hMp hMq b [] List.nodup_nil (by simp) (by simp) hb' hbyz]

/-- Handling the degenerate `n = 1` edge case (`m = d = b = 0`): a single wrapper algorithm works
for ALL `n ≥ 1` with `fastRoundBound m d b ≤ n`. -/
noncomputable def fastBAAlgAllN (bot : V) (m d b : Nat) (p₀ : Fin n) : Algorithm n V (b + 2) :=
  fun p v =>
    if n ≤ 1 then v [] (by simp)
    else fastBAAlg bot m d b p₀ p v

theorem solvesBA_fastBAAlgAllN {bot : V} {p₀ : Fin n} {m d b : Nat}
    (hn : fastRoundBound m d b ≤ n) :
    SolvesBA p₀ m d b (b + 2) (fastBAAlgAllN bot m d b p₀) := by
  by_cases hn1 : n ≤ 1
  · have ⟨h2m2d, h3b1⟩ := fastRoundBound_le_iff.mp hn
    have hb0 : b = 0 := by omega
    have hm0 : m = 0 := by omega
    refine ⟨?_, ?_⟩
    · intro σ B D hσ hp₀ p _
      unfold fastBAAlgAllN; simp only [hn1, ↓reduceIte, viewOf]
      have hDp₀ : D p₀ = false := by
        cases h : D p₀
        · rfl
        · exfalso
          have h1 : FSet.card (fun z => z == p₀) ≤ FSet.card D :=
            FSet.card_mono fun z hz => by have : z = p₀ := beq_iff_eq.mp hz; subst this; exact h
          rw [FSet.card_singleton] at h1; have hD := hσ.card_D; omega
      exact hσ.correct_honest [] (by simp) (by simpa using hp₀) (by simpa using hDp₀) p
    · intro σ B D _ p _ q _
      have hpq : p = q := Fin.ext (by omega)
      subst hpq; rfl
  · have hn2 : 2 ≤ n := by omega
    have hsol := solvesBA_fastBAAlg (bot := bot) (p₀ := p₀) hn hn2
    refine ⟨?_, ?_⟩
    · intro σ B D hσ hp₀ p hp
      unfold fastBAAlgAllN; simp only [hn1, ↓reduceIte]
      exact hsol.validity σ B D hσ hp₀ p hp
    · intro σ B D hσ p hp q hq
      unfold fastBAAlgAllN; simp only [hn1, ↓reduceIte]
      exact hsol.agreement σ B D hσ p hp q hq

end FastBA

end FastBAProof

#print axioms FastBAProof.solvesBA_fastBAAlg
#print axioms FastBAProof.solvesBA_fastBAAlgAllN
