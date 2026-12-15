import OCA.Forcing.RO

/-!
# Filters, Rasiowa–Sikorski, and the truth lemma for countable Boolean formulas

`BForm P` is the language of countable Boolean combinations of atoms "the generic filter meets
`A`" (`A : Set P` arbitrary).  Each formula has a Boolean value `BForm.val` in `RO P` and a
truth value `BForm.Holds G` at any filter `G`.  Each formula also comes with a countable family
of dense sets (`BForm.denseFamily`, one deciding dense set per subformula); for a filter meeting
all of them the truth lemma `BForm.truth` holds.  Combined with Rasiowa–Sikorski this transfers
implications proved for all such filters to inequalities of Boolean values
(`BForm.val_le_of_holds`).
-/

namespace OCA

universe u

section Filters

variable {P : Type u} [Preorder P]

/-- A filter of conditions: nonempty, upward closed, and any two members have a common
extension in it. -/
structure IsFilterP (G : Set P) : Prop where
  nonempty : G.Nonempty
  up : ∀ ⦃p q : P⦄, p ∈ G → p ≤ q → q ∈ G
  directed : ∀ ⦃p q : P⦄, p ∈ G → q ∈ G → ∃ r ∈ G, r ≤ p ∧ r ≤ q

/-- A dense set of conditions. -/
def DenseP (D : Set P) : Prop := ∀ p : P, ∃ q ≤ p, q ∈ D

/-- Two members of a filter cannot force complementary values. -/
theorem IsFilterP.not_forces_both {G : Set P} (hG : IsFilterP G) {p p' : P} (hp : p ∈ G)
    (hp' : p' ∈ G) {v : RO P} (h1 : p ⊩ v) (h2 : p' ⊩ vᶜ) : False := by
  obtain ⟨r, -, hr, hr'⟩ := hG.directed hp hp'
  exact forces_compl.1 (h2.mono hr') r le_rfl (h1.mono hr)

/-- Rasiowa–Sikorski: for countably many dense sets and any condition `p` there is a filter
containing `p` and meeting each of them. -/
theorem rasiowa_sikorski (𝒟 : ℕ → Set P) (h𝒟 : ∀ n, DenseP (𝒟 n)) (p : P) :
    ∃ G : Set P, IsFilterP G ∧ p ∈ G ∧ ∀ n, (G ∩ 𝒟 n).Nonempty := by
  have h' : ∀ (n : ℕ) (q : P), ∃ r, r ≤ q ∧ r ∈ 𝒟 n := fun n => h𝒟 n
  choose f hf1 hf2 using h'
  let s : ℕ → P := fun n => @Nat.rec (fun _ => P) p (fun k q => f k q) n
  have hs : ∀ n, s (n + 1) = f n (s n) := fun _ => rfl
  have hanti : Antitone s := antitone_nat_of_succ_le fun n => by
    rw [hs n]
    exact hf1 n (s n)
  refine ⟨{q | ∃ n, s n ≤ q}, ⟨⟨p, 0, le_rfl⟩, ?_, ?_⟩, ⟨0, le_rfl⟩, fun n => ?_⟩
  · rintro a b ⟨n, hn⟩ hab
    exact ⟨n, hn.trans hab⟩
  · rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨s (max n m), ⟨max n m, le_rfl⟩, (hanti (le_max_left n m)).trans hn,
      (hanti (le_max_right n m)).trans hm⟩
  · refine ⟨s (n + 1), ⟨n + 1, le_rfl⟩, ?_⟩
    rw [hs n]
    exact hf2 n (s n)

end Filters

/-! ## Countable Boolean formulas -/

/-- Countable Boolean combinations of atoms "the filter meets `A`". -/
inductive BForm (P : Type u) : Type u
  | meets (A : Set P) : BForm P
  | not (φ : BForm P) : BForm P
  | iInf (φ : ℕ → BForm P) : BForm P
  | iSup (φ : ℕ → BForm P) : BForm P

namespace BForm

variable {P : Type u}

/-- Truth value at a set of conditions (meant for filters). -/
def Holds (G : Set P) : BForm P → Prop
  | .meets A => (G ∩ A).Nonempty
  | .not φ => ¬ Holds G φ
  | .iInf φ => ∀ n, Holds G (φ n)
  | .iSup φ => ∃ n, Holds G (φ n)

@[simp] theorem holds_meets {G A : Set P} : (BForm.meets A).Holds G ↔ (G ∩ A).Nonempty :=
  Iff.rfl

@[simp] theorem holds_not {G : Set P} {φ : BForm P} : (BForm.not φ).Holds G ↔ ¬ φ.Holds G :=
  Iff.rfl

@[simp] theorem holds_iInf {G : Set P} {φ : ℕ → BForm P} :
    (BForm.iInf φ).Holds G ↔ ∀ n, (φ n).Holds G := Iff.rfl

@[simp] theorem holds_iSup {G : Set P} {φ : ℕ → BForm P} :
    (BForm.iSup φ).Holds G ↔ ∃ n, (φ n).Holds G := Iff.rfl

/-! ### Derived connectives -/

/-- The false formula. -/
def bot : BForm P := .meets ∅

/-- The true formula. -/
def top : BForm P := .not bot

/-- Conjunction. -/
def and (φ ψ : BForm P) : BForm P := .iInf fun n => if n = 0 then φ else ψ

/-- Disjunction. -/
def or (φ ψ : BForm P) : BForm P := .iSup fun n => if n = 0 then φ else ψ

/-- Implication. -/
def imp (φ ψ : BForm P) : BForm P := (BForm.not φ).or ψ

@[simp] theorem holds_bot {G : Set P} : (bot : BForm P).Holds G ↔ False :=
  ⟨fun ⟨_, _, hx⟩ => hx, False.elim⟩

@[simp] theorem holds_top {G : Set P} : (top : BForm P).Holds G ↔ True :=
  ⟨fun _ => trivial, fun _ h => holds_bot.1 h⟩

@[simp] theorem holds_and {G : Set P} (φ ψ : BForm P) :
    (φ.and ψ).Holds G ↔ φ.Holds G ∧ ψ.Holds G := by
  show (∀ n, (if n = 0 then φ else ψ).Holds G) ↔ _
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1⟩
  · rintro ⟨h1, h2⟩ n
    by_cases hn : n = 0 <;> simp [hn, h1, h2]

@[simp] theorem holds_or {G : Set P} (φ ψ : BForm P) :
    (φ.or ψ).Holds G ↔ φ.Holds G ∨ ψ.Holds G := by
  show (∃ n, (if n = 0 then φ else ψ).Holds G) ↔ _
  constructor
  · rintro ⟨n, hn⟩
    by_cases h0 : n = 0
    · exact Or.inl (by simpa [h0] using hn)
    · exact Or.inr (by simpa [h0] using hn)
  · rintro (h | h)
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩

@[simp] theorem holds_imp {G : Set P} (φ ψ : BForm P) :
    (φ.imp ψ).Holds G ↔ (φ.Holds G → ψ.Holds G) := by
  rw [BForm.imp, holds_or, holds_not, imp_iff_not_or]

variable [Preorder P]

/-- Boolean value in `RO P`. -/
def val : BForm P → RO P
  | .meets A => ⨆ a ∈ A, ι a
  | .not φ => (val φ)ᶜ
  | .iInf φ => ⨅ n, val (φ n)
  | .iSup φ => ⨆ n, val (φ n)

@[simp] theorem val_meets (A : Set P) : (BForm.meets A).val = ⨆ a ∈ A, ι a := rfl

@[simp] theorem val_not (φ : BForm P) : (BForm.not φ).val = φ.valᶜ := rfl

@[simp] theorem val_iInf (φ : ℕ → BForm P) : (BForm.iInf φ).val = ⨅ n, (φ n).val := rfl

@[simp] theorem val_iSup (φ : ℕ → BForm P) : (BForm.iSup φ).val = ⨆ n, (φ n).val := rfl

/-- The deciding dense set of an atom. -/
def meetsDecider (A : Set P) : Set P := {q | (∃ a ∈ A, q ≤ a) ∨ ∀ a ∈ A, ¬ Compat q a}

/-- A countable family of dense sets: index `0` is a dense set deciding the formula itself, the
other indices enumerate the families of the immediate subformulas. -/
def denseFamily : BForm P → ℕ → Set P
  | .meets A => fun _ => meetsDecider A
  | .not φ => denseFamily φ
  | .iInf φ => fun k => match k with
    | 0 => {q | q ⊩ ⨅ n, (φ n).val ∨ ∃ n, q ⊩ (φ n).valᶜ}
    | k + 1 => denseFamily (φ k.unpair.1) k.unpair.2
  | .iSup φ => fun k => match k with
    | 0 => {q | (∃ n, q ⊩ (φ n).val) ∨ q ⊩ (⨆ n, (φ n).val)ᶜ}
    | k + 1 => denseFamily (φ k.unpair.1) k.unpair.2

theorem denseFamily_meets (A : Set P) (k : ℕ) :
    (BForm.meets A).denseFamily k = meetsDecider A := rfl

theorem denseFamily_not (φ : BForm P) : (BForm.not φ).denseFamily = φ.denseFamily := rfl

theorem denseFamily_iInf_zero (φ : ℕ → BForm P) :
    (BForm.iInf φ).denseFamily 0 = {q | q ⊩ ⨅ n, (φ n).val ∨ ∃ n, q ⊩ (φ n).valᶜ} := by
  simp only [denseFamily]

theorem denseFamily_iSup_zero (φ : ℕ → BForm P) :
    (BForm.iSup φ).denseFamily 0 = {q | (∃ n, q ⊩ (φ n).val) ∨ q ⊩ (⨆ n, (φ n).val)ᶜ} := by
  simp only [denseFamily]

theorem denseFamily_iInf_succ (φ : ℕ → BForm P) (k : ℕ) :
    (BForm.iInf φ).denseFamily (k + 1) = (φ k.unpair.1).denseFamily k.unpair.2 := by
  simp only [denseFamily]

theorem denseFamily_iSup_succ (φ : ℕ → BForm P) (k : ℕ) :
    (BForm.iSup φ).denseFamily (k + 1) = (φ k.unpair.1).denseFamily k.unpair.2 := by
  simp only [denseFamily]

theorem denseFamily_iInf_pair (φ : ℕ → BForm P) (n m : ℕ) :
    (BForm.iInf φ).denseFamily (Nat.pair n m + 1) = (φ n).denseFamily m := by
  rw [denseFamily_iInf_succ, Nat.unpair_pair]

theorem denseFamily_iSup_pair (φ : ℕ → BForm P) (n m : ℕ) :
    (BForm.iSup φ).denseFamily (Nat.pair n m + 1) = (φ n).denseFamily m := by
  rw [denseFamily_iSup_succ, Nat.unpair_pair]

theorem meets_iInf {G : Set P} {φ : ℕ → BForm P}
    (h : ∀ k, (G ∩ (BForm.iInf φ).denseFamily k).Nonempty) (n : ℕ) :
    ∀ k, (G ∩ (φ n).denseFamily k).Nonempty := fun k => by
  rw [← denseFamily_iInf_pair φ n k]
  exact h _

theorem meets_iSup {G : Set P} {φ : ℕ → BForm P}
    (h : ∀ k, (G ∩ (BForm.iSup φ).denseFamily k).Nonempty) (n : ℕ) :
    ∀ k, (G ∩ (φ n).denseFamily k).Nonempty := fun k => by
  rw [← denseFamily_iSup_pair φ n k]
  exact h _

/-- Every set of the family is dense. -/
theorem denseFamily_dense (φ : BForm P) (k : ℕ) : DenseP (φ.denseFamily k) := by
  induction φ generalizing k with
  | meets A =>
    intro p
    by_cases hex : ∃ q ≤ p, ∃ a ∈ A, q ≤ a
    · obtain ⟨q, hq, a, ha, hqa⟩ := hex
      exact ⟨q, hq, Or.inl ⟨a, ha, hqa⟩⟩
    · exact ⟨p, le_rfl, Or.inr fun a ha ⟨r, hr1, hr2⟩ => hex ⟨r, hr1, a, ha, hr2⟩⟩
  | not φ ih => exact ih k
  | iInf φ ih =>
    cases k with
    | zero =>
      rw [denseFamily_iInf_zero]
      intro p
      by_cases hp : p ⊩ ⨅ n, (φ n).val
      · exact ⟨p, le_rfl, Or.inl hp⟩
      · obtain ⟨q, hq, hqc⟩ := exists_forces_compl_of_not_forces hp
        rw [compl_iInf] at hqc
        obtain ⟨r, hr, n, hrn⟩ := forces_iSup.1 hqc q le_rfl
        exact ⟨r, hr.trans hq, Or.inr ⟨n, hrn⟩⟩
    | succ k =>
      rw [denseFamily_iInf_succ]
      exact ih k.unpair.1 k.unpair.2
  | iSup φ ih =>
    cases k with
    | zero =>
      rw [denseFamily_iSup_zero]
      intro p
      by_cases hex : ∃ q ≤ p, ∃ n, q ⊩ (φ n).val
      · obtain ⟨q, hq, n, hqn⟩ := hex
        exact ⟨q, hq, Or.inl ⟨n, hqn⟩⟩
      · refine ⟨p, le_rfl, Or.inr (forces_compl.2 fun r hr hrv => ?_)⟩
        obtain ⟨r', hr', n, hr'n⟩ := forces_iSup.1 hrv r le_rfl
        exact hex ⟨r', hr'.trans hr, n, hr'n⟩
    | succ k =>
      rw [denseFamily_iSup_succ]
      exact ih k.unpair.1 k.unpair.2

/-- The set of index `0` decides the formula. -/
theorem denseFamily_zero_decides (φ : BForm P) :
    ∀ q ∈ φ.denseFamily 0, q ⊩ φ.val ∨ q ⊩ φ.valᶜ := by
  induction φ with
  | meets A =>
    rintro q (⟨a, ha, hqa⟩ | hinc)
    · exact Or.inl (forces_iSup_ι.2 fun r hr => ⟨r, le_rfl, a, ha, hr.trans hqa⟩)
    · refine Or.inr (forces_compl.2 fun r hr hrv => ?_)
      obtain ⟨r', hr', a, ha, hr'a⟩ := forces_iSup_ι.1 hrv r le_rfl
      exact hinc a ha ⟨r', hr'.trans hr, hr'a⟩
  | not φ ih =>
    intro q hq
    rw [val_not, compl_compl]
    exact (ih q hq).symm
  | iInf φ _ =>
    rw [denseFamily_iInf_zero]
    rintro q (hq | ⟨n, hqn⟩)
    · exact Or.inl hq
    · exact Or.inr (hqn.of_le (compl_le_compl (iInf_le (fun n => (φ n).val) n)))
  | iSup φ _ =>
    rw [denseFamily_iSup_zero]
    rintro q (⟨n, hqn⟩ | hq)
    · exact Or.inl (hqn.of_le (le_iSup (fun n => (φ n).val) n))
    · exact Or.inr hq

/-- A filter meeting the family contains a condition deciding the formula. -/
theorem exists_mem_forces_or {G : Set P} (φ : BForm P)
    (hφ : ∀ k, (G ∩ φ.denseFamily k).Nonempty) :
    (∃ p ∈ G, p ⊩ φ.val) ∨ ∃ p ∈ G, p ⊩ φ.valᶜ := by
  obtain ⟨q, hqG, hqD⟩ := hφ 0
  rcases denseFamily_zero_decides φ q hqD with h | h
  · exact Or.inl ⟨q, hqG, h⟩
  · exact Or.inr ⟨q, hqG, h⟩

/-- Truth lemma. -/
theorem truth {G : Set P} (hG : IsFilterP G) (φ : BForm P)
    (hφ : ∀ k, (G ∩ φ.denseFamily k).Nonempty) : φ.Holds G ↔ ∃ p ∈ G, p ⊩ φ.val := by
  induction φ with
  | meets A =>
    rw [holds_meets, val_meets]
    constructor
    · rintro ⟨a, haG, haA⟩
      exact ⟨a, haG, forces_iSup_ι.2 fun q hq => ⟨q, le_rfl, a, haA, hq⟩⟩
    · rintro ⟨p, hpG, hp⟩
      obtain ⟨q, hqG, hqD⟩ := hφ 0
      obtain ⟨r, -, hrp, hrq⟩ := hG.directed hpG hqG
      rcases hqD with ⟨a, ha, hqa⟩ | hinc
      · exact ⟨a, hG.up hqG hqa, ha⟩
      · obtain ⟨r', hr', a, ha, hr'a⟩ := forces_iSup_ι.1 (hp.mono hrp) r le_rfl
        exact (hinc a ha ⟨r', hr'.trans hrq, hr'a⟩).elim
  | not φ ih =>
    have hφ' : ∀ k, (G ∩ φ.denseFamily k).Nonempty := hφ
    rw [holds_not, val_not, ih hφ']
    constructor
    · intro hn
      rcases exists_mem_forces_or φ hφ' with h | h
      · exact (hn h).elim
      · exact h
    · rintro ⟨p, hpG, hp⟩ ⟨p', hp'G, hp'⟩
      exact hG.not_forces_both hp'G hpG hp' hp
  | iInf φ ih =>
    have hsub := meets_iInf hφ
    rw [holds_iInf, val_iInf]
    constructor
    · intro hall
      obtain ⟨q, hqG, hqD⟩ := hφ 0
      rw [denseFamily_iInf_zero] at hqD
      rcases hqD with hq | ⟨n, hqn⟩
      · exact ⟨q, hqG, hq⟩
      · obtain ⟨p, hpG, hp⟩ := (ih n (hsub n)).1 (hall n)
        exact (hG.not_forces_both hpG hqG hp hqn).elim
    · rintro ⟨p, hpG, hp⟩ n
      exact (ih n (hsub n)).2 ⟨p, hpG, forces_iInf.1 hp n⟩
  | iSup φ ih =>
    have hsub := meets_iSup hφ
    rw [holds_iSup, val_iSup]
    constructor
    · rintro ⟨n, hn⟩
      obtain ⟨p, hpG, hp⟩ := (ih n (hsub n)).1 hn
      exact ⟨p, hpG, hp.of_le (le_iSup (fun n => (φ n).val) n)⟩
    · rintro ⟨p, hpG, hp⟩
      obtain ⟨q, hqG, hqD⟩ := hφ 0
      rw [denseFamily_iSup_zero] at hqD
      rcases hqD with ⟨n, hqn⟩ | hq
      · exact ⟨n, (ih n (hsub n)).2 ⟨q, hqG, hqn⟩⟩
      · exact (hG.not_forces_both hpG hqG hp hq).elim

/-- Every condition lies in a filter meeting the family of a formula. -/
theorem exists_filter (φ : BForm P) (p : P) :
    ∃ G : Set P, IsFilterP G ∧ p ∈ G ∧ ∀ k, (G ∩ φ.denseFamily k).Nonempty :=
  rasiowa_sikorski _ (denseFamily_dense φ) p

/-- Forcing a Boolean value is holding at every filter through the condition that meets the
family. -/
theorem forces_val_iff {φ : BForm P} {p : P} :
    p ⊩ φ.val ↔ ∀ G : Set P, IsFilterP G → p ∈ G →
      (∀ k, (G ∩ φ.denseFamily k).Nonempty) → φ.Holds G := by
  constructor
  · intro hp G hG hpG hφ
    exact (truth hG φ hφ).2 ⟨p, hpG, hp⟩
  · intro h
    refine forces_of_dense fun q hq => ?_
    obtain ⟨G, hG, hqG, hφ⟩ := exists_filter φ q
    obtain ⟨r, hrG, hr⟩ := (truth hG φ hφ).1 (h G hG (hG.up hqG hq) hφ)
    obtain ⟨s, -, hsq, hsr⟩ := hG.directed hqG hrG
    exact ⟨s, hsq, hr.mono hsr⟩

@[simp] theorem val_bot : (bot : BForm P).val = ⊥ :=
  eq_bot_iff_forall_not_forces.2 fun p hp => by
    obtain ⟨_, -, a, ha, -⟩ := forces_iSup_ι.1 hp p le_rfl
    exact ha

@[simp] theorem val_top : (top : BForm P).val = ⊤ := by
  show (bot : BForm P).valᶜ = ⊤
  rw [val_bot, compl_bot]

@[simp] theorem val_and (φ ψ : BForm P) : (φ.and ψ).val = φ.val ⊓ ψ.val := by
  show ⨅ n, (if n = 0 then φ else ψ).val = φ.val ⊓ ψ.val
  apply le_antisymm
  · exact le_inf (iInf_le_of_le 0 (by simp)) (iInf_le_of_le 1 (by simp))
  · exact le_iInf fun n => by by_cases hn : n = 0 <;> simp [hn]

@[simp] theorem val_or (φ ψ : BForm P) : (φ.or ψ).val = φ.val ⊔ ψ.val := by
  show ⨆ n, (if n = 0 then φ else ψ).val = φ.val ⊔ ψ.val
  apply le_antisymm
  · exact iSup_le fun n => by by_cases hn : n = 0 <;> simp [hn]
  · exact sup_le (le_iSup_of_le 0 (by simp)) (le_iSup_of_le 1 (by simp))

@[simp] theorem val_imp (φ ψ : BForm P) : (φ.imp ψ).val = (φ.val ⇨ ψ.val) := by
  rw [BForm.imp, val_or, val_not, himp_eq, sup_comm]

theorem meets_and {G : Set P} {φ ψ : BForm P}
    (h : ∀ k, (G ∩ (φ.and ψ).denseFamily k).Nonempty) :
    (∀ k, (G ∩ φ.denseFamily k).Nonempty) ∧ ∀ k, (G ∩ ψ.denseFamily k).Nonempty := by
  have h' := meets_iInf (φ := fun n => if n = 0 then φ else ψ) h
  exact ⟨fun k => by simpa using h' 0 k, fun k => by simpa using h' 1 k⟩

/-! ### Transfer from filters to Boolean values -/

/-- If every filter meeting the families of `φ` and `ψ` that satisfies `φ` satisfies `ψ`, then
`φ.val ≤ ψ.val`. -/
theorem val_le_of_holds {φ ψ : BForm P}
    (h : ∀ G : Set P, IsFilterP G → (∀ k, (G ∩ φ.denseFamily k).Nonempty) →
      (∀ k, (G ∩ ψ.denseFamily k).Nonempty) → φ.Holds G → ψ.Holds G) :
    φ.val ≤ ψ.val := by
  rw [le_iff_forall_forces]
  intro p hp
  refine forces_of_dense fun q hq => ?_
  obtain ⟨G, hG, hqG, hmeet⟩ := exists_filter (φ.and ψ) q
  obtain ⟨h1, h2⟩ := meets_and hmeet
  have hφG : φ.Holds G := (truth hG φ h1).2 ⟨q, hqG, hp.mono hq⟩
  obtain ⟨r, hrG, hr⟩ := (truth hG ψ h2).1 (h G hG h1 h2 hφG)
  obtain ⟨s, -, hsq, hsr⟩ := hG.directed hqG hrG
  exact ⟨s, hsq, hr.mono hsr⟩

/-- Countable conjunction version of `val_le_of_holds`. -/
theorem iInf_val_le_of_holds {φ : ℕ → BForm P} {ψ : BForm P}
    (h : ∀ G : Set P, IsFilterP G → (∀ i k, (G ∩ (φ i).denseFamily k).Nonempty) →
      (∀ k, (G ∩ ψ.denseFamily k).Nonempty) → (∀ i, (φ i).Holds G) → ψ.Holds G) :
    ⨅ i, (φ i).val ≤ ψ.val := by
  rw [← val_iInf]
  exact val_le_of_holds fun G hG h1 h2 hφ => h G hG (meets_iInf h1) h2 (holds_iInf.1 hφ)

/-- Equality version of `val_le_of_holds`. -/
theorem val_eq_of_holds {φ ψ : BForm P}
    (h : ∀ G : Set P, IsFilterP G → (∀ k, (G ∩ φ.denseFamily k).Nonempty) →
      (∀ k, (G ∩ ψ.denseFamily k).Nonempty) → (φ.Holds G ↔ ψ.Holds G)) :
    φ.val = ψ.val :=
  le_antisymm (val_le_of_holds fun G hG h1 h2 => (h G hG h1 h2).1)
    (val_le_of_holds fun G hG h1 h2 => (h G hG h2 h1).2)

/-- If `φ` holds at every filter meeting its family, its value is `⊤`. -/
theorem val_eq_top_of_holds {φ : BForm P}
    (h : ∀ G : Set P, IsFilterP G → (∀ k, (G ∩ φ.denseFamily k).Nonempty) → φ.Holds G) :
    φ.val = ⊤ := by
  rw [← val_top]
  exact val_eq_of_holds fun G hG h1 _ => ⟨fun _ => holds_top.2 trivial, fun _ => h G hG h1⟩

end BForm

end OCA
