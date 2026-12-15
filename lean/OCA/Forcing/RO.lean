module

public import Mathlib

@[expose] public section

/-!
# Forcing over a preorder: the regular open algebra and the forcing relation

Convention: `q ≤ p` means `q` is the stronger condition.

`RO P` is the complete Boolean algebra of regular open subsets of `P` for the topology whose
open sets are the downward closed sets.  A regular open set is the same as a set `s` that is
downward closed and contains every `p` below which `s` is dense.  The forcing relation is
membership: `p ⊩ φ ↔ p ∈ φ`.  Every intermediate "`V[H] ⊨ …`" statement is written
as an element of such an algebra over a ground preorder.
-/

namespace OCA

universe u v w

section Basic

variable {P : Type u} [Preorder P]

/-- Two conditions are compatible if they have a common extension. -/
def Compat (p q : P) : Prop := ∃ r, r ≤ p ∧ r ≤ q

theorem Compat.symm {p q : P} (h : Compat p q) : Compat q p :=
  let ⟨r, h1, h2⟩ := h
  ⟨r, h2, h1⟩

theorem Compat.mono {p q p' q' : P} (h : Compat p q) (hp : p ≤ p') (hq : q ≤ q') :
    Compat p' q' :=
  let ⟨r, h1, h2⟩ := h
  ⟨r, h1.trans hp, h2.trans hq⟩

theorem Compat.refl (p : P) : Compat p p := ⟨p, le_rfl, le_rfl⟩

/-- A set of conditions is regular (open). -/
structure IsRegular (s : Set P) : Prop where
  down : ∀ ⦃p q : P⦄, p ∈ s → q ≤ p → q ∈ s
  dense : ∀ p : P, (∀ q ≤ p, ∃ r ≤ q, r ∈ s) → p ∈ s

/-- The regular open algebra of `P`. -/
@[ext]
structure RO (P : Type u) [Preorder P] where
  carrier : Set P
  isRegular : IsRegular carrier

/-- The regularization of an arbitrary set: the conditions below which `s` is dense
(after closing `s` downward). -/
def RO.reg (s : Set P) : RO P where
  carrier := {p | ∀ q ≤ p, ∃ r ≤ q, ∃ t ∈ s, r ≤ t}
  isRegular :=
    { down := fun _ _ hp hqp r hrq => hp r (hrq.trans hqp)
      dense := fun _ hp q hqp => by
        obtain ⟨r, hrq, hr⟩ := hp q hqp
        obtain ⟨r', hr'r, t, ht, hr't⟩ := hr r le_rfl
        exact ⟨r', hr'r.trans hrq, t, ht, hr't⟩ }

theorem RO.mem_reg {s : Set P} {p : P} :
    p ∈ (RO.reg s).carrier ↔ ∀ q ≤ p, ∃ r ≤ q, ∃ t ∈ s, r ≤ t := Iff.rfl

theorem RO.subset_reg {s : Set P} {p : P} (hp : p ∈ s) : p ∈ (RO.reg s).carrier :=
  fun q hq => ⟨q, le_rfl, p, hp, hq⟩

theorem RO.reg_subset {s : Set P} {φ : RO P} (h : s ⊆ φ.carrier) :
    (RO.reg s).carrier ⊆ φ.carrier := fun p hp =>
  φ.isRegular.dense p fun q hq => by
    obtain ⟨r, hr, t, ht, hrt⟩ := hp q hq
    exact ⟨r, hr, φ.isRegular.down (h ht) hrt⟩

/-- For a downward closed set, membership in the regularization is density. -/
theorem RO.mem_reg_of_down {s : Set P} (hs : ∀ ⦃p q : P⦄, p ∈ s → q ≤ p → q ∈ s) {p : P} :
    p ∈ (RO.reg s).carrier ↔ ∀ q ≤ p, ∃ r ≤ q, r ∈ s := by
  constructor
  · intro hp q hq
    obtain ⟨r, hr, t, ht, hrt⟩ := hp q hq
    exact ⟨r, hr, hs ht hrt⟩
  · intro hp q hq
    obtain ⟨r, hr, hrs⟩ := hp q hq
    exact ⟨r, hr, r, hrs, le_rfl⟩

/-- Intersection of two regular sets. -/
def RO.inf' (φ ψ : RO P) : RO P where
  carrier := φ.carrier ∩ ψ.carrier
  isRegular :=
    { down := fun _ _ hp hqp => ⟨φ.isRegular.down hp.1 hqp, ψ.isRegular.down hp.2 hqp⟩
      dense := fun p hp =>
        ⟨φ.isRegular.dense p fun q hq => by
            obtain ⟨r, hr, hrs⟩ := hp q hq
            exact ⟨r, hr, hrs.1⟩,
          ψ.isRegular.dense p fun q hq => by
            obtain ⟨r, hr, hrs⟩ := hp q hq
            exact ⟨r, hr, hrs.2⟩⟩ }

/-- Intersection of a family of regular sets. -/
def RO.sInf' (S : Set (RO P)) : RO P where
  carrier := {p | ∀ φ ∈ S, p ∈ φ.carrier}
  isRegular :=
    { down := fun _ _ hp hqp φ hφ => φ.isRegular.down (hp φ hφ) hqp
      dense := fun p hp φ hφ =>
        φ.isRegular.dense p fun q hq => by
          obtain ⟨r, hr, hrs⟩ := hp q hq
          exact ⟨r, hr, hrs φ hφ⟩ }

/-- Pseudo-complement of a regular set. -/
def RO.compl' (φ : RO P) : RO P where
  carrier := {p | ∀ q ≤ p, q ∉ φ.carrier}
  isRegular :=
    { down := fun _ _ hp hqp r hrq => hp r (hrq.trans hqp)
      dense := fun p hp q hqp hq => by
        obtain ⟨r, hrq, hr⟩ := hp q hqp
        exact hr r le_rfl (φ.isRegular.down hq hrq) }

/-- The whole preorder. -/
def RO.top' : RO P where
  carrier := Set.univ
  isRegular := { down := fun _ _ _ _ => trivial, dense := fun _ _ => trivial }

/-- The empty set. -/
def RO.bot' : RO P where
  carrier := ∅
  isRegular :=
    { down := fun _ _ hp _ => hp
      dense := fun p hp => by
        obtain ⟨_, _, hr⟩ := hp p le_rfl
        exact hr }

instance RO.instPartialOrder : PartialOrder (RO P) :=
  PartialOrder.lift RO.carrier fun _ _ h => RO.ext h

theorem RO.le_iff {φ ψ : RO P} : φ ≤ ψ ↔ φ.carrier ⊆ ψ.carrier := Iff.rfl

instance : CompleteBooleanAlgebra (RO P) where
  __ := RO.instPartialOrder
  sup φ ψ := RO.reg (φ.carrier ∪ ψ.carrier)
  le_sup_left _ _ := fun _ hp => RO.subset_reg (Or.inl hp)
  le_sup_right _ _ := fun _ hp => RO.subset_reg (Or.inr hp)
  sup_le _ _ _ h1 h2 := RO.reg_subset (Set.union_subset h1 h2)
  inf := RO.inf'
  inf_le_left _ _ := fun _ hp => hp.1
  inf_le_right _ _ := fun _ hp => hp.2
  le_inf _ _ _ h1 h2 := fun _ hp => ⟨h1 hp, h2 hp⟩
  sSup S := RO.reg {p | ∃ φ ∈ S, p ∈ φ.carrier}
  isLUB_sSup S :=
    ⟨fun φ hφ _ hp => RO.subset_reg ⟨φ, hφ, hp⟩,
      fun _ hψ => RO.reg_subset fun _ ⟨_, hφ, hp⟩ => hψ hφ hp⟩
  sInf := RO.sInf'
  isGLB_sInf S := ⟨fun φ hφ _ hp => hp φ hφ, fun _ hψ _ hp φ hφ => hψ hφ hp⟩
  top := RO.top'
  bot := RO.bot'
  le_top _ := fun _ _ => trivial
  bot_le _ := fun _ hp => False.elim hp
  le_sup_inf x y z := by
    intro p hp q hqp
    obtain ⟨r, hrq, t, ht, hrt⟩ := hp.1 q hqp
    rcases ht with ht | ht
    · exact ⟨r, hrq, t, Or.inl ht, hrt⟩
    · obtain ⟨r', hr'r, t', ht', hr't'⟩ := hp.2 r (hrq.trans hqp)
      rcases ht' with ht' | ht'
      · exact ⟨r', hr'r.trans hrq, t', Or.inl ht', hr't'⟩
      · exact ⟨r', hr'r.trans hrq, r',
          Or.inr ⟨y.isRegular.down ht (hr'r.trans hrt), z.isRegular.down ht' hr't'⟩, le_rfl⟩
  compl := RO.compl'
  inf_compl_le_bot _ := fun p hp => hp.2 p le_rfl hp.1
  top_le_sup_compl x := by
    intro p _ q _
    by_cases h : ∃ r ≤ q, r ∈ x.carrier
    · obtain ⟨r, hrq, hr⟩ := h
      exact ⟨r, hrq, r, Or.inl hr, le_rfl⟩
    · exact ⟨q, le_rfl, q, Or.inr fun r hr hrx => h ⟨r, hr, hrx⟩, le_rfl⟩
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl

instance [Nonempty P] : Nontrivial (RO P) :=
  ⟨⟨⊥, ⊤, fun h => by
    obtain ⟨p⟩ := ‹Nonempty P›
    have hp : p ∈ (⊤ : RO P).carrier := trivial
    rw [← h] at hp
    exact hp⟩⟩

/-- The forcing relation. -/
def Forces (p : P) (φ : RO P) : Prop := p ∈ φ.carrier

@[inherit_doc] scoped infix:50 " ⊩ " => Forces

/-- The Boolean value of a condition. -/
def ι (p : P) : RO P := RO.reg {q | q ≤ p}

theorem forces_reg {s : Set P} {p : P} :
    p ⊩ RO.reg s ↔ ∀ q ≤ p, ∃ r ≤ q, ∃ t ∈ s, r ≤ t := Iff.rfl

theorem forces_ι (p : P) : p ⊩ ι p := RO.subset_reg (le_refl p)

theorem forces_iff_ι_le {p : P} {φ : RO P} : p ⊩ φ ↔ ι p ≤ φ := by
  constructor
  · intro h
    refine RO.reg_subset ?_
    intro q hq
    exact φ.isRegular.down h hq
  · intro h
    exact h (forces_ι p)

theorem forces_ι_iff {p q : P} : q ⊩ ι p ↔ ∀ q' ≤ q, Compat q' p := by
  constructor
  · intro h q' hq'
    obtain ⟨r, hr, t, ht, hrt⟩ := h q' hq'
    exact ⟨r, hr, hrt.trans ht⟩
  · intro h q' hq'
    obtain ⟨r, hr1, hr2⟩ := h q' hq'
    exact ⟨r, hr1, r, hr2, le_rfl⟩

theorem Forces.mono {p q : P} {φ : RO P} (h : p ⊩ φ) (hq : q ≤ p) : q ⊩ φ :=
  φ.isRegular.down h hq

theorem Forces.of_le {p : P} {φ ψ : RO P} (h : p ⊩ φ) (hφψ : φ ≤ ψ) : p ⊩ ψ := hφψ h

theorem le_iff_forall_forces {φ ψ : RO P} : φ ≤ ψ ↔ ∀ p, p ⊩ φ → p ⊩ ψ :=
  ⟨fun h _ hp => h hp, fun h p hp => h p hp⟩

theorem RO.ext_forces {φ ψ : RO P} (h : ∀ p, p ⊩ φ ↔ p ⊩ ψ) : φ = ψ :=
  RO.ext (Set.ext h)

theorem forces_top (p : P) : p ⊩ (⊤ : RO P) := trivial

theorem not_forces_bot (p : P) : ¬ p ⊩ (⊥ : RO P) := fun h => h

theorem forces_inf {p : P} {φ ψ : RO P} : p ⊩ φ ⊓ ψ ↔ p ⊩ φ ∧ p ⊩ ψ := Iff.rfl

theorem forces_sInf {p : P} {S : Set (RO P)} : p ⊩ sInf S ↔ ∀ φ ∈ S, p ⊩ φ := Iff.rfl

theorem forces_iInf {ι' : Sort v} {p : P} {φ : ι' → RO P} : p ⊩ ⨅ i, φ i ↔ ∀ i, p ⊩ φ i := by
  show p ⊩ sInf (Set.range φ) ↔ _
  rw [forces_sInf]
  constructor
  · intro h i
    exact h _ ⟨i, rfl⟩
  · rintro h _ ⟨i, rfl⟩
    exact h i

theorem forces_sup {p : P} {φ ψ : RO P} :
    p ⊩ φ ⊔ ψ ↔ ∀ q ≤ p, ∃ r ≤ q, r ⊩ φ ∨ r ⊩ ψ :=
  RO.mem_reg_of_down (s := φ.carrier ∪ ψ.carrier) fun _ _ hp hq =>
    Or.imp (fun h => φ.isRegular.down h hq) (fun h => ψ.isRegular.down h hq) hp

theorem forces_sSup {p : P} {S : Set (RO P)} :
    p ⊩ sSup S ↔ ∀ q ≤ p, ∃ r ≤ q, ∃ φ ∈ S, r ⊩ φ :=
  RO.mem_reg_of_down (s := {p | ∃ φ ∈ S, p ∈ φ.carrier}) fun _ _ ⟨φ, hφ, hp⟩ hq =>
    ⟨φ, hφ, φ.isRegular.down hp hq⟩

theorem forces_iSup {ι' : Sort v} {p : P} {φ : ι' → RO P} :
    p ⊩ ⨆ i, φ i ↔ ∀ q ≤ p, ∃ r ≤ q, ∃ i, r ⊩ φ i := by
  show p ⊩ sSup (Set.range φ) ↔ _
  rw [forces_sSup]
  constructor
  · intro h q hq
    obtain ⟨r, hr, _, ⟨i, rfl⟩, hri⟩ := h q hq
    exact ⟨r, hr, i, hri⟩
  · intro h q hq
    obtain ⟨r, hr, i, hri⟩ := h q hq
    exact ⟨r, hr, φ i, ⟨i, rfl⟩, hri⟩

theorem forces_compl {p : P} {φ : RO P} : p ⊩ φᶜ ↔ ∀ q ≤ p, ¬ q ⊩ φ := Iff.rfl

/-- Density: if densely below `p` there are conditions forcing `φ`, then `p` forces `φ`. -/
theorem forces_of_dense {p : P} {φ : RO P} (h : ∀ q ≤ p, ∃ r ≤ q, r ⊩ φ) : p ⊩ φ :=
  φ.isRegular.dense p h

theorem forces_himp {p : P} {φ ψ : RO P} : p ⊩ (φ ⇨ ψ) ↔ ∀ q ≤ p, q ⊩ φ → q ⊩ ψ := by
  rw [himp_eq, forces_sup]
  constructor
  · intro h q hq hqφ
    refine forces_of_dense fun q' hq' => ?_
    obtain ⟨r, hr, hor⟩ := h q' (hq'.trans hq)
    rcases hor with hrψ | hrφ
    · exact ⟨r, hr, hrψ⟩
    · exact (hrφ r le_rfl (hqφ.mono (hr.trans hq'))).elim
  · intro h q hq
    by_cases hex : ∃ r ≤ q, r ⊩ φ
    · obtain ⟨r, hr, hrφ⟩ := hex
      exact ⟨r, hr, Or.inl (h r (hr.trans hq) hrφ)⟩
    · exact ⟨q, le_rfl, Or.inr fun r hr hrφ => hex ⟨r, hr, hrφ⟩⟩

theorem exists_forces_of_ne_bot {φ : RO P} (h : φ ≠ ⊥) : ∃ p, p ⊩ φ := by
  by_contra hne
  apply h
  exact RO.ext_forces fun p => ⟨fun hp => (hne ⟨p, hp⟩).elim, fun hp => (not_forces_bot p hp).elim⟩

theorem eq_top_iff_forall_forces {φ : RO P} : φ = ⊤ ↔ ∀ p, p ⊩ φ :=
  ⟨fun h p => h ▸ forces_top p,
    fun h => RO.ext_forces fun p => ⟨fun _ => forces_top p, fun _ => h p⟩⟩

theorem eq_bot_iff_forall_not_forces {φ : RO P} : φ = ⊥ ↔ ∀ p, ¬ p ⊩ φ :=
  ⟨fun h p => h ▸ not_forces_bot p,
    fun h => RO.ext_forces fun p => ⟨fun hp => (h p hp).elim, fun hp => (not_forces_bot p hp).elim⟩⟩

/-- If `p` does not force `φ`, some extension of `p` forces `φᶜ`. -/
theorem exists_forces_compl_of_not_forces {p : P} {φ : RO P} (h : ¬ p ⊩ φ) :
    ∃ q ≤ p, q ⊩ φᶜ := by
  by_contra hne
  apply h
  refine forces_of_dense fun q hq => ?_
  by_contra h'
  exact hne ⟨q, hq, forces_compl.2 fun r hr hrφ => h' ⟨r, hr, hrφ⟩⟩

theorem ι_mono {p q : P} (h : q ≤ p) : ι q ≤ ι p :=
  forces_iff_ι_le.1 ((forces_ι p).mono h)

theorem ι_ne_bot (p : P) : ι p ≠ ⊥ := fun h => not_forces_bot p (h ▸ forces_ι p)

theorem ι_inf_eq_bot_iff {p q : P} : ι p ⊓ ι q = ⊥ ↔ ¬ Compat p q := by
  constructor
  · rintro h ⟨r, hrp, hrq⟩
    have hr : r ⊩ ι p ⊓ ι q := forces_inf.2 ⟨(forces_ι p).mono hrp, (forces_ι q).mono hrq⟩
    rw [h] at hr
    exact not_forces_bot r hr
  · intro h
    by_contra hne
    obtain ⟨x, hx⟩ := exists_forces_of_ne_bot hne
    obtain ⟨hx1, hx2⟩ := forces_inf.1 hx
    obtain ⟨r, hrx, hrp⟩ := forces_ι_iff.1 hx1 x le_rfl
    obtain ⟨r', hr'r, hr'q⟩ := forces_ι_iff.1 (hx2.mono hrx) r le_rfl
    exact h ⟨r', hr'r.trans hrp, hr'q⟩

theorem forces_biSup {ι' : Type v} {S : Set ι'} {p : P} {φ : ι' → RO P} :
    p ⊩ (⨆ i ∈ S, φ i) ↔ ∀ q ≤ p, ∃ r ≤ q, ∃ i ∈ S, r ⊩ φ i := by
  rw [forces_iSup]
  constructor
  · intro h q hq
    obtain ⟨r, hr, i, hri⟩ := h q hq
    rw [forces_iSup] at hri
    obtain ⟨r', hr', hiS, hr'φ⟩ := hri r le_rfl
    exact ⟨r', hr'.trans hr, i, hiS, hr'φ⟩
  · intro h q hq
    obtain ⟨r, hr, i, hiS, hrφ⟩ := h q hq
    exact ⟨r, hr, i, hrφ.of_le (le_iSup (fun _ : i ∈ S => φ i) hiS)⟩

theorem forces_biSup_ι {ι' : Type v} {S : Set ι'} {f : ι' → P} {p : P} :
    p ⊩ (⨆ i ∈ S, ι (f i)) ↔ ∀ q ≤ p, ∃ r ≤ q, ∃ i ∈ S, r ≤ f i := by
  rw [forces_biSup]
  constructor
  · intro h q hq
    obtain ⟨r, hr, i, hiS, hri⟩ := h q hq
    obtain ⟨r', hr'r, hr'i⟩ := forces_ι_iff.1 hri r le_rfl
    exact ⟨r', hr'r.trans hr, i, hiS, hr'i⟩
  · intro h q hq
    obtain ⟨r, hr, i, hiS, hri⟩ := h q hq
    exact ⟨r, hr, i, hiS, (forces_ι (f i)).mono hri⟩

theorem forces_iSup_ι {p : P} {D : Set P} :
    p ⊩ (⨆ d ∈ D, ι d) ↔ ∀ q ≤ p, ∃ r ≤ q, ∃ d ∈ D, r ≤ d :=
  forces_biSup_ι (f := fun d => d)

/-- If `D` is dense below `p` then `ι p ≤ ⨆ d ∈ D, ι d`. -/
theorem ι_le_iSup_of_dense {p : P} {D : Set P} (h : ∀ q ≤ p, ∃ r ≤ q, r ∈ D) :
    ι p ≤ ⨆ d ∈ D, ι d :=
  forces_iff_ι_le.1 <| forces_iSup_ι.2 fun q hq =>
    let ⟨r, hr, hrD⟩ := h q hq
    ⟨r, hr, r, hrD, le_rfl⟩

end Basic

/-! ## Chain conditions and closure -/

section Chain

variable {P : Type u} [Preorder P]

/-- An antichain: pairwise incompatible. -/
def IsAntichainP (A : Set P) : Prop := A.Pairwise fun a b => ¬ Compat a b

/-- `κ`-chain condition: every antichain has cardinality `< κ`. -/
def ChainCond (κ : Cardinal.{u}) (P : Type u) [Preorder P] : Prop :=
  ∀ A : Set P, IsAntichainP A → Cardinal.mk A < κ

/-- Countable chain condition. -/
def CCC (P : Type u) [Preorder P] : Prop := ∀ A : Set P, IsAntichainP A → A.Countable

/-- Countably closed: every descending `ω`-sequence has a lower bound. -/
def CountablyClosed (P : Type u) [Preorder P] : Prop :=
  ∀ f : ℕ → P, (∀ n, f (n + 1) ≤ f n) → ∃ q, ∀ n, q ≤ f n

theorem ccc_iff_chainCond : CCC P ↔ ChainCond (Cardinal.aleph 1) P :=
  forall_congr' fun _ => imp_congr_right fun _ =>
    (Cardinal.lt_aleph_one_iff.trans Cardinal.le_aleph0_iff_set_countable).symm

/-- Antichains of nonzero elements of `RO P` come from antichains of `P`: the chain condition
transfers to the algebra. -/
theorem RO.antichain_card_lt {κ : Cardinal.{u}} (hκ : ChainCond κ P)
    (_hreg : Cardinal.aleph0 < κ)
    (A : Set (RO P)) (hA : ⊥ ∉ A) (hdisj : A.PairwiseDisjoint id) : Cardinal.mk A < κ := by
  have hne : ∀ φ : A, ∃ p, p ⊩ (φ : RO P) := fun φ =>
    exists_forces_of_ne_bot fun h => hA (h ▸ φ.2)
  choose f hf using hne
  have hinc : ∀ φ ψ : A, φ ≠ ψ → ¬ Compat (f φ) (f ψ) := by
    rintro φ ψ hne ⟨r, hr1, hr2⟩
    have h0 : (φ : RO P) ⊓ ψ = ⊥ :=
      disjoint_iff.1 (hdisj φ.2 ψ.2 fun h => hne (Subtype.ext h))
    have hr : r ⊩ (φ : RO P) ⊓ ψ := forces_inf.2 ⟨(hf φ).mono hr1, (hf ψ).mono hr2⟩
    rw [h0] at hr
    exact not_forces_bot r hr
  have hinj : Function.Injective f := fun φ ψ h => by
    by_contra hne
    exact hinc φ ψ hne ⟨f φ, le_rfl, h.le⟩
  have hanti : IsAntichainP (Set.range f) := by
    rintro _ ⟨φ, rfl⟩ _ ⟨ψ, rfl⟩ hne
    exact hinc φ ψ fun h => hne (congrArg f h)
  rw [← Cardinal.mk_range_eq f hinj]
  exact hκ _ hanti

end Chain

/-! ## Complete embeddings -/

section Embedding

variable {Q : Type u} {P : Type v} [Preorder Q] [Preorder P]

/-- `e : Q → P` is a complete embedding: monotone, preserves incompatibility, and every condition
of `P` has a reduction to `Q`. -/
structure CompleteEmb (e : Q → P) : Prop where
  mono : ∀ ⦃a b : Q⦄, a ≤ b → e a ≤ e b
  incompat : ∀ ⦃a b : Q⦄, ¬ Compat a b → ¬ Compat (e a) (e b)
  reduction : ∀ p : P, ∃ q : Q, ∀ q' ≤ q, Compat (e q') p

namespace CompleteEmb

variable {e : Q → P}

/-- The induced map of regular open algebras. -/
def lift (_h : CompleteEmb e) : RO Q → RO P := fun φ => ⨆ q ∈ φ.carrier, ι (e q)

theorem compat_of_compat (h : CompleteEmb e) {a b : Q} (hc : Compat (e a) (e b)) :
    Compat a b := by
  by_contra hn
  exact h.incompat hn hc

/-- A reduction of `y` below any `q` whose image is compatible with `y`. -/
theorem exists_reduction_below (h : CompleteEmb e) {y : P} {q : Q} (hc : Compat y (e q)) :
    ∃ q' ≤ q, ∀ q'' ≤ q', Compat (e q'') y := by
  obtain ⟨w, hwy, hwq⟩ := hc
  obtain ⟨q₀, hq₀⟩ := h.reduction w
  obtain ⟨q', hq'0, hq'q⟩ : Compat q₀ q := by
    apply h.compat_of_compat
    obtain ⟨v, hv1, hv2⟩ := hq₀ q₀ le_rfl
    exact ⟨v, hv1, hv2.trans hwq⟩
  refine ⟨q', hq'q, fun q'' hq'' => ?_⟩
  obtain ⟨v, hv1, hv2⟩ := hq₀ q'' (hq''.trans hq'0)
  exact ⟨v, hv1, hv2.trans hwy⟩

theorem forces_lift (h : CompleteEmb e) {x : P} {φ : RO Q} :
    x ⊩ h.lift φ ↔ ∀ y ≤ x, ∃ z ≤ y, ∃ q ∈ φ.carrier, z ≤ e q := by
  show x ⊩ ⨆ q ∈ φ.carrier, ι (e q) ↔ _
  exact forces_biSup_ι

theorem forces_lift' (h : CompleteEmb e) {x : P} {φ : RO Q} :
    x ⊩ h.lift φ ↔ ∀ y ≤ x, ∃ q, q ⊩ φ ∧ Compat y (e q) := by
  rw [h.forces_lift]
  constructor
  · intro hx y hy
    obtain ⟨z, hz, q, hq, hzq⟩ := hx y hy
    exact ⟨q, hq, z, hz, hzq⟩
  · intro hx y hy
    obtain ⟨q, hq, z, hz, hzq⟩ := hx y hy
    exact ⟨z, hz, q, hq, hzq⟩

theorem forces_lift_iff (h : CompleteEmb e) {q : Q} {φ : RO Q} : e q ⊩ h.lift φ ↔ q ⊩ φ := by
  constructor
  · intro hx
    refine forces_of_dense fun q₁ hq₁ => ?_
    by_contra hn
    obtain ⟨q', hq', hc⟩ := h.forces_lift'.1 hx (e q₁) (h.mono hq₁)
    obtain ⟨r, hr1, hr2⟩ := h.compat_of_compat hc
    exact hn ⟨r, hr1, hq'.mono hr2⟩
  · intro hq
    exact h.forces_lift.2 fun y hy => ⟨y, le_rfl, q, hq, hy⟩

theorem lift_le_iff (h : CompleteEmb e) {φ : RO Q} {ψ : RO P} :
    h.lift φ ≤ ψ ↔ ∀ q, q ⊩ φ → e q ⊩ ψ := by
  constructor
  · intro hle q hq
    exact (h.forces_lift_iff.2 hq).of_le hle
  · intro H
    rw [le_iff_forall_forces]
    intro x hx
    refine forces_of_dense fun y hy => ?_
    obtain ⟨z, hz, q, hq, hzq⟩ := h.forces_lift.1 hx y hy
    exact ⟨z, hz, (H q hq).mono hzq⟩

theorem lift_mono (h : CompleteEmb e) {φ ψ : RO Q} (hφψ : φ ≤ ψ) : h.lift φ ≤ h.lift ψ :=
  h.lift_le_iff.2 fun _ hq => h.forces_lift_iff.2 (hq.of_le hφψ)

theorem lift_ι (h : CompleteEmb e) (q : Q) : h.lift (ι q) = ι (e q) := by
  apply le_antisymm
  · refine h.lift_le_iff.2 fun q' hq' => ?_
    rw [forces_ι_iff]
    intro y hy
    obtain ⟨q₁, hq₁q', hq₁⟩ := h.exists_reduction_below (⟨y, le_rfl, hy⟩ : Compat y (e q'))
    obtain ⟨q₂, hq₂1, hq₂q⟩ := forces_ι_iff.1 hq' q₁ hq₁q'
    obtain ⟨v, hv1, hv2⟩ := hq₁ q₂ hq₂1
    exact ⟨v, hv2, hv1.trans (h.mono hq₂q)⟩
  · exact forces_iff_ι_le.1 (h.forces_lift_iff.2 (forces_ι q))

theorem lift_iSup (h : CompleteEmb e) {ι' : Sort w} (φ : ι' → RO Q) :
    h.lift (⨆ i, φ i) = ⨆ i, h.lift (φ i) := by
  apply le_antisymm
  · refine h.lift_le_iff.2 fun q hq => ?_
    refine forces_iSup.2 fun y hy => ?_
    obtain ⟨q₁, hq₁q, hq₁⟩ := h.exists_reduction_below (⟨y, le_rfl, hy⟩ : Compat y (e q))
    obtain ⟨r, hr, i, hri⟩ := forces_iSup.1 hq q₁ hq₁q
    obtain ⟨v, hv1, hv2⟩ := hq₁ r hr
    exact ⟨v, hv2, i, (h.forces_lift_iff.2 hri).mono hv1⟩
  · exact iSup_le fun i => h.lift_mono (le_iSup φ i)

theorem lift_top (h : CompleteEmb e) : h.lift ⊤ = ⊤ :=
  eq_top_iff_forall_forces.2 fun _ => h.forces_lift'.2 fun y _ =>
    let ⟨q₀, hq₀⟩ := h.reduction y
    ⟨q₀, forces_top q₀, (hq₀ q₀ le_rfl).symm⟩

theorem lift_bot (h : CompleteEmb e) : h.lift ⊥ = ⊥ :=
  eq_bot_iff_forall_not_forces.2 fun x hx =>
    let ⟨q, hq, _⟩ := h.forces_lift'.1 hx x le_rfl
    not_forces_bot q hq

theorem lift_compl (h : CompleteEmb e) (φ : RO Q) : h.lift φᶜ = (h.lift φ)ᶜ := by
  have h1 : h.lift φᶜ ⊓ h.lift φ = ⊥ := by
    refine eq_bot_iff_forall_not_forces.2 fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := forces_inf.1 hx
    obtain ⟨q, hq, w, hwx, hwq⟩ := h.forces_lift'.1 hx1 x le_rfl
    obtain ⟨q', hq', hc⟩ := h.forces_lift'.1 hx2 w hwx
    obtain ⟨q'', hq''q', hq''⟩ := h.exists_reduction_below hc
    obtain ⟨v, hv1, hv2⟩ := hq'' q'' le_rfl
    obtain ⟨r, hr1, hr2⟩ := h.compat_of_compat ⟨v, hv1, hv2.trans hwq⟩
    exact forces_compl.1 hq r hr2 (hq'.mono (hr1.trans hq''q'))
  have h2 : h.lift φᶜ ⊔ h.lift φ = ⊤ := by
    refine eq_top_iff_forall_forces.2 fun x => forces_sup.2 fun y _ => ?_
    obtain ⟨q₀, hq₀⟩ := h.reduction y
    by_cases hex : ∃ q₁ ≤ q₀, q₁ ⊩ φ
    · obtain ⟨q₁, hq₁, hq₁φ⟩ := hex
      obtain ⟨v, hv1, hv2⟩ := hq₀ q₁ hq₁
      exact ⟨v, hv2, Or.inr ((h.forces_lift_iff.2 hq₁φ).mono hv1)⟩
    · obtain ⟨v, hv1, hv2⟩ := hq₀ q₀ le_rfl
      have hc : q₀ ⊩ φᶜ := forces_compl.2 fun r hr hrφ => hex ⟨r, hr, hrφ⟩
      exact ⟨v, hv2, Or.inl ((h.forces_lift_iff.2 hc).mono hv1)⟩
  exact eq_compl_iff_isCompl.2 ⟨disjoint_iff.2 h1, codisjoint_iff.2 h2⟩

theorem lift_iInf (h : CompleteEmb e) {ι' : Sort w} (φ : ι' → RO Q) :
    h.lift (⨅ i, φ i) = ⨅ i, h.lift (φ i) := by
  have hφ : (⨅ i, φ i) = (⨆ i, (φ i)ᶜ)ᶜ := by
    rw [compl_iSup]
    simp only [compl_compl]
  rw [hφ, h.lift_compl, h.lift_iSup, compl_iSup]
  simp only [h.lift_compl, compl_compl]

theorem lift_inf (h : CompleteEmb e) (φ ψ : RO Q) : h.lift (φ ⊓ ψ) = h.lift φ ⊓ h.lift ψ := by
  rw [inf_eq_iInf φ ψ, h.lift_iInf, inf_eq_iInf (h.lift φ) (h.lift ψ)]
  congr 1
  funext b
  cases b <;> rfl

theorem lift_sup (h : CompleteEmb e) (φ ψ : RO Q) : h.lift (φ ⊔ ψ) = h.lift φ ⊔ h.lift ψ := by
  rw [sup_eq_iSup φ ψ, h.lift_iSup, sup_eq_iSup (h.lift φ) (h.lift ψ)]
  congr 1
  funext b
  cases b <;> rfl

theorem lift_le_lift_iff (h : CompleteEmb e) {φ ψ : RO Q} : h.lift φ ≤ h.lift ψ ↔ φ ≤ ψ :=
  ⟨fun hle => le_iff_forall_forces.2 fun _ hq =>
      h.forces_lift_iff.1 ((h.forces_lift_iff.2 hq).of_le hle),
    h.lift_mono⟩

theorem lift_injective (h : CompleteEmb e) : Function.Injective h.lift := fun _ _ hφψ =>
  le_antisymm (h.lift_le_lift_iff.1 hφψ.le) (h.lift_le_lift_iff.1 hφψ.ge)

/-- Projection: the least element of `RO Q` whose lift is above `ψ`. -/
def proj (h : CompleteEmb e) (ψ : RO P) : RO Q := sInf {φ | ψ ≤ h.lift φ}

theorem le_lift_proj (h : CompleteEmb e) (ψ : RO P) : ψ ≤ h.lift (h.proj ψ) := by
  show ψ ≤ h.lift (sInf {φ | ψ ≤ h.lift φ})
  rw [sInf_eq_iInf', h.lift_iInf]
  exact le_iInf fun φ => φ.2

theorem proj_le_iff (h : CompleteEmb e) {ψ : RO P} {φ : RO Q} : h.proj ψ ≤ φ ↔ ψ ≤ h.lift φ :=
  ⟨fun hle => (h.le_lift_proj ψ).trans (h.lift_mono hle), fun hle => sInf_le hle⟩

/-- The largest element of `RO Q` whose lift is below `ψ` ("the quotient forces `ψ`"). -/
def interior (h : CompleteEmb e) (ψ : RO P) : RO Q := sSup {φ | h.lift φ ≤ ψ}

theorem lift_interior_le (h : CompleteEmb e) (ψ : RO P) : h.lift (h.interior ψ) ≤ ψ := by
  show h.lift (sSup {φ | h.lift φ ≤ ψ}) ≤ ψ
  rw [sSup_eq_iSup', h.lift_iSup]
  exact iSup_le fun φ => φ.2

theorem le_interior_iff (h : CompleteEmb e) {ψ : RO P} {φ : RO Q} :
    φ ≤ h.interior ψ ↔ h.lift φ ≤ ψ :=
  ⟨fun hle => (h.lift_mono hle).trans (h.lift_interior_le ψ), fun hle => le_sSup hle⟩

theorem comp {R : Type w} [Preorder R] {f : P → R} (hf : CompleteEmb f) (he : CompleteEmb e) :
    CompleteEmb (f ∘ e) where
  mono _ _ hab := hf.mono (he.mono hab)
  incompat _ _ hab := hf.incompat (he.incompat hab)
  reduction r := by
    obtain ⟨p₀, hp₀⟩ := hf.reduction r
    obtain ⟨q₀, hq₀⟩ := he.reduction p₀
    refine ⟨q₀, fun q' hq' => ?_⟩
    obtain ⟨w, hw1, hw2⟩ := hq₀ q' hq'
    obtain ⟨v, hv1, hv2⟩ := hp₀ w hw2
    exact ⟨v, hv1.trans (hf.mono hw1), hv2⟩

end CompleteEmb

end Embedding

end OCA
