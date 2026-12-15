import OCA.Forcing.Names
import OCA.L2.Words

/-!
# Lemma 2: the statements "S_β is ccc in V[H_α]"

`legalRO α β w = ⟦w ∈ S_β⟧ ∈ RO (C_α)`, `compatRO`, `antiRO`, and `CCCin α β`: in `V[H_α]` every
antichain of `S_β` is countable.  Also `projC`: "possibly", the projection of a value of
`C_α * S_β` to `C_α`.
-/

namespace OCA

noncomputable section

open Classical

set_option linter.unusedSectionVars false

/-- `⟦w ∈ S_β⟧` as an element of `RO (C_α)`. -/
def legalRO (α β : WithTop Th) (w : Word) : RO (C α) := RO.reg {p | p.val ∈ Sok β w}

/-- Compatibility of two words in `S_β` inside `V[H_α]`. -/
def compatRO (α β : WithTop Th) (v w : Word) : RO (C α) :=
  ⨆ (u : Word) (_ : u ≤ v) (_ : u ≤ w), legalRO α β u

/-- `⟦A is an antichain of S_β⟧`. -/
def antiRO (α β : WithTop Th) (A : SName Word (C α)) : RO (C α) :=
  ⨅ (v : Word) (w : Word) (_ : v ≠ w), (A v ⊓ A w ⇨ (compatRO α β v w)ᶜ)

/-- In `V[H_α]`, `S_β` is ccc. -/
def CCCin (α β : WithTop Th) : Prop :=
  ∀ A : SName Word (C α), SName.subset A (legalRO α β) ⊓ antiRO α β A ≤ SName.countable A

/-- "Possibly": the projection of a value of `C_α * S_β` to `C_α`. -/
def projC (α β : WithTop Th) (φ : RO (Pt α β)) : RO (C α) :=
  RO.reg {p | ∃ s : Word, ∃ h : p.val ∈ Sok β s, (L2.Pt.mk' p.val s p.mem h : Pt α β) ⊩ φ}

namespace L2

variable {α β : WithTop Th}

theorem forces_legalRO_of_mem {p : C α} {w : Word} (h : p.val ∈ Sok β w) :
    p ⊩ legalRO α β w := RO.subset_reg h

/-- A condition forcing legality has densely many extensions that are legal outright. -/
theorem legalRO_dense (hβα : β ≤ α) {p : C α} {w : Word} (h : p ⊩ legalRO α β w) :
    ∀ q ≤ p, ∃ r ≤ q, r.val ∈ Sok β w := by
  intro q hq
  obtain ⟨r, hr, t, ht, hrt⟩ := h q hq
  exact ⟨r, hr, Sok_mono hβα (Cle.of_le hrt) ht⟩

theorem legalRO_exists (hβα : β ≤ α) {p : C α} {w : Word} (h : p ⊩ legalRO α β w) :
    ∃ r ≤ p, r.val ∈ Sok β w := legalRO_dense hβα h p le_rfl

theorem forces_compatRO {p : C α} {u v w : Word} (huv : u ≤ v) (huw : u ≤ w)
    (h : p.val ∈ Sok β u) : p ⊩ compatRO α β v w :=
  forces_iSup_of u (forces_iSup_of huv (forces_iSup_of huw (forces_legalRO_of_mem h)))

/-- From a forced antichain: two distinct members forced together are not compatible. -/
theorem not_compat_of_anti {p : C α} {A : SName Word (C α)} (hA : p ⊩ antiRO α β A)
    {v w : Word} (hvw : v ≠ w) (hv : p ⊩ A v) (hw : p ⊩ A w) {u : Word} (huv : u ≤ v)
    (huw : u ≤ w) (hu : p.val ∈ Sok β u) : False := by
  have h1 := forces_iInf.1 (forces_iInf.1 (forces_iInf.1 hA v) w) hvw
  exact (forces_compatRO huv huw hu).not_compl (h1.mp (forces_inf.2 ⟨hv, hw⟩))

theorem forces_legal_of_subset {p : C α} {A : SName Word (C α)}
    (h : p ⊩ SName.subset A (legalRO α β)) {w : Word} (hw : p ⊩ A w) : p ⊩ legalRO α β w :=
  (SName.forces_subset.1 h w p le_rfl hw)

/-- Reduction of `CCCin` to: no condition forces an uncountable antichain. -/
theorem CCCin_of (h : ∀ (q : C α) (A : SName Word (C α)), q ⊩ SName.subset A (legalRO α β) →
    q ⊩ antiRO α β A → q ⊩ SName.uncountable A → False) : CCCin α β := by
  intro A
  rw [le_iff_forall_forces]
  intro p hp
  obtain ⟨h1, h2⟩ := forces_inf.1 hp
  by_contra hne
  obtain ⟨q, hq, hqc⟩ := exists_forces_compl_of_not_forces hne
  exact h q A (h1.mono hq) (h2.mono hq) hqc

end L2

end

end OCA
