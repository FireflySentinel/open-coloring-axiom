import OCA.Final.Choice
import OCA.Final.Continuum
import OCA.Final.OCAForced
import OAI.SetTheory.PartitionConsistency.Logic.Proofs

/-!
# The main theorem

`Con(ZF) → Con(ZF + AC + OCA + 2^ℵ₀ > ℵ₂)`, in the pure `∈`-language of
`OAI.PartitionConsistency.SetLanguage` (sentences in `OCA.Final.Sentences`).

The proof is the forcing interpretation of `OCA.Final.System`: the full forcing extension by
`ℙ = C_θ * S_θ` forces every axiom of `ZF` (OAI's `forces_ZF`), `AC` (`OCA.Final.Choice`),
`OCA` (`OCA.Final.OCAForced`) and `2^ℵ₀ > ℵ₂` (`OCA.Final.Continuum`); soundness of the forcing
interpretation for the classical calculus (OAI's `consistent_of_forces`) gives syntactic
consistency.  As for OAI's `main_consistency`, the hypothesis is not needed: the forcing
construction is carried out in Lean's metatheory.
-/

namespace OCA

open OAI OAI.PartitionConsistency

/-- `ZF + AC + OCA + 2^ℵ₀ > ℵ₂`. -/
def finalTheory : Theory :=
  SetLanguage.ZF ∪ {SetLanguage.AC, Sent.OCA, Sent.contGtAleph2}

/-- Every axiom of the final theory is forced by every condition. -/
theorem forces_final (p : PO) : ∀ φ ∈ finalTheory, sys.Forces Fin.elim0 p φ := by
  intro φ hφ
  rcases hφ with hφ | hφ
  · exact forces_ZF p φ hφ
  · rcases hφ with rfl | rfl | rfl
    · exact forces_AC p
    · exact forces_OCA p
    · exact forces_contGtAleph2 p

/-- The main theorem. -/
theorem main_consistency :
    PartitionConsistency.Consistent SetLanguage.ZF → PartitionConsistency.Consistent finalTheory := by
  intro _
  exact sys.consistent_of_forces ⊤ (forces_final ⊤)

end OCA
