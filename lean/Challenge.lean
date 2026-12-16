import Challenge.Proofs
import Challenge.SetLanguage
import Challenge.Sentences

/-!
# Todorčević's Open Coloring Axiom is consistent with a large continuum

Formulas are those of the pure first-order language with equality and membership
(`OAI.PartitionConsistency.Formula`), and a theory is consistent when there is no finite derivation of
falsity from it in classical natural deduction (`OAI.PartitionConsistency.Consistent`). `SetLanguage.ZF`
is Zermelo–Fraenkel set theory, `SetLanguage.AC` is the axiom of choice, `OCA.Sent.OCA` is the Open
Coloring Axiom for the reals and `OCA.Sent.contGtAleph2` is `2^ℵ₀ > ℵ₂`.

This file states the main theorem. The `Challenge` library imports only Mathlib. The definitions are in
`Challenge/Proofs.lean`, `Challenge/SetLanguage.lean` and `Challenge/Sentences.lean`, with the same text,
in the same order, as in `OAI/SetTheory/PartitionConsistency/Logic/Proofs.lean`,
`OAI/SetTheory/PartitionConsistency/Logic/SetLanguage.lean` and `OCA/Final/Sentences.lean`; `finalTheory`
below has the same text as in `OCA/Main.lean`.

* `OCA.main_consistency`: if ZF is consistent, then so is ZF + AC + OCA + `2^ℵ₀ > ℵ₂`.
-/

namespace OCA

open OAI OAI.PartitionConsistency

/-- `ZF + AC + OCA + 2^ℵ₀ > ℵ₂`. -/
def finalTheory : Theory :=
  SetLanguage.ZF ∪ {SetLanguage.AC, Sent.OCA, Sent.contGtAleph2}

/-- The main theorem. -/
theorem main_consistency :
    PartitionConsistency.Consistent SetLanguage.ZF → PartitionConsistency.Consistent finalTheory := by
  sorry

end OCA
