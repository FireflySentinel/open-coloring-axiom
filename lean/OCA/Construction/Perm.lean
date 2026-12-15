import OCA.Construction.Perm.Extend
import OCA.Construction.Order

/-!
# PROOF.md §3 (置换): permutations of the nodes

The files `OCA/Construction/Perm/*` formalize the paragraph 「置换」 of PROOF.md §3.

* `Perm/Action.lean`: bijections of nodes (`NodeEquiv`) and their action on words, point codes,
  color codes, side items, layer data, conditions and types (`Word.map`, `PCode.map`, `CCode.map`,
  `SideItem.map`, `TData.map`, `RData.map`, `LDatum.map`, `Cond.map`, `TypeData.map`).
* `Perm/Shape.lean`: the shape conditions (`IsShape`: Cohen nodes to Cohen nodes, parent nodes to
  parent nodes of the same layer, the children of `t` to children of `π t`; layer numbers, slot
  numbers and copy numbers `n` are not touched) and admissibility below `α` (`PRelab α π`: the
  type `(e, 𝒳)` of every parent node of `D_{<α}` goes to `(π ∘ e, π𝒳)`, also for `π⁻¹`);
  `Relab π = PRelab ⊤ π`.
* `Perm/Generic.lean`, `Perm/Spec.lean`: by recursion on the layers, condition (4), the nodes
  of every layer, the legality of every layer, the order, word legality and the clique
  statements are invariant (`PRelab.hinv`, `PRelab.mem_D_iff`, `PRelab.included_iff`,
  `PRelab.cond4_iff`, `PRelab.Cs_iff`, `PRelab.Cle_iff`, `PRelab.Sok_iff`,
  `PRelab.cliqueVal_iff`); hence the automorphisms `PRelab.cmap` of `C_β` and `PRelab.pmap` of
  `C_β * S_β'`, the transport of atoms and Boolean values (`Ctx.wordAtom_image`,
  `Ctx.condAtom_image`, `Ctx.codeBits_map`, `Ctx.slotBits_map`, `Ctx.inAAtom_image`,
  `Ctx.filledAtom_image`, `Ctx.roMap_memF`, `Ctx.roMap_eqColorF`, `Ctx.forcedOne_map`,
  `Ctx.forcedOneRO_map`, `Ctx.inXRO_map`, `Ctx.inXtRO_map`), commutation with restriction
  (`PRelab.cmap_res`), and: fixing a node fixes its predecessors (`PRelab.fix_pred`).
* `Perm/Extend.lean`: extension of an admissible permutation of an initial segment fixing the
  part of a downward closed `I` there to an admissible permutation fixing `I`
  (`exists_relab_fixing`), with prescribed images of at most `μ` nodes outside `I` in one layer
  (`exists_relab_prescribe`), and gluing along increasing initial segments
  (`exists_relab_glue`).
-/

namespace OCA

open Classical Transport

set_option linter.unusedSectionVars false

noncomputable section

variable {α β : WithTop Th} {π σ : NodeEquiv}

namespace PRelab

/-- The action commutes with restriction to initial segments. -/
theorem cmap_res (h : PRelab α π) (hβ : β ≤ α) {γ : Th} (hγ : (γ : WithTop Th) ≤ β) (p : C β) :
    h.cmap (le_trans hγ hβ) (CT.res hγ p) = CT.res hγ (h.cmap hβ p) :=
  CT.ext_val (Cond.restrict_map π p.val γ)

/-- Forcing is preserved by the action on `C_β * S_β'`. -/
theorem pmap_forces_iff (h : PRelab α π) {β' : WithTop Th} (hβ : β ≤ α) (hβ' : β' ≤ α)
    (x : Pt β β') (φ : RO (Pt β β')) : h.pmap hβ hβ' x ⊩ roMap (h.pmap hβ hβ') φ ↔ x ⊩ φ :=
  forces_roMap_apply _ φ x

/-- Forcing is preserved by the action on `C_β`. -/
theorem cmap_forces_iff (h : PRelab α π) (hβ : β ≤ α) (p : C β) (φ : RO (C β)) :
    h.cmap hβ p ⊩ roMap (h.cmap hβ) φ ↔ p ⊩ φ :=
  forces_roMap_apply _ φ p

end PRelab

namespace Relab

theorem refl : Relab NodeEquiv.refl := PRelab.refl

theorem symm (h : Relab π) : Relab π.symm := PRelab.symm h

theorem trans (h : Relab π) (h' : Relab σ) : Relab (π.trans σ) := PRelab.trans h h'

end Relab

/-! ## Objects supported by fixed nodes are fixed -/

theorem PCode.map_eq_self {y : PCode} (h : ∀ n ∈ y.nodes, π.toEquiv n = n) : y.map π = y :=
  (PCode.map_congr π NodeEquiv.refl h).trans (PCode.map_refl y)

theorem CCode.map_eq_self {F : CCode} (h : ∀ n ∈ F.nodes, π.toEquiv n = n) : F.map π = F :=
  (CCode.map_congr π NodeEquiv.refl h).trans (CCode.map_refl F)

theorem TypeData.map_eq_self {τ : TypeData} (hτ : ∀ x ∈ τ.tab, x.1.Small)
    (h : ∀ n ∈ τ.nodes, π.toEquiv n = n) : τ.map π = τ :=
  (TypeData.map_congr (σ := NodeEquiv.refl) hτ h).trans (TypeData.map_refl τ)

end

end OCA
