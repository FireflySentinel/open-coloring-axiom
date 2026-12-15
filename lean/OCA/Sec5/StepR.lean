import OCA.Sec5.RStep

/-!
# PROOF.md §5.3–§5.5, `R` layers

The step of Lemma 6 at an `R` layer, from the ground form `OCA.Sec5.Setting.stepR_ground` (the
references at the later `T` layers, Lemma 4 for the slot tuples, the new images of the new nodes
with strings contained in the references and avoiding the forbidden positions, and §5.5 at every
later `T` layer).
-/

namespace OCA

open Classical Cardinal

noncomputable section

namespace Sec5

namespace Setting

variable {𝒬 : Set QFam} (S : Setting 𝒬)

/-- §5.3–§5.5, `R` layers: the step of Lemma 6 from the cut `β` to `β + 1` (「在 `R` 层
`β ∈ M ∩ α` 还有如下加强……凡按这些要求把新节点送到相应纤维中不同的 `I` 外节点、并固定 `J_β` 的置换 `ρ`，都有
`ρ h^{β+1} ∈ H_α`。这样的像总能选出」), from `stepR_ground` with no extra references and no extra
forbidden positions. -/
theorem step_R (hS : S.Shorter) {β : Th} (hβR : β.IsR) (hβ : S.IsCut β)
    (hβα : (β : WithTop Th) < S.α) : S.StepAt β := by
  intro q hq
  obtain ⟨ρ, hρ, hρJ, r, hrq, hru, -⟩ := S.stepR_ground hS (S.kinds qAntiS_mem_kinds5)
    (S.kinds qGamS_mem_kinds5) hβR hβ hβα hq (fun _ => ∅)
    (fun _ _ => ⟨Set.countable_empty, fun _ hv => hv.elim⟩) ∅ Set.countable_empty
    (fun _ hz => hz.elim)
  exact ⟨ρ, hρ, hρJ, r, hrq, hru⟩

end Setting

end Sec5

end

end OCA
