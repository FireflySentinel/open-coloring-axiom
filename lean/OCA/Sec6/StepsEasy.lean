import OCA.Sec6.Induction

/-!
# PROOF.md §6, the steps of (15) at trivial and `T` layers

「在 `T` 层，无新 `S` 字出现」: the new nodes of a `T` layer are parent nodes, which never occur in
legal words; the codes (with their never-legal entries removed, `cleanR`) supported by
`J_{β+1}` are already supported by `J_β`.  Trivial layers carry no nodes.  In both cases (15) is
kept with no new permutation.
-/

namespace OCA

open Classical

noncomputable section

namespace Sec6

open Sec5

/-- `D_{<β+1} = D_{<β} ∪ D(β)`. -/
theorem mem_Dlt_succ {β : Th} {n : Node} (h : n ∈ Dlt (β.succ : WithTop Th)) :
    n ∈ Dlt (β : WithTop Th) ∨ n ∈ D β := by
  obtain ⟨hlt, hn⟩ := mem_Dlt_iff.1 h
  have hle : n.layer ≤ β := Th.lt_succ_iff.1 (WithTop.coe_lt_coe.1 hlt)
  rcases eq_or_lt_of_le hle with heq | hlt'
  · right
    rw [← heq]
    exact hn
  · left
    exact mem_Dlt_iff.2 ⟨WithTop.coe_lt_coe.2 hlt', hn⟩

namespace Setting

variable {𝒬 : Set QFam} {S : Sec5.Setting 𝒬} {γ : Th} {x : PCode}

/-- The step of (15) over a layer whose nodes never occur in the cleaned codes. -/
theorem succ15_of_noNew {β : Th}
    (hno : ∀ n ∈ D β, ¬ (n.IsCohen ∨ n.IsRNode)) : Succ15At S γ x β := by
  intro q hq hav
  refine ⟨NodeEquiv.refl, PRelab.refl, fun _ _ => rfl, q, CLe.refl hq.1,
    by rw [Cond.map_refl]; exact hq, ?_⟩
  intro F hF hu hJ
  refine hav F hF hu fun n hn => ?_
  rcases hJ hn with hnI | hnD
  · exact Or.inl hnI
  · rcases mem_Dlt_succ hnD with h | h
    · exact Or.inr h
    · exact absurd (cleanR_nodes_kind F hn) (hno n h)

/-- Trivial layers carry no nodes. -/
theorem succ15_triv {β : Th} (hT : ¬ β.IsT) (hR : ¬ β.IsR) (hZ : β ≠ Th.zero) :
    Succ15At S γ x β :=
  succ15_of_noNew fun n hn => by
    rw [Sec5.Setting.D_triv hT hR hZ] at hn
    exact absurd hn (Set.notMem_empty n)

/-- At a `T` layer the new nodes are parent nodes. -/
theorem succ15_T {β : Th} (hT : β.IsT) : Succ15At S γ x β :=
  succ15_of_noNew fun n hn => by
    obtain ⟨j, i, τ, rfl, -, -⟩ := Layers.mem_D_T hT hn
    rintro (h | h) <;> exact h

end Setting

end Sec6

end

end OCA
