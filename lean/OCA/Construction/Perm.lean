import OCA.Construction.Perm.Extend
import OCA.Construction.Order

/-!
# §4 (permutations of the nodes)

The files `OCA/Construction/Perm/*` formalize the two paragraphs on permutations at the end of §4.

* `Perm/Action.lean`: bijections of nodes mapping Cohen nodes to Cohen nodes (`NodeEquiv`) and their
  action on words, point codes, color codes, preparation entries and conditions by renaming the
  nodes (`Word.map`, `PCode.map`, `CCode.map`, `Datum.map`, `Cond.map`); objects whose nodes are
  fixed are fixed (`Word.map_eq_self`, `PCode.map_eq_self`, `CCode.map_eq_self`,
  `Datum.map_eq_self`, `Cond.map_eq_self`).
* `Perm/Shape.lean`: the permutations of §4 (`PRelab α π`, admissible below `α`; `Relab π`): Cohen
  nodes go to Cohen nodes, and at a positive stage `γ` the copies over `A` go to the copies over
  `π A` (`PRelab.pred`).
* `Perm/Generic.lean`, `Perm/Spec.lean`: by recursion on the stages the nodes, the legality of the
  entries, the order, word legality and the clique statements are invariant (`PRelab.mem_D_iff`,
  `PRelab.legal_iff`, `PRelab.le_iff`, `PRelab.Cs_iff`, `PRelab.Cle_iff`, `PRelab.Sok_iff`,
  `PRelab.cliqueVal_iff`); hence the automorphism `PRelab.cmap` of `C_β` and the isomorphism
  `PRelab.pmap` of `C_β * S_β'` (the word orders at `H` and `π H`): a word belongs to a filter
  exactly when its image belongs to the image filter (`PRelab.wordAtom_image`,
  `PRelab.condAtom_image`), codes read the same values after translation (`PRelab.codeBits_map`,
  `PRelab.slotBits_map`, `PRelab.filledAtom_image`, `PRelab.roMap_memF`, `PRelab.roMap_eqColorF`),
  and (2) is preserved (`PRelab.forcedOne_iff`, `PRelab.forcedOneRO_map`,
  `PRelab.posRules_map`).
* `Perm/Extend.lean`: extension of a permutation of an initial segment fixing the nodes of a
  downward closed `I` there to one fixing `I` pointwise (`exists_relab_fixing`); prescribed
  pairwise distinct images of countably many nodes of one positive stage outside `I`, when `I`
  contains all copies of its positive-stage nodes (`exists_relab_prescribe`, `exists_relab_fresh`);
  gluing along increasing initial segments (`exists_relab_glue`); a node whose predecessors are
  fixed goes to a copy of itself (`PRelab.pred_eq_of_fix`).

This file adds the commutation with restriction and the forms used in §6.
-/

namespace OCA

open Classical Transport

noncomputable section

variable {α β : WithTop Th} {π : NodeEquiv}

namespace PRelab

/-- The action commutes with restriction to initial segments. -/
theorem cmap_res (h : PRelab α π) (hβ : β ≤ α) {γ : Th} (hγ : (γ : WithTop Th) ≤ β) (p : C β) :
    h.cmap (le_trans hγ hβ) (CT.res hγ p) = CT.res hγ (h.cmap hβ p) :=
  CT.ext_val (Cond.restrict_map π p.val γ)

end PRelab

/-- §6 (limit cuts): admissible permutations `π j` along cuts `ξ j`, each fixing `I` and agreeing
with the later ones on `I ∪ D_{<ξ j}`, glue to an admissible permutation fixing `I` and agreeing
with each `π j` on `I ∪ D_{<ξ j}`. -/
theorem relab_glue_seq {I : Set Node} (hI : DownClosed I) (ξ : ℕ → WithTop Th)
    (π : ℕ → NodeEquiv) (hπ : ∀ j, Relab (π j)) (hπI : ∀ j, ∀ n ∈ I, (π j).toEquiv n = n)
    (hag : ∀ j k, j ≤ k → ∀ n ∈ I ∪ Dlt (ξ j), (π k).toEquiv n = (π j).toEquiv n) :
    ∃ π' : NodeEquiv, Relab π' ∧ (∀ n ∈ I, π'.toEquiv n = n) ∧
      ∀ j, ∀ n ∈ I ∪ Dlt (ξ j), π'.toEquiv n = (π j).toEquiv n := by
  have hcoh : ∀ j k, ∀ n ∈ Dlt (ξ j), n ∈ Dlt (ξ k) → (π j).toEquiv n = (π k).toEquiv n := by
    intro j k n hj hk
    rcases le_total j k with hjk | hkj
    · exact (hag j k hjk _ (Or.inr hj)).symm
    · exact hag k j hkj _ (Or.inr hk)
  obtain ⟨π', hπ', hag', hI'⟩ := exists_relab_glue (lam := ξ) (σs := π)
    (fun j => (hπ j).mono le_top) hcoh hI fun j n hn _ => hπI j n hn
  refine ⟨π', hπ', hI', fun j n hn => ?_⟩
  rcases hn with hn | hn
  · rw [hI' n hn, hπI j n hn]
  · exact hag' j n hn

/-- §6.4: at a positive stage `β`, an admissible permutation fixing `I ∪ D_{<β}` pointwise that sends
countably many nodes of `D(β)` outside `I` to pairwise distinct copies of themselves outside a
given countable set. -/
theorem exists_relab_fresh_fix {β : Th} (hβ : ¬ β.IsZero) {I : Set Node} (hI : DownClosed I)
    (hcopy : ∀ γ j i i', Node.node γ j i ∈ I → Node.node γ j i' ∈ D γ → Node.node γ j i' ∈ I)
    {N : Set Node} (hNc : N.Countable) (hND : N ⊆ D β) (hNI : ∀ n ∈ N, n ∉ I)
    {Z : Set Node} (hZ : Z.Countable) :
    ∃ π : NodeEquiv, Relab π ∧ (∀ n ∈ I ∪ Dlt β, π.toEquiv n = n) ∧
      ∀ n ∈ N, π.toEquiv n ∈ D β ∧ (π.toEquiv n).pred = n.pred ∧ π.toEquiv n ∉ Z := by
  obtain ⟨π, hπ, hlt, hN, hfix⟩ := exists_relab_fresh hβ hI hcopy hNc hND hNI hZ
  refine ⟨π, hπ, fun n hn => ?_, hN⟩
  rcases hn with hn | hn
  · exact hfix n hn
  · exact hlt n (Th.coe_lt_coe.1 (layer_lt_of_mem_Dlt hn))

/-- §4, last paragraph, with the identity below the positive stage `β`: countably many nodes of
`D(β)` outside `I` go to prescribed pairwise distinct copies of themselves by an admissible
permutation fixing `I ∪ D_{<β}` pointwise. -/
theorem exists_relab_prescribe_fix {β : Th} (hβ : ¬ β.IsZero) {I : Set Node} (hI : DownClosed I)
    (hcopy : ∀ γ j i i', Node.node γ j i ∈ I → Node.node γ j i' ∈ D γ → Node.node γ j i' ∈ I)
    {T : Set Node} (hTc : T.Countable) (hT : T ⊆ D β \ I) {f : Node → Node}
    (hf : Set.InjOn f T) (hfT : ∀ t ∈ T, f t ∈ D β ∧ (f t).pred = t.pred) :
    ∃ ρ : NodeEquiv, Relab ρ ∧ (∀ n ∈ I ∪ Dlt β, ρ.toEquiv n = n) ∧
      ∀ t ∈ T, ρ.toEquiv t = f t := by
  obtain ⟨ρ, hρ, hlt, hT', hfix⟩ := exists_relab_prescribe hβ PRelab.refl hI hcopy
    (fun _ _ _ => rfl) hTc (fun t ht => (hT ht).1) (fun t ht => (hT ht).2)
    (fun t ht => (hfT t ht).1)
    (fun t ht => by rw [(hfT t ht).2, NodeEquiv.refl_toEquiv, Equiv.coe_refl, Set.image_id]) hf
  refine ⟨ρ, hρ, fun n hn => ?_, hT'⟩
  rcases hn with hn | hn
  · exact hfix n hn
  · exact hlt n (Th.coe_lt_coe.1 (layer_lt_of_mem_Dlt hn))

end

end OCA
