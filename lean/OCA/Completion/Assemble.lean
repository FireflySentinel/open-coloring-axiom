import OCA.Completion.QuotDense

/-!
# Lemma 6.1: assembly

`E` is the family of the questions used by the successor step (§6.4).  Given the successor step at
the positive stages for the models closed under the questions `kinds E`, Lemma 6.1 holds in every
setting (`lem_of_succ`), and in the form used by §7 (`completion_of_lemma`: the cut `0`, with a
prescribed first condition `p₀`, a lower bound `ξ₀` for `η` and a prescribed countable set `N` of
nodes of `I`).
-/

namespace OCA

namespace Comp

open Classical

noncomputable section

/-- The questions of the model: the structure of `h`, the first kind of witness, and `E`. -/
def kinds (E : Set QFam) : Set QFam := kindsH ∪ {qQuot} ∪ E

theorem kindsH_countable : kindsH.Countable :=
  (((Set.finite_singleton _).insert _).insert _).countable

theorem kinds_countable {E : Set QFam} (hE : E.Countable) : (kinds E).Countable :=
  (kindsH_countable.union (Set.countable_singleton _)).union hE

theorem subset_kinds (E : Set QFam) : E ⊆ kinds E := Set.subset_union_right

theorem qQuot_mem_kinds (E : Set QFam) : qQuot ∈ kinds E := Or.inl (Or.inr rfl)

theorem kindsH_subset (E : Set QFam) : kindsH ⊆ kinds E := fun _ h => Or.inl (Or.inl h)

/-- The successor step at the positive stages (§6.4). -/
def SuccStep (𝒬 : Set QFam) : Prop :=
  ∀ S : Setting 𝒬, S.Shorter → ∀ β : Th, ¬ β.IsZero → S.IsCut β → (β : WithTop Th) < S.α →
    S.StepAt β

/-- **Lemma 6.1** in every setting. -/
theorem lem_of_succ {E : Set QFam} (hsucc : SuccStep (kinds E)) (S : Setting (kinds E)) : S.Lem := by
  refine Setting.lem_of_steps (fun S hS β hβ hβα => ?_) (fun S hS ℓ hℓ hlim hex => ?_) S
  · by_cases h0 : β.IsZero
    · rw [Th.isZero_iff] at h0
      subst h0
      exact S.cohen_step hS (qQuot_mem_kinds E) quotDense hβα
    · exact hsucc S hS β h0 hβ hβα
  · exact S.lim_step hS (qQuot_mem_kinds E) quotDense hℓ hlim hex

/-- **Lemma 6.1** for the cut `0`, in the form used by §7. -/
theorem completion_of_lemma {E : Set QFam} (hE : E.Countable)
    (hlem : ∀ S : Setting (kinds E), S.Lem)
    {α : Th} {J : Set Node} (hJ : J ⊆ Dlt α) (hJd : DownClosed J)
    (hJc : ∀ γ j i i', Node.node γ j i ∈ J → Node.node γ j i' ∈ J) {p₀ : Cond}
    (hp₀ : p₀ ∈ Cs α) (ξ₀ : Om1) {N : Set Node} (hN : N.Countable) (hNJ : N ⊆ J) :
    ∃ (h h0 : Cond) (η : Om1), ξ₀ < η ∧ Cle α h p₀ ∧ Cle α h h0 ∧ h0.nodes ⊆ J ∧
      (∀ t ∈ N, ∀ γ : Th, ¬ γ.IsZero → t ∈ D γ → t ∈ (h0 γ).listed ∧ (h0 γ).height = η) ∧
      ∀ q, Cle α q h0 → ∃ π : NodeEquiv, Relab π ∧ (∀ n ∈ J, π.toEquiv n = n) ∧
        ∃ q', Cle α q' q ∧ Cle α q' (h.map π) := by
  have hP : ({Obj.lay (α : WithTop Th), Obj.nset J, Obj.cond p₀, Obj.om ξ₀} ∪
      Obj.node '' N : Set Obj).Countable :=
    (Set.Finite.countable (by simp)).union (hN.image _)
  obtain ⟨M, hPM⟩ := CModel.exists (kinds_countable hE) hP
  have hp₀M : p₀ ∈ M.conds := hPM (Or.inl (by simp))
  obtain ⟨g, hg, hg0⟩ := GoodSeq.exists M (kinds_countable hE) hp₀ hp₀M
  let S : Setting (kinds E) :=
    { α := α, I := J, I_sub := hJ, I_down := hJd, I_copy := fun γ j i i' h _ => hJc γ j i i' h
      M := M, α_mem := hPM (Or.inl (by simp)), I_mem := hPM (Or.inl (by simp)), g := g
      good := hg, kinds := kindsH_subset E }
  have hJ0 : S.J ((Th.zero : Th) : WithTop Th) = J := by
    show J ∪ Dlt _ = J
    rw [Dlt_zero, Set.union_empty]
  refine ⟨S.h, S.hc ((Th.zero : Th) : WithTop Th), S.η, ?_, ?_, S.h_le_hc S.zero_cut.1, ?_, ?_, ?_⟩
  · have h1 : ξ₀ ∈ S.M.om := hPM (Or.inl (by simp))
    rw [S.om_eq] at h1
    exact h1
  · have h1 := S.h_le 0
    rw [show S.g 0 = p₀ from hg0] at h1
    exact h1
  · rw [← hJ0]
    exact S.hc_nodes _
  · intro t ht γ h0 htD
    have htM : t ∈ S.M.nod := hPM (Or.inr ⟨t, ht, rfl⟩)
    have hγα : (γ : WithTop Th) < S.α := (mem_Dlt_iff htD).1 (hJ (hNJ ht))
    have hγM : γ ∈ S.M.lay := by
      have := S.M.layer_mem htM
      rwa [layer_of_mem_D htD] at this
    obtain ⟨h1, h2, -⟩ := S.h_pos h0 hγα hγM
    refine ⟨?_, by rw [S.hc_height, h2]⟩
    rw [S.hc_listed, h1, hJ0]
    exact ⟨⟨htM, htD⟩, hNJ ht⟩
  · intro q hq
    obtain ⟨π, hπ, hπJ, q', h1, h2⟩ := hlem S _ S.zero_cut q hq
    rw [hJ0] at hπJ
    exact ⟨π, hπ, hπJ, q', h1, h2⟩

end

end Comp

end OCA
