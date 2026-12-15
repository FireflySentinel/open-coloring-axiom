import OCA.Completion.Assemble
import OCA.Completion.Succ

/-!
# Lemma 6.1 (completing a restriction)

`Comp.lemma_completion`: in every setting (a length `α`, a downward closed `I ⊆ D_{<α}` containing
all copies of its positive-stage nodes, a countable model `M` and a good sequence with greatest
lower bound `h`), for every cut `λ` and every `p ≤ h^λ` there are `q ≤ p` and a permutation `π`
fixing `J_λ` pointwise such that `q ≤ π h`.

`Comp.completion`: the form used by §7 (the cut `0`).
-/

namespace OCA

namespace Comp

noncomputable section

/-- The questions used by the proof of Lemma 6.1. -/
def allKinds : Set QFam := kinds Succ.kinds

theorem allKinds_countable : allKinds.Countable := kinds_countable Succ.kinds_countable

/-- The successor step (§6.4) for the models closed under `allKinds`. -/
theorem succStep_allKinds : SuccStep allKinds := Succ.succStep (subset_kinds Succ.kinds)

/-- **Lemma 6.1.** -/
theorem lemma_completion (S : Setting allKinds) {ℓ : WithTop Th} (hℓ : S.IsCut ℓ) {p : Cond}
    (hp : Cle S.α p (S.hc ℓ)) :
    ∃ π : NodeEquiv, Relab π ∧ Fixes π (S.J ℓ) ∧ ∃ q, Cle S.α q p ∧ Cle S.α q (S.h.map π) :=
  lem_of_succ succStep_allKinds S ℓ hℓ p hp

/-- **Lemma 6.1** for the cut `0`: `h ≤ p₀` and its restriction `h0 = h^0` to `J`, with
`η = M ∩ ω₁ > ξ₀`; the nodes of `N ⊆ J` are listed in `h0` with height `η`, and below every
`q ≤ h0` there is a condition below `π h` for a permutation `π` fixing `J` pointwise. -/
theorem completion {α : Th} {J : Set Node} (hJ : J ⊆ Dlt α) (hJd : DownClosed J)
    (hJc : ∀ γ j i i', Node.node γ j i ∈ J → Node.node γ j i' ∈ J) {p₀ : Cond}
    (hp₀ : p₀ ∈ Cs α) (ξ₀ : Om1) {N : Set Node} (hN : N.Countable) (hNJ : N ⊆ J) :
    ∃ (h h0 : Cond) (η : Om1), ξ₀ < η ∧ Cle α h p₀ ∧ Cle α h h0 ∧ h0.nodes ⊆ J ∧
      (∀ t ∈ N, ∀ γ : Th, ¬ γ.IsZero → t ∈ D γ → t ∈ (h0 γ).listed ∧ (h0 γ).height = η) ∧
      ∀ q, Cle α q h0 → ∃ π : NodeEquiv, Relab π ∧ (∀ n ∈ J, π.toEquiv n = n) ∧
        ∃ q', Cle α q' q ∧ Cle α q' (h.map π) :=
  completion_of_lemma Succ.kinds_countable (fun S _ hℓ _ hp => lemma_completion S hℓ hp)
    hJ hJd hJc hp₀ ξ₀ hN hNJ

end

end Comp

end OCA
