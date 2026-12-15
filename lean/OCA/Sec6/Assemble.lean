import OCA.Sec6.Main
import OCA.Sec6.StepsEasy
import OCA.Sec6.Start
import OCA.Sec6.StepsCL

/-!
# PROOF.md §6, Lemma 7: assembling the steps

`lemma7_of_steps`: (14) gives (4), from the steps of (15) at the Cohen layer, at the `R` layers and
at the limit cuts (the trivial and `T` layers are `OCA.Sec6.Setting.succ15_triv`,
`OCA.Sec6.Setting.succ15_T`, the beginning is `OCA.Sec6.start_of`).
-/

namespace OCA

open Classical Cardinal

noncomputable section

namespace Sec6

open Sec5

/-- The step of (15) at the Cohen layer, in every setting of length `γ` with base set `I`. -/
def StepCAt (𝒬 : Set QFam) (γ : Th) (I : Set Node) : Prop :=
  ∀ S : Sec5.Setting 𝒬, S.α = γ → S.I = I → ∀ x : PCode, x.nodes ⊆ I →
    S.IsCut (Th.zero : WithTop Th) → (Th.zero : WithTop Th) < S.α →
    Setting.Succ15At S γ x Th.zero

/-- The step of (15) at the `R` layers. -/
def StepRAt (𝒬 : Set QFam) (γ : Th) (I : Set Node) : Prop :=
  ∀ S : Sec5.Setting 𝒬, S.α = γ → S.I = I → ∀ x : PCode, x.nodes ⊆ I →
    ∀ β : Th, β.IsR → S.IsCut β → (β : WithTop Th) < S.α → Setting.Succ15At S γ x β

/-- The limit step of (15). -/
def StepLAt (𝒬 : Set QFam) (γ : Th) (I : Set Node) : Prop :=
  ∀ S : Sec5.Setting 𝒬, S.α = γ → S.I = I → ∀ x : PCode, x.nodes ⊆ I →
    ∀ ℓ, S.IsCut ℓ → S.IsLimCut ℓ → Setting.Lim15At S γ x ℓ

theorem succ15_all {𝒬 : Set QFam} {γ : Th} {I : Set Node} (hC : StepCAt 𝒬 γ I)
    (hR : StepRAt 𝒬 γ I) (S : Sec5.Setting 𝒬) (hSα : S.α = γ) (hSI : S.I = I) (x : PCode)
    (hx : x.nodes ⊆ I) (β : Th) (hβ : S.IsCut β) (hβα : (β : WithTop Th) < S.α) :
    Setting.Succ15At S γ x β := by
  by_cases hT : β.IsT
  · exact Setting.succ15_T hT
  by_cases hRβ : β.IsR
  · exact hR S hSα hSI x hx β hRβ hβ hβα
  by_cases hZ : β = Th.zero
  · subst hZ
    exact hC S hSα hSI x hx hβ hβα
  · exact Setting.succ15_triv hT hRβ hZ

/-- Lemma 7 from the steps of (15) at the Cohen layer, the `R` layers and the limit cuts. -/
theorem cond4_of_sel14 {γ : Th} {I : Set Node} {τ : TypeData} {𝒬 : Set QFam}
    (h𝒬 : 𝒬.Countable) (h5 : kinds5 ⊆ 𝒬)
    (hI : I ⊆ Dlt γ) (hId : DownClosed I) (hIc : #I ≤ μc) (hτe : Set.range τ.e = I)
    (hτtab : ∀ x ∈ τ.tab, x.1.Small ∧ x.1.nodes ⊆ I ∧ x.2.1.supp ⊆ I ∧ x.2.2.Ctbl ∧
      (∀ w ∈ x.2.2.words, w.Fin) ∧ x.2.2.nodes ⊆ I)
    (h2 : CCCin (γ : WithTop Th) (γ : WithTop Th))
    (h14 : Sel14 γ I τ) (hC : StepCAt 𝒬 γ I) (hR : StepRAt 𝒬 γ I) (hL : StepLAt 𝒬 γ I) :
    Cond4 spec γ τ := by
  refine cond4_of_steps h𝒬 h5 hI hId hIc hτe
    (fun x hx => ⟨(hτtab x hx).1, (hτtab x hx).2.1, (hτtab x hx).2.2.1, (hτtab x hx).2.2.2.2.2⟩)
    ?_ (succ15_all hC hR) hL
  intro q hq E hE
  obtain ⟨q', hq', y, hyc, hyw, hyI, hf⟩ := start_of h2 hI hId
    (fun x hx => ⟨(hτtab x hx).2.2.2.1, (hτtab x hx).2.2.2.2.1, (hτtab x hx).2.2.2.2.2⟩) h14
    q hq E (fun j => ⟨(hE j).1.1, (hE j).1.2.1, (hE j).1.2.2, (hE j).2⟩)
  obtain ⟨h0, hf0⟩ := hf
  refine ⟨q', hq', y, hyc, hyw, hyI, ⟨h0, (forces_inf.1 hf0).1⟩, fun j => ⟨h0, ?_⟩⟩
  exact forces_iInf.1 (forces_inf.1 hf0).2 j

theorem stepC_of {𝒬 : Set QFam} (hQ : qQuotS ∈ 𝒬) {γ : Th} {I : Set Node}
    (h2 : CCCin (γ : WithTop Th) (γ : WithTop Th)) : StepCAt 𝒬 γ I :=
  fun S hSα hSI x hx _ hβα => Setting.succ15_C hQ hSα h2 (hSI ▸ hx) hβα

theorem stepL_of {𝒬 : Set QFam} (hQ : qQuotS ∈ 𝒬) {γ : Th} {I : Set Node}
    (h2 : CCCin (γ : WithTop Th) (γ : WithTop Th)) : StepLAt 𝒬 γ I :=
  fun S hSα hSI x hx _ hℓ hlim => Setting.lim15 hQ hSα h2 (hSI ▸ hx) hℓ hlim

/-- Lemma 7 from the step of (15) at the `R` layers (with the witness question `qQuotS`). -/
theorem cond4_of_stepR {γ : Th} {I : Set Node} {τ : TypeData} {𝒬 : Set QFam}
    (h𝒬 : 𝒬.Countable) (h5 : kinds5 ⊆ 𝒬) (hQ : qQuotS ∈ 𝒬)
    (hI : I ⊆ Dlt γ) (hId : DownClosed I) (hIc : #I ≤ μc) (hτe : Set.range τ.e = I)
    (hτtab : ∀ x ∈ τ.tab, x.1.Small ∧ x.1.nodes ⊆ I ∧ x.2.1.supp ⊆ I ∧ x.2.2.Ctbl ∧
      (∀ w ∈ x.2.2.words, w.Fin) ∧ x.2.2.nodes ⊆ I)
    (h2 : CCCin (γ : WithTop Th) (γ : WithTop Th))
    (h14 : Sel14 γ I τ) (hR : StepRAt 𝒬 γ I) : Cond4 spec γ τ :=
  cond4_of_sel14 h𝒬 h5 hI hId hIc hτe hτtab h2 h14 (stepC_of hQ h2) hR (stepL_of hQ h2)

end Sec6

end

end OCA
