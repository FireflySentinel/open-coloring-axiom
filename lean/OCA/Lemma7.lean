import OCA.Construction.API
import OCA.Sec6.StepR
import OCA.Lemma2

/-!
# Lemma 7 (PROOF.md §6): selection property from uncountable chromatic number of old vertices
-/

namespace OCA

noncomputable section

/-- Unary color codes supported by a set of nodes. -/
def UnaryOn (I : Set Node) (E : CCode) : Prop :=
  (∃ i, E.dim = {i}) ∧ E.Ctbl ∧ (∀ w ∈ E.words, w.Fin) ∧ E.nodes ⊆ I

/-- A ground table supported by `I` whose conditions lie in `C_γ`. -/
def TableOn (γ : Th) (I : Set Node) (𝒴 : Set (Cond × Word × PCode)) : Prop :=
  ∀ x ∈ 𝒴, x.1 ∈ Cs γ ∧ x.1.Small ∧ x.1.nodes ⊆ I ∧ x.2.1.Fin ∧ x.2.1.supp ⊆ I ∧
    x.2.2.Ctbl ∧ (∀ w ∈ x.2.2.words, w.Fin) ∧ x.2.2.nodes ⊆ I

/-- Formula (14): `C_γ ⊩ (1_{S[I]} ⊩ X(𝒴)` cannot be countably colored`)`.  Below every pair
`(p, s)` with `s ∈ S[I]` and for every sequence of unary color codes supported by `I` there is a
stronger pair, below some entry `(p₀, s₀, y)` of the table, forcing that `y` avoids all of them. -/
def Cond14 (γ : Th) (I : Set Node) (𝒴 : Set (Cond × Word × PCode)) : Prop :=
  ∀ p ∈ Cs γ, ∀ s : Word, s.supp ⊆ I → p ∈ Sok γ s →
  ∀ E : ℕ → CCode, (∀ j, UnaryOn I (E j)) →
    ∃ (p' : Cond) (s' : Word) (x : Cond × Word × PCode)
      (h : (p', s') ∈ PSet spec (cliqueVal spec) γ γ),
      Cle γ p' p ∧ s' ≤ s ∧ s'.supp ⊆ I ∧ x ∈ 𝒴 ∧ Cle γ p' x.1 ∧ s' ≤ x.2.1 ∧
      (⟨(p', s'), h⟩ : PG spec γ) ⊩ ⨅ j, (memF wordAtom (E j) (fun _ => codeBits x.2.2)).valᶜ

/-- Lemma 7. -/
theorem lemma7 {γ : Th} {I : Set Node} (hI : I ⊆ Dlt γ) (hId : DownClosed I)
    (hIc : Cardinal.mk I ≤ μc) {𝒴 : Set (Cond × Word × PCode)} (h𝒴 : TableOn γ I 𝒴)
    (h𝒴c : Cardinal.mk 𝒴 ≤ μc) (h14 : Cond14 γ I 𝒴) (e : Mu → Node)
    (he : Function.Injective e) (heI : Set.range e = I) :
    Cond4 spec γ ⟨e, 𝒴⟩ := by
  have h2 : CCCin (γ : WithTop Th) (γ : WithTop Th) := fun A => lemma2_ccc (γ : WithTop Th) A
  exact Sec6.cond4_of_stepR (𝒬 := Sec5.kinds5 ∪ {Sec6.qQuotS})
    (Sec5.kinds5_countable.union (Set.countable_singleton _)) Set.subset_union_left
    (Or.inr rfl) hI hId hIc heI
    (fun x hx => ⟨(h𝒴 x hx).2.1, (h𝒴 x hx).2.2.1, (h𝒴 x hx).2.2.2.2.1, (h𝒴 x hx).2.2.2.2.2.1,
      (h𝒴 x hx).2.2.2.2.2.2.1, (h𝒴 x hx).2.2.2.2.2.2.2⟩)
    h2 h14 (Sec6.stepR_of h2)

end

end OCA
