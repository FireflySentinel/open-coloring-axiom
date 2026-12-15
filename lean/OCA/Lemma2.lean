import OCA.L2.Clique

/-!
# Lemma 2 (PROOF.md §3): `S_α` is ccc in `V[H_α]`; the parents get uncountable cliques

Plan of the formal proof.

* `CCCin α β`: in `V[H_α]` every antichain of `S_β` is countable (`lemma2_ccc α` is `CCCin α α`).
  It is proved for all `β ≤ α` by induction on `β`:
  - at a limit `β` (and at the layers that add no `S`-coordinates) by a Δ-system on layer supports
    and the induction hypothesis for an initial segment (`prefix` argument);
  - at the Cohen layer by a Δ-system on Cohen supports;
  - at an `R` layer `ρ = γ+1` by the argument of PROOF.md: pass to `C_α * S_γ`, Δ-systems on factor
    supports and on slot sets, fix the pattern and the crossing coordinates, the residual tuples
    are independent, their closure has a ground code (`S_γ` ccc in `V[H_α]` and countable
    closure), the `T`-layer side item for this code bounds the slots, contradiction.
* Transfers of Boolean values between the various two-step preorders are done with projections
  (`L2.IsProj`, `L2.pull`, `L2.preF`).
-/

namespace OCA

noncomputable section

open Classical

set_option linter.unusedSectionVars false

namespace L2

/-- The induction on the layers. -/
theorem ccc_th (α : WithTop Th) : ∀ η : Th, (η : WithTop Th) ≤ α → CCCin α η := by
  intro η
  induction η using WellFoundedLT.induction with
  | ind η ih =>
    intro hηα
    rcases Th.cases η with rfl | ⟨ρ, rfl⟩ | hT
    · exact CCCin_zero α hηα
    · rcases Th.cases ρ with rfl | ⟨γ, rfl⟩ | hTρ
      · exact CCCin_one hηα
      · by_cases hγ : γ.IsT
        · have hlt : γ < γ.succ.succ := (Th.lt_succ γ).trans (Th.lt_succ _)
          exact CCCin_R hγ hηα (ih γ hlt ((Th.coe_le_coe.2 hlt.le).trans hηα))
        · have hR : ¬ γ.succ.IsR := fun ⟨γ', hγ', h⟩ => hγ (Th.succ_injective h ▸ hγ')
          exact CCCin_copy (Th.succ_ne_zero γ) hR
            (ih γ.succ (Th.lt_succ _) ((Th.coe_le_coe.2 (Th.lt_succ _).le).trans hηα))
      · exact CCCin_copy (Th.ne_zero_of_isT hTρ) (Th.not_isR_of_isT hTρ)
          (ih ρ (Th.lt_succ _) ((Th.coe_le_coe.2 (Th.lt_succ _).le).trans hηα))
    · have hlim : ∀ ρ : Th, (ρ : WithTop Th) < η → (ρ.succ : WithTop Th) < η := by
        intro ρ hρ
        refine Th.coe_lt_coe.2 (Th.rank_lt_rank.1 ?_)
        rw [Th.rank_succ]
        exact Order.IsSuccLimit.succ_lt hT (Th.rank_lt_rank.2 (Th.coe_lt_coe.1 hρ))
      have h0 : (Th.zero : WithTop Th) < η :=
        Th.coe_lt_coe.2 (lt_of_le_of_ne (Th.zero_le η) (Ne.symm (Th.ne_zero_of_isT hT)))
      exact CCCin_limit hηα (hlim _ h0) hlim fun η' h =>
        ih η' (Th.coe_lt_coe.1 h) (h.le.trans hηα)

theorem ccc_all (α : WithTop Th) : ∀ β : WithTop Th, β ≤ α → CCCin α β := by
  intro β hβ
  cases β with
  | top =>
    exact CCCin_limit hβ (WithTop.coe_lt_top _) (fun _ _ => WithTop.coe_lt_top _)
      fun η _ => ccc_th α η ((WithTop.coe_lt_top η).le.trans hβ)
  | coe η => exact ccc_th α η hβ

end L2

/-- Lemma 2, first part: in `V[H_α]` every antichain of `S_α` is countable. -/
theorem lemma2_ccc (α : WithTop Th) (A : SName Word (C α)) :
    SName.subset A (legalRO α α) ⊓
      (⨅ (v : Word) (w : Word) (_ : v ≠ w), (A v ⊓ A w ⇨ (compatRO α α v w)ᶜ)) ≤
      SName.countable A :=
  L2.ccc_all α α le_rfl A

/-- Lemma 2, second part: after the `R` layer, `X_t` gets an uncountable clique, formed by the
points filled in the slots of a generic clique of a child of `t`, and this persists to the end. -/
theorem lemma2_clique {γ : Th} (hγ : γ.IsT) {t r : Node} (ht : t ∈ D γ) (hr : r ∈ D γ.succ)
    (hrt : r.par = t) :
    (⨆ n, ⨅ β : Om1, ⨆ (ξ : Om1) (_ : β < ξ), genClique r n ξ) = ⊤ ∧
    (∀ n ξ, genClique r n ξ ≤ inXtGen ⊤ ⊤ t (slotBits γ t ξ)) ∧
    ∀ n ξ ξ', ξ ≠ ξ' →
      genClique r n ξ ⊓ genClique r n ξ' ≤ (adjF (slotBits γ t ξ) (slotBits γ t ξ')).val := by
  subst hrt
  have hrl : r.layer = γ.succ := layer_of_mem_spec_nodes hr
  exact ⟨L2.genClique_unbounded hγ hr (L2.ccc_all ⊤ ⊤ le_rfl),
    fun n ξ => L2.genClique_mem hγ hrl n ξ, fun n ξ ξ' hne => L2.genClique_adj hγ hrl n hne⟩

end

end OCA
