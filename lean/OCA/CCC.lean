import OCA.CCC.Succ
import OCA.CCC.Cover

/-!
# Proposition 4.2 and (5)

Proposition 4.2: for every `α ≤ θ`, `C_α` forces that `S_α` is ccc (`prop_ccc`).  Working in
`V[H_α]`, the statement `CCCin α β` (`S_β` is ccc) is proved for all `β ≤ α` by induction on the
stages (`L2.ccc_all`): stage `0` (`L2.CCCin_zero`), the Cohen stage (`L2.CCCin_one`), limits by the
finite support argument (`L2.CCCin_limit`), and the successor of a positive stage (`L2.CCCin_succ`).

(5) is `cover_five` (`OCA/CCC/Cover.lean`); `L2.clique_U`: the generic sets `U_t` are cliques.
The two-step facts for `C_α * S_β` (the instance `L2.legalData`, `L2.pairRep` of
`OCA/Forcing/TwoStep.lean`, `L2.iccc_of`) are in `OCA/CCC/TwoStepInst.lean`.
-/

namespace OCA

noncomputable section

open Classical

namespace L2

/-- The induction on the stages. -/
theorem ccc_th (α : WithTop Th) : ∀ η : Th, (η : WithTop Th) ≤ α → CCCin α η := by
  intro η
  induction η using WellFoundedLT.induction with
  | ind η ih =>
    intro hηα
    rcases I.Th_cases η with h0 | ⟨ρ, hρ⟩ | hlim
    · rw [h0] at hηα ⊢
      exact CCCin_zero α hηα
    · rw [hρ] at hηα ⊢
      by_cases hρ0 : ρ.IsZero
      · have e : ρ = Th.zero := hρ0
        rw [e] at hηα ⊢
        exact CCCin_one hηα
      · have hlt : ρ < η := hρ ▸ I.Th_lt_succ ρ
        exact CCCin_succ hρ0 hηα (ih ρ hlt ((Th.coe_le_coe'.2 (I.Th_lt_succ ρ).le).trans hηα))
    · have hlim' : ∀ ρ : Th, (ρ : WithTop Th) < η → (ρ.succ : WithTop Th) < η := fun ρ hρ =>
        Th.coe_lt_coe'.2 (I.Th_succ_lt_of_limit hlim (Th.coe_lt_coe'.1 hρ))
      have h0 : Th.zero < η := by
        rw [← Th.rank_lt_rank, Th.rank_zero]
        exact hlim.pos
      exact CCCin_limit hηα (hlim' _ (Th.coe_lt_coe'.2 h0)) hlim' fun η' h =>
        ih η' (Th.coe_lt_coe'.1 h) (h.le.trans hηα)

/-- In `V[H_α]`, `S_β` is ccc for every `β ≤ α`. -/
theorem ccc_all (α : WithTop Th) : ∀ β : WithTop Th, β ≤ α → CCCin α β := by
  intro β hβ
  cases β with
  | top =>
    exact CCCin_limit hβ (WithTop.coe_lt_top _) (fun _ _ => WithTop.coe_lt_top _)
      fun η _ => ccc_th α η ((WithTop.coe_lt_top η).le.trans hβ)
  | coe η => exact ccc_th α η hβ

/-- The generic sets `U_t` are cliques: two distinct indices in the letter of a condition of
`ℙ = C_θ * S_θ` at a node of a positive stage are forced to carry `G`-adjacent points. -/
theorem clique_U {κ : Th} (hκ : ¬ κ.IsZero) {t : Node} (ht : t ∈ D κ) {ξ ξ' : Om1} (hne : ξ ≠ ξ')
    (x : PP) (hξ : ξ ∈ x.val.2.fin t) (hξ' : ξ' ∈ x.val.2.fin t) :
    x ⊩ (adjF (slotBits κ t ξ : Bits PP) (slotBits κ t ξ')).val := by
  have hlay : t.layer = κ := I.layer_of_mem_spec_nodes ht
  have hκtop : (κ : WithTop Th) ≤ ⊤ := le_top
  have hκs : κ < κ.succ := I.Th_lt_succ κ
  set a : Word := x.val.2.below κ.succ with ha
  have hfa : a.fin t = x.val.2.fin t := by
    rw [ha, W.below_fin, ite_eq_left (hlay ▸ hκs)]
  have hleg : fstC (cutW (α := ⊤) hκtop x) ⊩ legalRO ⊤ (κ.succ : WithTop Th) a :=
    forces_legalRO_of_mem (Sok_below x.mem.2 le_top)
  have hz : (cutW (α := ⊤) hκtop x).val.2 ≤ a.below κ := by
    show x.val.2.below κ ≤ a.below κ
    rw [ha, W.below_below _ hκs.le]
  have hcl := forces_clqF_of_legal hκ le_top hz hleg
  have h1 := clqF_adj hcl hlay (by rw [hfa]; exact hξ) (by rw [hfa]; exact hξ') hne
  have hP := isProj_cutW (α := ⊤) (β := ⊤) le_rfl (zero_lt_of_pos hκ) hκtop
  have h2 : x ⊩ pull hP (adjF (slotBits κ t ξ : Bits (Pt ⊤ κ)) (slotBits κ t ξ')).val :=
    (forces_pull hP).2 h1
  rw [← val_preF hP, preF_adjF, preBits_cutW_slotBits hκtop hκ (WithTop.coe_lt_top κ) le_rfl,
    preBits_cutW_slotBits hκtop hκ (WithTop.coe_lt_top κ) le_rfl] at h2
  exact h2

end L2

/-- Proposition 4.2: for every `α ≤ θ`, `C_α` forces that `S_α` is ccc, i.e. in `V[H_α]` every
antichain of `S_α` is countable. -/
theorem prop_ccc (α : WithTop Th) : CCCin α α := L2.ccc_all α α le_rfl

/-- Proposition 4.2 in explicit form. -/
theorem prop_ccc' (α : WithTop Th) (A : SName Word (C α)) :
    SName.subset A (legalRO α α) ⊓
      (⨅ (v : Word) (w : Word) (_ : v ≠ w), (A v ⊓ A w ⇨ (compatRO α α v w)ᶜ)) ≤
      SName.countable A :=
  prop_ccc α A

end

end OCA
