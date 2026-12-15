import OCA.Construction.Perm.Spec
import OCA.Sec6.Codes

/-!
# PROOF.md §3 (置换), as used in §6: admissible permutations preserve the forcing statements of
Lemma 7

`π` admissible (`Relab π`) acts on `C_γ * S_γ` (`OCA.PRelab.ctx`, `OCA.Ctx.ptMap`); the statements
`q ⊩_{C_γ} (1_{S_γ} ⊩ y ∉ F)` and `q ⊩_{C_γ} (1_{S_γ} ⊩ y ∈ X(τ))` are carried to the same
statements for `π q`, `π y`, `π F`, `π τ`.
-/

namespace OCA

open Classical Transport

noncomputable section

namespace Sec6

variable {γ : Th} {π : NodeEquiv}

theorem forcedOne_memF_compl_map (hπ : Relab π) (y : PCode) (q : Cond) (F : CCode)
    (h : q ∈ forcedOne spec γ (memF wordAtom F (fun _ => codeBits y)).valᶜ) :
    q.map π ∈ forcedOne spec γ (memF wordAtom (F.map π) (fun _ => codeBits (y.map π))).valᶜ := by
  have c : Ctx spec (cliqueVal spec) π (γ : WithTop Th) (γ : WithTop Th) :=
    hπ.ctx le_top le_top
  have key : roMap c.ptMap (memF wordAtom F (fun _ => (codeBits y : Bits (PG spec γ)))).valᶜ =
      (memF wordAtom (F.map π) (fun _ => (codeBits (y.map π) : Bits (PG spec γ)))).valᶜ := by
    rw [roMap_compl, c.roMap_memF]
    have hb : (fun i => mapBits c.ptMap ((fun _ : ℕ => (codeBits y : Bits (PG spec γ))) i)) =
        fun _ => (codeBits (y.map π) : Bits (PG spec γ)) :=
      funext fun _ => c.codeBits_map y
    rw [hb]
  rw [← key]
  exact (c.forcedOne_map _ q).2 h

theorem forcedOne_inXRO_map (hπ : Relab π) (τ : TypeData) (y : PCode) (q : Cond)
    (h : q ∈ forcedOne spec γ (inXRO spec γ τ (codeBits y))) :
    q.map π ∈ forcedOne spec γ (inXRO spec γ (τ.map π) (codeBits (y.map π))) := by
  have c : Ctx spec (cliqueVal spec) π (γ : WithTop Th) (γ : WithTop Th) :=
    hπ.ctx le_top le_top
  have key : roMap c.ptMap (inXRO spec γ τ (codeBits y)) =
      inXRO spec γ (τ.map π) (codeBits (y.map π)) := by
    rw [c.inXRO_map, c.codeBits_map]
  rw [← key]
  exact (c.forcedOne_map _ q).2 h

end Sec6

end

end OCA
