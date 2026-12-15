import OCA.L2.Defs
import OCA.Forcing.TwoStep

/-!
# `C_α * S_β` as an instance of the two-step framework of `OCA/Forcing/TwoStep.lean`

`legalData α β` (legality `legalRO α β`, the empty word largest) and `pairRep` (the concrete pairs
`Pt α β` represent it).  `CCCin α β` is the chain condition `ICCC` of `legalData α β`.  This gives the
two-step facts used by Lemma 2: countable names have countably many possible members, countably many
values are decided by countable ground sets of words, `ω₁` is preserved.
-/

namespace OCA

noncomputable section

open Classical

set_option linter.unusedSectionVars false

namespace L2

/-- The empty word is the largest word. -/
@[reducible] def wordTop : OrderTop Word where
  top := Word.empty
  le_top := W.le_empty

theorem legalRO_empty (α β : WithTop Th) : legalRO α β Word.empty = ⊤ :=
  eq_top_iff_forall_forces.2 fun p => forces_legalRO_of_mem (Sok_empty β p.val)

/-- The legality data of `C_α * S_β`. -/
def legalData (α β : WithTop Th) : @TwoStep.LegalData (C α) _ Word _ wordTop :=
  @TwoStep.LegalData.mk (C α) _ Word _ wordTop (legalRO α β) (legalRO_empty α β)

/-- The concrete pairs `Pt α β` represent `C_α * S_β`. -/
def pairRep {α β : WithTop Th} (hβα : β ≤ α) :
    @TwoStep.PairRep (C α) _ Word _ wordTop (legalData α β) (Pt α β) _ :=
  @TwoStep.PairRep.mk (C α) _ Word _ wordTop (legalData α β) (Pt α β) _ fstC (fun x => x.val.2)
    (fun x => forces_legalRO_of_mem x.mem.2) (fun _ _ => Iff.rfl)
    (fun p s h => by
      obtain ⟨r, hr, hs⟩ := legalRO_exists hβα h
      exact ⟨Pt.mk' r.val s r.mem hs, hr, rfl⟩)

theorem iccc_of {α β : WithTop Th} (h : CCCin α β) :
    @TwoStep.LegalData.ICCC (C α) _ Word _ wordTop (legalData α β) := h

theorem proj_eq {α β : WithTop Th} (hβα : β ≤ α) (φ : RO (Pt α β)) :
    @TwoStep.PairRep.proj (C α) _ Word _ wordTop (legalData α β) (Pt α β) _ (pairRep hβα) φ =
      projC α β φ := by
  unfold TwoStep.PairRep.proj projC
  congr 1
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.val.2, x.mem.2, (forces_congr_val' rfl).1 hx⟩
  · rintro ⟨s, h, hs⟩
    exact ⟨Pt.mk' p.val s p.mem h, hs, rfl⟩
where
  forces_congr_val' {x y : Pt α β} (h : x.val = y.val) {ψ : RO (Pt α β)} : x ⊩ ψ ↔ y ⊩ ψ := by
    cases x
    cases y
    simp only at h
    subst h
    rfl

end L2

end

end OCA
