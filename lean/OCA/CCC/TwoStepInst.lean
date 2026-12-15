import OCA.CCC.Defs
import OCA.Forcing.TwoStep

/-!
# `C_α * S_β` as an instance of the two-step framework of `OCA/Forcing/TwoStep.lean`

`legalData α β` (legality `legalRO α β`, the empty word largest) and `pairRep` (the concrete pairs
`Pt α β` represent it).  `CCCin α β` is the chain condition `ICCC` of `legalData α β`.  This gives the
two-step facts used for Proposition 4.2 and the final model: countable names have countably many
possible members, countably many values are decided by countable ground sets of words, `ω₁` is
preserved, real names have countable codes.
-/

namespace OCA

noncomputable section

open Classical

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
    exact ⟨x.val.2, x.mem.2, (forces_congr_val rfl).1 hx⟩
  · rintro ⟨s, h, hs⟩
    exact ⟨Pt.mk' p.val s p.mem h, hs, rfl⟩

/-! ## Two-step facts in the form used by Proposition 4.2 -/

/-- `S_γ` ccc in `V[H_α]`: a countable set in `V[H_α][G_γ]` has countably many possible members in
`V[H_α]`. -/
theorem cover {α : WithTop Th} {γ : Th} (hγα : (γ : WithTop Th) ≤ α) (h : CCCin α γ) {X : Type}
    [Nonempty X] (B : SName X (Pt α γ)) (q : C α) (hq : embC α γ q ⊩ SName.countable B) :
    q ⊩ SName.countable (fun x => projC α γ (B x)) := by
  let := wordTop
  have h1 := (pairRep (α := α) (β := γ) hγα).countable_proj (I.countablyClosed_C α) (iccc_of h) B
    q (fun z hz _ => hq.mono (le_embC.2 (Cle.of_le hz)))
  simp only [proj_eq hγα] at h1
  exact h1

/-- `S_γ` ccc in `V[H_α]` and `C_α` countably closed: countably many values of `C_α * S_γ` are,
below some `(q', ∅)`, given by countable ground sets of `S_γ` words. -/
theorem codes {α : WithTop Th} {γ : Th} (hγα : (γ : WithTop Th) ≤ α) (h : CCCin α γ)
    (φ : ℕ → RO (Pt α γ)) (q : C α) :
    ∃ q' ≤ q, ∃ W : ℕ → Set Word, (∀ n, (W n).Countable ∧ ∀ w ∈ W n, w.Fin ∧ w.supp ⊆ Dlt γ) ∧
      ∀ n, embC α γ q' ⊩ (φ n ⇨ (BForm.meets (⋃ w ∈ W n, wordAtom w : Set (Pt α γ))).val) ⊓
        ((BForm.meets (⋃ w ∈ W n, wordAtom w : Set (Pt α γ))).val ⇨ φ n) := by
  let := wordTop
  obtain ⟨p', hp', U, hU, hφ⟩ := (pairRep (α := α) (β := γ) hγα).exists_decide_code
    (I.countablyClosed_C α) (iccc_of h) φ q ⊤
  refine ⟨p', hp', U, fun n => ⟨(hU n).1, fun w hw => ?_⟩, fun n => ?_⟩
  · obtain ⟨r, -, hr⟩ := legalRO_exists hγα ((hU n).2 w hw).1
    exact ⟨Sok.Fin hr, Sok.supp hr⟩
  · exact hφ n (embC α γ p') le_rfl le_top

end L2

end

end OCA
