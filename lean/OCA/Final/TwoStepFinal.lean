import OCA.Final.System
import OCA.Lemma2
import OCA.L2.TwoStepInst
import OCA.Codes.Eval

/-!
# Inputs from the two-step forcing lemmas, in the form used by the final model

`ℙ = C_θ * S_θ` is an instance of the two-step framework of `OCA/Forcing/TwoStep.lean`
(`L2.legalData ⊤ ⊤`, `L2.pairRep`): `C_θ` is countably closed (`countablyClosed_C`) and `S_θ` is ccc
in `V[H]` (`L2.ccc_all`, Lemma 2).  Hence `ω₁` is preserved (`L2.omega1`) and real names have
countable codes (`TwoStep.PairRep.exists_code_bits`).
-/

namespace OCA

noncomputable section

/-- `ω₁` is preserved: below `b`, an unbounded subset `Q` of `ω₁` has no injective map to `ω`
(Boolean values `v ξ n = ⟦g(ξ) = n⟧`). -/
theorem omega1_Q (Q : Om1 → RO PP) (v : Om1 → ℕ → RO PP) {b : RO PP} (hb : b ≠ ⊥)
    (hunb : b ≤ ⨅ β : Om1, ⨆ (ξ : Om1) (_ : β < ξ), Q ξ) (htot : ∀ ξ, b ⊓ Q ξ ≤ ⨆ n, v ξ n)
    (hinj : ∀ n ξ ξ', ξ ≠ ξ' → v ξ n ⊓ v ξ' n ⊓ b = ⊥) : False := by
  classical
  let ξ₀ : Om1 := Om1.zero
  let Y : ℕ → RO PP := fun n => (b ⊓ ⨆ ξ', v ξ' n)ᶜ
  let val : ℕ → Om1 → RO PP := fun n ξ => (b ⊓ v ξ n) ⊔ (if ξ = ξ₀ then Y n else ⊥)
  have hdisj : ∀ n ξ ξ', ξ ≠ ξ' → val n ξ ⊓ val n ξ' = ⊥ := by
    intro n ξ ξ' hξξ
    apply le_bot_iff.mp
    apply ro_le_of_forall
    intro d hd
    exfalso
    obtain ⟨e, he, h1 | h1⟩ := le_sup_dense (le_trans hd inf_le_left) d le_rfl
    · obtain ⟨f, hf, h2 | h2⟩ := le_sup_dense (le_trans hd inf_le_right) e he
      · have : f.1 ≤ v ξ n ⊓ v ξ' n ⊓ b :=
          le_inf (le_inf (le_trans (PO.le_def.mp hf) (le_trans h1 inf_le_right))
            (le_trans h2 inf_le_right)) (le_trans h2 inf_le_left)
        rw [hinj n ξ ξ' hξξ] at this
        exact f.2 (le_bot_iff.mp this)
      · by_cases hξ' : ξ' = ξ₀
        · rw [if_pos hξ'] at h2
          have h3 : f.1 ≤ b ⊓ ⨆ ξ', v ξ' n := le_trans (PO.le_def.mp hf)
            (le_trans h1 (le_inf inf_le_left (le_trans inf_le_right (le_iSup (fun ξ' => v ξ' n) ξ))))
          exact f.2 (le_bot_iff.mp (le_trans (le_inf h3 h2) inf_compl_eq_bot.le))
        · rw [if_neg hξ'] at h2
          exact f.2 (le_bot_iff.mp h2)
    · obtain ⟨f, hf, h2 | h2⟩ := le_sup_dense (le_trans hd inf_le_right) e he
      · by_cases hξ : ξ = ξ₀
        · rw [if_pos hξ] at h1
          have h3 : f.1 ≤ b ⊓ ⨆ ξ', v ξ' n :=
            le_trans h2 (le_inf inf_le_left (le_trans inf_le_right (le_iSup (fun ξ' => v ξ' n) ξ')))
          exact f.2 (le_bot_iff.mp (le_trans (le_inf h3 (le_trans (PO.le_def.mp hf) h1))
            inf_compl_eq_bot.le))
        · rw [if_neg hξ] at h1
          exact f.2 (le_bot_iff.mp (le_trans (PO.le_def.mp hf) h1))
      · by_cases hξ : ξ = ξ₀
        · have hξ' : ξ' ≠ ξ₀ := fun h' => hξξ (hξ.trans h'.symm)
          rw [if_neg hξ'] at h2
          exact f.2 (le_bot_iff.mp h2)
        · rw [if_neg hξ] at h1
          exact f.2 (le_bot_iff.mp (le_trans (PO.le_def.mp hf) h1))
  have hcover : ∀ n, ⨆ ξ, val n ξ = ⊤ := by
    intro n
    apply eq_top_iff.mpr
    calc (⊤ : RO PP) = (b ⊓ ⨆ ξ', v ξ' n) ⊔ Y n := sup_compl_eq_top.symm
      _ ≤ ⨆ ξ, val n ξ := by
        refine sup_le ?_ ?_
        · rw [inf_iSup_eq]
          exact iSup_mono fun ξ => le_sup_left
        · exact le_trans (by simp [val]) (le_iSup (fun ξ => val n ξ) ξ₀)
  let f : ℕ → EName Om1 PP := fun n => ⟨val n, hdisj n, hcover n⟩
  have hcount : b ≤ SName.countable Q := by
    refine le_trans ?_ (SName.countBody_le_countable Q f)
    refine le_iInf fun ξ => le_himp_iff.mpr ?_
    calc b ⊓ Q ξ ≤ b ⊓ ⨆ n, v ξ n := le_inf inf_le_left (htot ξ)
      _ = ⨆ n, b ⊓ v ξ n := inf_iSup_eq _ _
      _ ≤ ⨆ n, (f n).val ξ := iSup_mono fun n => le_sup_left
  have hbd := le_trans hcount (L2.I.omega1 (L2.ccc_all ⊤ ⊤ le_rfl) Q)
  apply hb
  apply le_bot_iff.mp
  apply ro_le_of_forall
  intro d hd
  exfalso
  obtain ⟨e, he, β, hβ⟩ := le_iSup_iff_dense.mp (le_trans hd hbd) d le_rfl
  have hu : e.1 ≤ ⨆ (ξ : Om1) (_ : β < ξ), Q ξ :=
    le_trans (PO.le_def.mp he) (le_trans hd (le_trans hunb (iInf_le _ β)))
  obtain ⟨f1, hf1, ξ, hξ⟩ := le_iSup_iff_dense.mp hu e le_rfl
  obtain ⟨f2, hf2, hβξ, hQ⟩ := le_iSup_iff_dense.mp hξ f1 le_rfl
  have hc : f2.1 ≤ (Q ξ)ᶜ := le_trans (PO.le_def.mp (hf2.trans hf1))
    (le_trans hβ (le_trans (iInf_le _ ξ) (iInf_le _ hβξ)))
  exact f2.2 (le_bot_iff.mp (le_trans (le_inf hQ hc) inf_compl_eq_bot.le))

/-- Real names have countable codes. -/
theorem exists_code_PP (x : Bits PP) (c₀ : PP) :
    ∃ c ≤ c₀, ∃ y : PCode, y.Ctbl ∧ (∀ w ∈ y.words, w.Fin) ∧
      c ⊩ (eqF x (codeBits y : Bits PP)).val := by
  letI := L2.wordTop
  obtain ⟨p', hp', y, hyc, hleg, hy⟩ := TwoStep.PairRep.exists_code_bits
    (L2.pairRep (α := ⊤) (β := ⊤) le_rfl) (countablyClosed_C ⊤)
    (L2.iccc_of (L2.ccc_all ⊤ ⊤ le_rfl)) x (L2.fstC c₀) c₀.val.2
  refine ⟨L2.Pt.withC le_rfl c₀ p' hp', L2.Pt.withC_le le_rfl c₀ p' hp', y, hyc, ?_, ?_⟩
  · rintro w ⟨n, bb, hw⟩
    obtain ⟨r, -, hr⟩ := L2.legalRO_exists le_rfl (hleg _ hw).1
    exact hr.1
  · refine Forces.of_le (hy (L2.Pt.withC le_rfl c₀ p' hp') le_rfl le_rfl) ?_
    exact BForm.val_le_of_holds fun G _ _ _ h => by
      rw [holds_eqF] at h ⊢
      exact h.symm

end

end OCA
