import OCA.One.Support
import OCA.One.Names

/-!
# §7: the witness of (19)

Elementary Boolean-value facts about equality of points (symmetry, transitivity, congruence of
membership in a color and in `X(𝒳)`), and the existence of `r ≤ b` and a point code `y` with
`r ⊩_{C_θ} 1_{S_θ} ⊩ y ∈ X(𝒳) ∖ ⋃_j E_j` for unary colors `E_j` (the existential statement (19)).
Since `X(𝒳)` cannot be covered by countably many colors, below every condition of `ℙ` some entry
`(c, y)` of the table avoids them; gluing these entries along a disjoint refinement gives a name for
a point of `X(𝒳)` outside the colors, forced by `1_{S_θ}`; by the ccc this name has a countable
code, decided by a strengthening of `b` (countable closure).
-/

namespace OCA

open Classical

noncomputable section

namespace One

theorem tableMem_congr (𝒳 : Set (PP × PCode)) (x x' : Bits PP) :
    tableMem 𝒳 x ⊓ (eqF x x').val ≤ tableMem 𝒳 x' := by
  unfold tableMem
  rw [iSup_inf_eq]
  refine iSup_le fun e => ?_
  rw [iSup_inf_eq]
  refine iSup_le fun he => ?_
  refine le_trans ?_ (le_iSup₂_of_le e he le_rfl)
  rw [inf_assoc]
  refine inf_le_inf_left _ ?_
  refine (inf_comm _ _).le.trans ?_
  rw [val_eqF_symm x x']
  exact val_eqF_trans _ _ _

/-! ## The witness of (19) -/

section Witness

variable {𝒳 : Table} (hX : Uncolorable 𝒳)

include hX

/-- The existential statement (19) has a witness below every condition of `C_θ`. -/
theorem exists_witness {E : ℕ → CCode} (hE : ∀ j, UnaryColor (E j)) {b : Cond}
    (hb : b ∈ Cs ⊤) : ∃ w : Cond × PCode, SkGood 𝒳 (b, E) w := by
  -- the entries of the table avoiding the colors, as Boolean values
  let φ : PP × PCode → RO PP := fun e => ⨆ (_ : e ∈ 𝒳), ι e.1 ⊓ avoidP e.2 E
  have hφ : ⨆ e, φ e = ⊤ := by
    refine eq_top_iff_forall_forces.2 fun c₀ => forces_of_dense fun c₁ _ => ?_
    obtain ⟨c, hc, e, he, hce, hav⟩ := hX c₁ E hE
    exact ⟨c, hc, forces_iSup_of e (forces_iSup_of he
      (forces_inf.2 ⟨(forces_ι e.1).mono hce, hav⟩))⟩
  let d := disjointRefine φ
  have hd1 : ∀ e, d e ≤ φ e := disjointRefine_le φ
  have hd2 : ∀ e e', e ≠ e' → d e ⊓ d e' = ⊥ := disjointRefine_disj φ
  have hdt : ⨆ e, d e = ⊤ := eq_top_iff.2 (hφ.symm.le.trans (le_iSup_disjointRefine φ))
  -- the bits of the glued name
  let bb : ℕ → Fin 3 → RO PP := fun n v => ⨆ e, d e ⊓ (bitF (codeBits e.2 : Bits PP) n v).val
  have hdisj : ∀ n v v', v ≠ v' → bb n v ⊓ bb n v' = ⊥ := by
    intro n v v' hvv'
    refine eq_bot_of_forall fun p hp => ?_
    obtain ⟨h1, h2⟩ := forces_inf.1 hp
    obtain ⟨q, hq, e, he⟩ := h1.iSup_elim
    obtain ⟨q', hq', e', he'⟩ := (h2.mono hq).iSup_elim
    by_cases hee : e = e'
    · subst hee
      exact Forces.not_of_disjoint (TwoStep.bitF_disj _ n v v' hvv')
        ((forces_inf.1 he).2.mono hq') (forces_inf.1 he').2
    · exact Forces.not_of_disjoint (hd2 e e' hee) ((forces_inf.1 he).1.mono hq')
        (forces_inf.1 he').1
  have hcov : ∀ n, ⨆ v, bb n v = ⊤ := by
    intro n
    refine eq_top_iff_forall_forces.2 fun p => forces_of_dense fun q _ => ?_
    have h1 : q ⊩ ⨆ e, d e := by rw [hdt]; exact forces_top q
    obtain ⟨q1, hq1, e, he⟩ := h1.iSup_elim
    have h2 : q1 ⊩ ⨆ v, (bitF (codeBits e.2 : Bits PP) n v).val := by
      rw [TwoStep.bitF_cover]; exact forces_top q1
    obtain ⟨q2, hq2, v, hv⟩ := h2.iSup_elim
    exact ⟨q2, hq2.trans hq1, forces_iSup_of v (forces_iSup_of e
      (forces_inf.2 ⟨he.mono hq2, hv⟩))⟩
  -- a code for the glued name, decided by a strengthening `r` of `b`
  obtain ⟨r, hrb, y, hyc, hyw, hy⟩ := code_PP bb hdisj hcov b hb
  refine ⟨(r, y), hrb.1, hrb, hyc, fun w hw => (hyw w hw).1,
    Set.iUnion₂_subset fun w hw => (hyw w hw).2, fun z hz => ?_⟩
  -- below a condition deciding the glued entry, the code equals the entry's code
  have heq : ∀ z' : PP, Cle ⊤ z'.val.1 r → ∀ e, z' ⊩ d e →
      z' ⊩ (eqF (codeBits y : Bits PP) (codeBits e.2)).val := by
    intro z' hz' e he
    rw [TwoStep.val_eqF]
    refine forces_iInf.2 fun n => forces_of_dense fun q hq => ?_
    have h2 : q ⊩ ⨆ v, (bitF (codeBits e.2 : Bits PP) n v).val := by
      rw [TwoStep.bitF_cover]; exact forces_top q
    obtain ⟨q', hq', v, hv⟩ := h2.iSup_elim
    have hqr : Cle ⊤ q'.val.1 r := cle_trans ⟨q'.mem.1, z'.mem.1, (hq'.trans hq).1⟩ hz'
    have hbb : q' ⊩ bb n v :=
      forces_iSup_of e (forces_inf.2 ⟨(he.mono hq).mono hq', hv⟩)
    have hyv : q' ⊩ (bitF (codeBits y : Bits PP) n v).val :=
      (forces_inf.1 (hy q' hqr n v)).1.mp hbb
    exact ⟨q', hq', forces_iSup_of v (forces_inf.2 ⟨hyv, hv⟩)⟩
  refine forces_of_dense fun z1 hz1 => ?_
  have hz1r : Cle ⊤ z1.val.1 r := cle_trans ⟨z1.mem.1, z.mem.1, hz1.1⟩ hz
  have h1 : z1 ⊩ ⨆ e, d e := by rw [hdt]; exact forces_top z1
  obtain ⟨z2, hz2, e, he⟩ := h1.iSup_elim
  obtain ⟨z3, hz3, he𝒳, hφe⟩ := (he.of_le (hd1 e)).iSup_elim
  have hz3r : Cle ⊤ z3.val.1 r := cle_trans ⟨z3.mem.1, z1.mem.1, (hz3.trans hz2).1⟩ hz1r
  have hE3 := heq z3 hz3r e (he.mono hz3)
  obtain ⟨hι, hav⟩ := forces_inf.1 hφe
  refine ⟨z3, hz3.trans hz2, forces_inf.2 ⟨?_, ?_⟩⟩
  · exact (forces_inf.2 ⟨hι, hE3⟩).of_le
      (le_iSup₂_of_le (f := fun e (_ : e ∈ 𝒳) => ι e.1 ⊓ (eqF (codeBits y) (codeBits e.2)).val)
        e he𝒳 le_rfl)
  · refine forces_iInf.2 fun j => forces_compl.2 fun q hq hm => ?_
    have hm' : q ⊩ (memF wordAtom (E j) (fun _ => (codeBits e.2 : Bits PP))).val :=
      (forces_inf.2 ⟨hE3.mono hq, hm⟩).of_le (val_memF_congr _ _ _ _)
    exact Forces.not_compl hm' ((forces_iInf.1 hav j).mono hq)

end Witness

end One

end

end OCA
