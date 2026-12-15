import OCA.Pair.Iso
import OCA.CCC
import OCA.Construction.Perm.Action

/-!
# The chain conditions used in §5 and §6, from Proposition 4.2

`S_γ` is ccc in `V[H_γ]` (Proposition 4.2), hence so is `S[J]` (Lemma 4.1 (ii)), and the clique
product `Kc` is ccc in the `S[J]`-extension.

Also Lemma 4.1 (ii) for membership of points in colors: `(p, s) ↦ (p, s|J)` is a projection of
`C_γ * S_γ` onto `C_γ * S[J]`, and a statement `x ∈ F` about codes on `J` is forced by `(p, s)` iff
it is forced by `(p, s|J)` in `C_γ * S[J]`.
-/

namespace OCA

noncomputable section

namespace Pair

open Classical

attribute [local instance] wordTop

variable {γ β : Th} {J : Set Node}

/-- Proposition 4.2: `S_γ` is ccc in `V[H_γ]`. -/
theorem LS_iccc (γ : Th) : (LS γ).ICCC := prop_ccc (γ : WithTop Th)

/-- `S[J]` is ccc in `V[H_γ]`. -/
theorem LJ_iccc' (hJd : DownClosed J) : (LJ γ J).ICCC := LJ_iccc (LS_iccc γ) hJd

/-- `Kc` is ccc in the `S[J]`-extension. -/
theorem Kc_iccc' {hβγ : β < γ} {L : Set Node} {ν : Node → Node} (hβ0 : ¬ β.IsZero)
    (hJd : DownClosed J) (hDJ : Dlt β ⊆ J) (hν : Set.InjOn ν L) (hLD : ν '' L ⊆ D β)
    (hdisj : Disjoint J (ν '' L)) : (Kc (J := J) hβγ L ν).toData.ICCC :=
  Kc_iccc (LS_iccc γ) hβ0 hJd hDJ hν hLD hdisj (factor_downClosed_union hDJ hJd hLD)

/-! ## Statements about codes on `J` -/

/-- `(p, s) ↦ (p, s|J)`, from `C_γ * S_γ` onto `C_γ * S[J]`. -/
def toPB (hJd : DownClosed J) (x : Pt (γ : WithTop Th) γ) : PB γ J :=
  ⟨Fac.projP hJd x, Fac.supp_restrict_subset _ _⟩

theorem toPB_val (hJd : DownClosed J) (x : Pt (γ : WithTop Th) γ) :
    (toPB hJd x).val.val = (x.val.1, x.val.2.restrict J) := rfl

theorem toPB_of_PB (hJd : DownClosed J) (z : PB γ J) : toPB hJd z.val = z :=
  Subtype.ext (Fac.PT.ext' (by
    rw [toPB_val, Fac.restrict_eq_self z.prop]))

theorem toPB_isProj (hJd : DownClosed J) : L2.IsProj (toPB (γ := γ) hJd) where
  mono _ _ h := (Fac.projP_isRes le_rfl hJd).mono h
  lift z y hy := by
    obtain ⟨z', h1, h2⟩ := (Fac.projP_isRes le_rfl hJd).red (show y.val ≤ Fac.projP hJd z from hy)
    refine ⟨z', h2, ?_⟩
    have h := (Fac.projP_isRes (le_refl (γ : WithTop Th)) hJd).mono h1
    rw [(Fac.projP_isRes (le_refl (γ : WithTop Th)) hJd).idem] at h
    exact h.trans (le_of_eq (congrArg Subtype.val (toPB_of_PB hJd y)))

theorem pre_toPB_pjAtom (hJd : DownClosed J) {w : Word} (hw : w.supp ⊆ J) :
    L2.pre (toPB hJd) (pjAtom w : Set (PB γ J)) = (wordAtom w : Set (Pt (γ : WithTop Th) γ)) := by
  ext x
  constructor
  · rintro ⟨a, ha, hxa⟩
    exact (Fac.le_restrict x.val.2 J).trans (hxa.2.trans ha)
  · intro hx
    exact ⟨toPB hJd x, Fac.restrict_le_of_supp hx hw, le_rfl⟩

/-- Codes on `J` only read the atoms of words on `J`. -/
theorem map_restrict_eq {F : CCode} (hF : ∀ w ∈ F.words, w.supp ⊆ J) :
    ColorCode.map (fun w : Word => w.restrict J) F = F := by
  conv_rhs => rw [← ColorCode.map_id' F]
  exact ColorCode.map_congr fun w hw => Fac.restrict_eq_self (hF w hw)

theorem bits_map_restrict_eq {y : PCode} (hy : ∀ w ∈ y.words, w.supp ⊆ J) :
    PtCode.map (fun w : Word => w.restrict J) y = y := by
  conv_rhs => rw [← PtCode.map_id' y]
  exact PtCode.map_congr fun w hw => Fac.restrict_eq_self (hy w hw)

theorem pre_toPB_comp (hJd : DownClosed J) :
    (fun w : Word => L2.pre (toPB hJd) (pjAtom (w.restrict J) : Set (PB γ J))) =
      fun w : Word => (wordAtom (w.restrict J) : Set (Pt (γ : WithTop Th) γ)) :=
  funext fun w => pre_toPB_pjAtom hJd (Fac.supp_restrict_subset w J)

/-- **Lemma 4.1 (ii) for membership**: for a color `F` and point codes `y i` on `J`, the pair
`(p, s)` forces `y ∈ F` iff `(p, s|J)` forces it in `C_γ * S[J]`. -/
theorem forces_memF_toPB (hJd : DownClosed J) {F : CCode} (hF : ∀ w ∈ F.words, w.supp ⊆ J)
    {y : ℕ → PCode} (hy : ∀ i, ∀ w ∈ (y i).words, w.supp ⊆ J) (x : Pt (γ : WithTop Th) γ) :
    x ⊩ (memF wordAtom F (fun i => codeBits (y i))).val ↔
      toPB hJd x ⊩ (memF (pjAtom (γ := γ) (J' := J)) F (fun i => (y i).bits pjAtom)).val := by
  have hπ := toPB_isProj (γ := γ) hJd
  rw [← L2.forces_pull hπ, ← L2.val_preF hπ, L2.preF_memF]
  have hb : ∀ i, L2.preBits (toPB hJd) ((y i).bits (pjAtom (γ := γ) (J' := J))) =
      codeBits (y i) := by
    intro i
    rw [L2.preBits_bits]
    show _ = (y i).bits wordAtom
    rw [← bits_map_restrict_eq (hy i), PtCode.bits_map, PtCode.bits_map]
    exact congrArg (fun f => PtCode.bits f (y i)) (pre_toPB_comp hJd)
  simp only [hb]
  rw [← map_restrict_eq hF, val_memF_map, val_memF_map]
  have h := pre_toPB_comp (γ := γ) hJd
  rw [show (fun w => L2.pre (toPB hJd) (pjAtom w : Set (PB γ J))) ∘ (fun w : Word => w.restrict J) =
    (wordAtom : Word → Set (Pt (γ : WithTop Th) γ)) ∘ (fun w : Word => w.restrict J) from h]

/-- The same for a pair whose word is already on `J`. -/
theorem forces_memF_PB (hJd : DownClosed J) {F : CCode} (hF : ∀ w ∈ F.words, w.supp ⊆ J)
    {y : ℕ → PCode} (hy : ∀ i, ∀ w ∈ (y i).words, w.supp ⊆ J) (z : PB γ J) :
    z.val ⊩ (memF wordAtom F (fun i => codeBits (y i))).val ↔
      z ⊩ (memF (pjAtom (γ := γ) (J' := J)) F (fun i => (y i).bits pjAtom)).val := by
  rw [forces_memF_toPB hJd hF hy, toPB_of_PB]

end Pair

end

end OCA
