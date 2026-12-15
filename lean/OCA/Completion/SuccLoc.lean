import OCA.Completion.SuccStage
import OCA.Completion.Prefix
import OCA.Pair.Iso
import OCA.Pair.Copies
import OCA.CCC

/-!
# §6.4: reading codes of `S[J]` in `C_γ * S[J]` and in `C_γ * S_γ`

Lemma 4.1 (ii) for the statements about codes: for a downward closed `J ⊆ D_{<γ}` the restriction
`(p, s) ↦ (p, s|J)` is a projection of `C_γ * S_γ` onto `C_γ * S[J]` (`projPJ_isProj`), and the
statements `F ∩ σ ≠ ∅` and `z ∈ F` for codes supported by `J` have in `C_γ * S_γ` the value pulled
back from `C_γ * S[J]` (`forces_meetsF_loc`, `forces_memF_loc`).
-/

namespace OCA

namespace Succ

open Classical

noncomputable section

variable {γ : Th} {J : Set Node}

/-- `(p, s) ↦ (p, s|J)`, from `C_γ * S_γ` to `C_γ * S[J]`. -/
def projPJ (hJ : DownClosed J) (x : PG spec γ) : PJ (γ : WithTop Th) γ J :=
  ⟨Fac.projP hJ x, by
    rw [Fac.projP_val]
    exact Fac.supp_restrict_subset _ _⟩

theorem projPJ_val (hJ : DownClosed J) (x : PG spec γ) :
    (projPJ hJ x).val.val = (x.val.1, x.val.2.restrict J) := rfl

theorem projPJ_of_mem (hJ : DownClosed J) (z : PJ (γ : WithTop Th) γ J) :
    projPJ hJ z.val = z :=
  Subtype.ext (Fac.PT.ext' (by rw [projPJ_val, Fac.restrict_eq_self z.prop]))

theorem projPJ_isProj (hJ : DownClosed J) : L2.IsProj (projPJ (γ := γ) hJ) where
  mono _ _ h := (Fac.projP_isRes le_rfl hJ).mono h
  lift z y hy := by
    obtain ⟨z', h1, h2⟩ := factor_reduction_pair le_rfl hJ z y hy
    refine ⟨z', h2, ?_⟩
    have h3 := (Fac.projP_isRes (α := (γ : WithTop Th)) (β := (γ : WithTop Th)) le_rfl hJ).mono h1
    exact h3.trans (le_of_eq (congrArg Subtype.val (projPJ_of_mem hJ y)))

/-- The atoms of words on `J` in `C_γ * S_γ` are pulled back from `C_γ * S[J]`. -/
theorem pre_pjAtom (hJ : DownClosed J) {w : Word} (hw : w.supp ⊆ J) :
    L2.pre (projPJ (γ := γ) hJ) (Pair.pjAtom w) = wordAtom w := by
  ext z
  constructor
  · rintro ⟨a, ha, hza⟩
    have h1 : z.val.2.restrict J ≤ w := hza.2.trans ha
    exact (Fac.le_restrict _ J).trans h1
  · intro hz
    exact ⟨projPJ hJ z, Fac.restrict_le_of_supp hz hw, le_rfl⟩

/-! ## Codes supported by `J` -/

theorem words_supp_of_nodes {F : CCode} (hF : F.nodes ⊆ J) : ∀ w ∈ F.words, w.supp ⊆ J :=
  fun w hw _n hn => hF (Set.mem_iUnion₂.2 ⟨w, hw, hn⟩)

theorem pwords_supp_of_nodes {y : PCode} (hy : y.nodes ⊆ J) : ∀ w ∈ y.words, w.supp ⊆ J :=
  fun w hw _n hn => hy (Set.mem_iUnion₂.2 ⟨w, hw, hn⟩)

/-- A code supported by `J` reads its words only through their restrictions to `J`. -/
theorem meetsF_restrict_atom {P : Type} [Preorder P] {F : CCode} (hF : F.nodes ⊆ J)
    (atom : Word → Set P) : meetsF atom F = meetsF (fun w => atom (w.restrict J)) F := by
  have h : ColorCode.map (fun w : Word => w.restrict J) F = F :=
    (ColorCode.map_congr (g := id) fun w hw =>
      Fac.restrict_eq_self (words_supp_of_nodes hF w hw)).trans (ColorCode.map_id' F)
  have h1 := meetsF_comp (atom := atom) (f := fun w : Word => w.restrict J) F
  rw [h] at h1
  exact h1.symm

theorem bits_restrict_atom {P : Type} [Preorder P] {y : PCode} (hy : y.nodes ⊆ J)
    (atom : Word → Set P) : y.bits atom = y.bits (fun w => atom (w.restrict J)) := by
  have h : PtCode.map (fun w : Word => w.restrict J) y = y :=
    (PtCode.map_congr (g := id) fun w hw =>
      Fac.restrict_eq_self (pwords_supp_of_nodes hy w hw)).trans (PtCode.map_id' y)
  have h1 := PtCode.bits_comp (atom := atom) (f := fun w : Word => w.restrict J) y
  rw [h] at h1
  exact h1.symm

theorem memF_restrict_atom {P : Type} [Preorder P] {F : CCode} (hF : F.nodes ⊆ J)
    {z : ℕ → PCode} (hz : ∀ i, (z i).nodes ⊆ J) (atom : Word → Set P) :
    memF atom F (fun i => (z i).bits atom) =
      memF (fun w => atom (w.restrict J)) F (fun i => (z i).bits fun w => atom (w.restrict J)) := by
  have h : ColorCode.map (fun w : Word => w.restrict J) F = F :=
    (ColorCode.map_congr (g := id) fun w hw =>
      Fac.restrict_eq_self (words_supp_of_nodes hF w hw)).trans (ColorCode.map_id' F)
  have h1 := memF_comp (atom := atom) (f := fun w : Word => w.restrict J) F
    (fun i => (z i).bits atom)
  rw [h] at h1
  rw [← h1]
  simp only [memF, bits_restrict_atom (hz _) atom]
  rfl

theorem pre_comp_restrict (hJ : DownClosed J) :
    (fun w : Word => L2.pre (projPJ (γ := γ) hJ) (Pair.pjAtom (w.restrict J))) =
      fun w : Word => (wordAtom (w.restrict J) : Set (PG spec γ)) :=
  funext fun w => pre_pjAtom hJ (Fac.supp_restrict_subset w J)

/-- `F ∩ σ ≠ ∅` for a code on `J` is pulled back from `C_γ * S[J]`. -/
theorem val_meetsF_loc (hJ : DownClosed J) {F : CCode} (hF : F.nodes ⊆ J) (σ : Stem) :
    (meetsF (wordAtom : Word → Set (PG spec γ)) F σ).val =
      L2.pull (projPJ_isProj hJ) (meetsF Pair.pjAtom F σ).val := by
  rw [← L2.val_preF, L2.preF_meetsF, meetsF_restrict_atom hF wordAtom,
    meetsF_restrict_atom hF (fun w => L2.pre _ (Pair.pjAtom w)), pre_comp_restrict hJ]

/-- `z ∈ F` for codes on `J` is pulled back from `C_γ * S[J]`. -/
theorem val_memF_loc (hJ : DownClosed J) {F : CCode} (hF : F.nodes ⊆ J) {z : ℕ → PCode}
    (hz : ∀ i, (z i).nodes ⊆ J) :
    (memF (wordAtom : Word → Set (PG spec γ)) F (fun i => codeBits (z i))).val =
      L2.pull (projPJ_isProj hJ) (memF Pair.pjAtom F (fun i => (z i).bits Pair.pjAtom)).val := by
  rw [← L2.val_preF, L2.preF_memF]
  simp only [L2.preBits_bits]
  show (memF wordAtom F (fun i => (z i).bits wordAtom)).val = _
  rw [memF_restrict_atom hF hz wordAtom,
    memF_restrict_atom hF hz (fun w => L2.pre _ (Pair.pjAtom w)), pre_comp_restrict hJ]

theorem forces_meetsF_loc (hJ : DownClosed J) {F : CCode} (hF : F.nodes ⊆ J) (σ : Stem)
    {x : PG spec γ} : x ⊩ (meetsF wordAtom F σ).val ↔
      projPJ hJ x ⊩ (meetsF Pair.pjAtom F σ).val := by
  rw [val_meetsF_loc hJ hF]
  exact L2.forces_pull _

theorem forces_memF_loc (hJ : DownClosed J) {F : CCode} (hF : F.nodes ⊆ J) {z : ℕ → PCode}
    (hz : ∀ i, (z i).nodes ⊆ J) {x : PG spec γ} :
    x ⊩ (memF wordAtom F (fun i => codeBits (z i))).val ↔
      projPJ hJ x ⊩ (memF Pair.pjAtom F (fun i => (z i).bits Pair.pjAtom)).val := by
  rw [val_memF_loc hJ hF hz]
  exact L2.forces_pull _

theorem forces_not_memF_loc (hJ : DownClosed J) {F : CCode} (hF : F.nodes ⊆ J) {z : ℕ → PCode}
    (hz : ∀ i, (z i).nodes ⊆ J) {x : PG spec γ} :
    x ⊩ (memF wordAtom F (fun i => codeBits (z i))).valᶜ ↔
      projPJ hJ x ⊩ (memF Pair.pjAtom F (fun i => (z i).bits Pair.pjAtom)).valᶜ := by
  rw [val_memF_loc hJ hF hz, ← L2.pull_compl]
  exact L2.forces_pull _

theorem forces_not_meetsF_loc (hJ : DownClosed J) {F : CCode} (hF : F.nodes ⊆ J) (σ : Stem)
    {x : PG spec γ} : x ⊩ (meetsF wordAtom F σ).valᶜ ↔
      projPJ hJ x ⊩ (meetsF Pair.pjAtom F σ).valᶜ := by
  rw [val_meetsF_loc hJ hF, ← L2.pull_compl]
  exact L2.forces_pull _

end

end Succ

end OCA
