import OCA.One.Support
import OCA.Construction.Perm.Spec
import OCA.Forcing.Names
import OCA.Factor

/-!
# §7: the avoidance part of (19) applies already to the prefix

Let `κ` be a stage and `J = D_{<κ}`.  The map `(p, s) ↦ (p, s|J)` from `ℙ = C_θ * S_θ` to
`C_θ * S_κ` is a projection (Lemma 4.1 (ii): restriction to `J` is legal and a reduction); the
atoms `[w|J ∈ Ġ]` pull back to the same atoms.  A color code and a point code supported by `J`
read only the restrictions of their words to `J`, so membership of the point in the color has in
`ℙ` the value pulled back from `C_θ * S_κ`; by Lemma 4.1 (i) the latter is the value in
`C_κ * S_κ` pulled back along the restriction of the condition.  Hence if every condition of `ℙ`
whose first part is below `r ∈ C_κ` forces `y ∉ F`, then `r ⊩_{C_κ} 1_{S_κ} ⊩ y ∉ F`.
-/

namespace OCA

open Classical

noncomputable section

namespace One

section Transfer

variable {κ : Th}

/-- `(p, s) ↦ (p, s|D_{<κ})`. -/
def projK (κ : Th) (z : PP) : Pt ⊤ κ :=
  ⟨(z.val.1, z.val.2.restrict (Dlt κ)), z.mem.1,
    inS_of_mono_level le_top
      ((Word.supp_restrict_subset _ _).trans Set.inter_subset_right)
      (factor_restrict (downClosed_nodesBelow_spec κ) z.mem.2)⟩

theorem projK_val (z : PP) : (projK κ z).val = (z.val.1, z.val.2.restrict (Dlt κ)) := rfl

theorem isProj_projK : L2.IsProj (projK κ) where
  mono a b h := ⟨h.1, Fac.restrict_mono h.2⟩
  lift z y hy := by
    have hJd := downClosed_nodesBelow_spec (κ : WithTop Th)
    have hyz : Cle ⊤ y.val.1 z.val.1 := ⟨y.mem.1, z.mem.1, hy.1⟩
    have hw : y.val.1 ∈ Sok ⊤ z.val.2 := inS_mono le_rfl hyz z.mem.2
    have hv : y.val.1 ∈ Sok ⊤ y.val.2 := inS_mono_level le_top y.mem.2
    have hvJ : y.val.2.supp ⊆ Dlt κ := y.mem.2.2.1
    obtain ⟨hm, hm1, hm2⟩ := factor_reduction hJd hw hv hvJ hy.2
    refine ⟨⟨(y.val.1, y.val.2.merge z.val.2), y.mem.1, hm⟩, ⟨hy.1, hm2⟩, ⟨le_rfl, ?_⟩⟩
    exact Fac.restrict_le_of_supp hm1 hvJ

/-- The atoms `[w|J ∈ Ġ]` pull back to the same atoms. -/
theorem pre_projK_wordAtom (w : Word) :
    L2.pre (projK κ) (wordAtom (w.restrict (Dlt κ)) : Set (Pt ⊤ κ)) =
      (wordAtom (w.restrict (Dlt κ)) : Set PP) := by
  ext z
  constructor
  · rintro ⟨a, ha, hza⟩
    have h1 : z.val.2.restrict (Dlt κ) ≤ a.val.2 := hza.2
    have ha' : a.val.2 ≤ w.restrict (Dlt κ) := ha
    exact (Fac.le_restrict z.val.2 (Dlt κ)).trans (h1.trans ha')
  · intro hz
    have hz' : z.val.2 ≤ w.restrict (Dlt κ) := hz
    refine ⟨projK κ z, ?_, le_rfl⟩
    exact Fac.restrict_le_of_supp hz' ((Word.supp_restrict_subset _ _).trans Set.inter_subset_right)

/-- The atoms of words restricted to `J`. -/
def rAtom {α β : WithTop Th} (J : Set Node) (w : Word) : Set (Pt α β) := wordAtom (w.restrict J)

theorem pre_projK_rAtom (w : Word) :
    L2.pre (projK κ) (rAtom (Dlt κ) w : Set (Pt ⊤ κ)) = (rAtom (Dlt κ) w : Set PP) :=
  pre_projK_wordAtom w

theorem word_supp_sub_pcode {y : PCode} {w : Word} (hw : w ∈ y.words) : w.supp ⊆ y.nodes :=
  Set.subset_biUnion_of_mem (u := fun w : Word => w.supp) hw

theorem word_supp_sub_ccode {F : CCode} {w : Word} (hw : w ∈ F.words) : w.supp ⊆ F.nodes :=
  Set.subset_biUnion_of_mem (u := fun w : Word => w.supp) hw

/-- A color code and a point code supported by `J` read only the restrictions of their words
to `J`. -/
theorem memF_norm {α β : WithTop Th} {J : Set Node} {F : CCode} {y : PCode} (hF : F.nodes ⊆ J)
    (hy : y.nodes ⊆ J) :
    (memF (wordAtom : Word → Set (Pt α β)) F (fun _ => codeBits y)).val =
      (memF (rAtom J : Word → Set (Pt α β)) F (fun _ => y.bits (rAtom J))).val := by
  have hF' : ColorCode.map (fun w : Word => w.restrict J) F = F :=
    (ColorCode.map_congr (g := id) fun w hw =>
      Fac.restrict_eq_self ((word_supp_sub_ccode hw).trans hF)).trans (ColorCode.map_id' F)
  have hy' : PtCode.map (fun w : Word => w.restrict J) y = y :=
    (PtCode.map_congr (g := id) fun w hw =>
      Fac.restrict_eq_self ((word_supp_sub_pcode hw).trans hy)).trans (PtCode.map_id' y)
  have h := val_memF_map_bits (fun w : Word => w.restrict J) (wordAtom : Word → Set (Pt α β)) F
    (fun _ => y)
  rw [hF', hy'] at h
  exact h

/-- In `ℙ` the normalized membership statement is pulled back from `C_θ * S_κ`. -/
theorem memF_rAtom_pull (F : CCode) (y : PCode) :
    (memF (rAtom (Dlt κ) : Word → Set PP) F (fun _ => y.bits (rAtom (Dlt κ)))).val =
      L2.pull isProj_projK
        (memF (rAtom (Dlt κ) : Word → Set (Pt ⊤ κ)) F (fun _ => y.bits (rAtom (Dlt κ)))).val := by
  rw [← L2.val_preF isProj_projK, L2.preF_memF]
  simp only [L2.preBits_bits, pre_projK_rAtom]

/-- The avoidance part of (19) applies already to the prefix. -/
theorem transfer {r : Cond} (hr : r ∈ Cs κ) {F : CCode} {y : PCode} (hF : F.nodes ⊆ Dlt κ)
    (hy : y.nodes ⊆ Dlt κ)
    (h : ∀ z : PP, Cle ⊤ z.val.1 r → z ⊩ (memF wordAtom F (fun _ => codeBits y)).valᶜ) :
    r ∈ forcedOne spec κ (memF wordAtom F (fun _ => codeBits y)).valᶜ := by
  have hrT : r ∈ Cs ⊤ := mem_Cset_mono le_top hr
  have hrr : r.restrict κ = r := restrict_eq_self_of_mem hr le_rfl
  have key := (forcedOne_memF_restrict_iff (α := ⊤) (γ := κ) le_top hrT F (fun _ => y)).2
  rw [hrr] at key
  refine key (forces_compl.2 fun u hu hmem => ?_)
  let z : PP := ⟨(u.val.1, u.val.2), u.mem.1, inS_mono_level le_top u.mem.2⟩
  have hzu : projK κ z = u := by
    apply PT.ext'
    show (u.val.1, u.val.2.restrict (Dlt κ)) = u.val
    rw [Fac.restrict_eq_self u.mem.2.2.1]
  have hmem' : u ⊩ (memF (rAtom (Dlt κ) : Word → Set (Pt ⊤ κ)) F
      (fun _ => y.bits (rAtom (Dlt κ)))).val := by
    rw [← memF_norm hF hy]
    exact hmem
  have hz : z ⊩ (memF wordAtom F (fun _ => codeBits y)).val := by
    rw [memF_norm hF hy, memF_rAtom_pull F y, L2.forces_pull, hzu]
    exact hmem'
  have hzr : Cle ⊤ z.val.1 r := ⟨u.mem.1, hrT, hu.1⟩
  exact Forces.not_compl hz (h z hzr)

end Transfer

end One

end

end OCA
