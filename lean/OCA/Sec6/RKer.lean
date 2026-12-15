import OCA.Sec6.RAnti
import OCA.Sec6.CodeCount

/-!
# The reference clique product at an `R` layer, and Lemma 4 for one point

For an `R` layer `β < γ`, a downward closed `J ⊇ D_{<β}` (the base `B = S[J]`), a set `I ⊆ J` (the
old nodes) and a color code `G` supported by `J ∪ D(β)`:

* `nw`: the nodes of `G` outside `J` (in `D(β)`), the factor nodes of (7), with the identity
  numbering (the reference retention sets are the actual ones);
* `freeN`: those without a sibling in `I`; `bro r`: a sibling in `I` of the others;
* `K`: the clique product, `covR`: the cover of its old part by the generic cliques of the
  siblings (`Sec4.SibData`), `Mbox`: the box values of `G` in `B * K`, `Gam p j`: the colors (9);
* `lemma4R`: Lemma 4 with the countable set chosen in the ground (the remark after Lemma 4), for a
  point code `x` of `B` avoiding the colors (9) with roots below `η`.
-/

namespace OCA

open Classical Transport

noncomputable section

namespace Sec6

attribute [local instance] wordOrderTop

namespace RK

/-- The nodes of `G` outside `J`. -/
def nw (J : Set Node) (G : CCode) : Set Node := G.nodes \ J

/-- `r` has a sibling in `I` (an `R` node of the same parent and layer). -/
def HasBro (I : Set Node) (r : Node) : Prop :=
  ∃ r' ∈ I, r'.IsRNode ∧ r'.par = r.par ∧ r'.layer = r.layer

/-- The free nodes of `G`: no sibling in `I`. -/
def freeN (I J : Set Node) (G : CCode) : Set Node := {r | r ∈ nw J G ∧ ¬ HasBro I r}

/-- A sibling in `I` (if there is one). -/
def bro (I : Set Node) (r : Node) : Node := if h : HasBro I r then Classical.choose h else r

/-- The side conditions. -/
structure Good (γ β : Th) (J I : Set Node) (G : CCode) : Prop where
  hβR : β.IsR
  hβγ : β < γ
  hDJ : Dlt β ⊆ J
  hJγ : J ⊆ Dlt γ
  hJd : DownClosed J
  hIJ : I ⊆ J
  hG : G.nodes ⊆ J ∪ D β
  hGc : G.Ctbl
  hGw : ∀ w ∈ G.words, w.Fin

variable {γ β : Th} {J I : Set Node} {G : CCode}

theorem nw_D (h : Good γ β J I G) : nw J G ⊆ D β := fun _ hr =>
  (h.hG hr.1).resolve_left hr.2

theorem hLD (h : Good γ β J I G) : (id : Node → Node) '' nw J G ⊆ D β := by
  rintro _ ⟨r, hr, rfl⟩
  exact nw_D h hr

theorem hdisj (_h : Good γ β J I G) : Disjoint J ((id : Node → Node) '' nw J G) := by
  rw [Set.image_id]
  exact Set.disjoint_left.2 fun _ hJ hn => hn.2 hJ

theorem D_sub_Dlt (h : Good γ β J I G) : D β ⊆ Dlt (γ : WithTop Th) := fun n hn =>
  ⟨β, Th.coe_lt_coe.2 h.hβγ, hn⟩

theorem hJL (h : Good γ β J I G) : J ∪ (id : Node → Node) '' nw J G ⊆ Dlt (γ : WithTop Th) := by
  rw [Set.image_id]
  exact Set.union_subset h.hJγ ((nw_D h).trans (D_sub_Dlt h))

theorem hJLd (h : Good γ β J I G) : DownClosed (J ∪ (id : Node → Node) '' nw J G) := by
  rw [Set.image_id]
  rintro n (hn | hn)
  · exact (h.hJd n hn).trans Set.subset_union_left
  · exact (Sec4.pred_subset_Dlt' (nw_D h hn)).trans (h.hDJ.trans Set.subset_union_left)

theorem nw_countable (h : Good γ β J I G) : (nw J G).Countable :=
  (ccode_nodes_countable h.hGc h.hGw).mono Set.diff_subset

theorem bro_spec (h : Good γ β J I G) {r : Node} (hr : r ∈ nw J G \ freeN I J G) :
    bro I r ∈ J ∧ bro I r ∈ D β ∧ (bro I r).par = r.par := by
  have hb : HasBro I r := by
    by_contra hn
    exact hr.2 ⟨hr.1, hn⟩
  have hbr : bro I r = Classical.choose hb := dif_pos hb
  obtain ⟨hI, -, hpar, hlay⟩ := Classical.choose_spec hb
  rw [hbr]
  have hrD : r ∈ D β := nw_D h hr.1
  have hlay' : (Classical.choose hb).layer = β := hlay.trans (layer_of_mem_D hrD)
  refine ⟨h.hIJ hI, ?_, hpar⟩
  have hγ := mem_Dlt_iff.1 (h.hJγ (h.hIJ hI))
  rw [hlay'] at hγ
  exact hγ.2

/-- The reference clique product (identity numbering). -/
def K (h : Good γ β J I G) : Sec4.KData (Sec4.PB γ J) :=
  Sec4.Kc (J := J) h.hβγ (nw J G) id

/-- The bound names of the siblings. -/
def bnd (h : Good γ β J I G) (r : Node) : EName Om1 (Sec4.PB γ J) :=
  if hr : r ∈ nw J G \ freeN I J G then
    Sec4.bndName (J := J) h.hβR h.hβγ (nw_D h hr.1) (bro_spec h hr).2.1 (bro_spec h hr).2.2.symm
  else EName.const Om1.zero

theorem bnd_agree (h : Good γ β J I G) : ∀ r ∈ nw J G \ freeN I J G, ∀ β₀ ξ, β₀ ≤ ξ →
    (bnd h r).val β₀ ⊓ (K h).inA r ξ ≤
      (BForm.meets (L2.pre (Sec4.projR (J := J) h.hβγ) (inAAtom β (bro I r) ξ))).val := by
  intro r hr β₀ ξ hβ₀
  have hb : bnd h r = Sec4.bndName (J := J) h.hβR h.hβγ (nw_D h hr.1) (bro_spec h hr).2.1
      (bro_spec h hr).2.2.symm := dif_pos hr
  rw [hb]
  exact (inf_le_inf_left _ inf_le_left).trans (Sec4.bndName_agree h.hβR h.hDJ _ _ _ hβ₀)

/-- The sibling data of the old part. -/
def sib (h : Good γ β J I G) : Sec4.SibData (K h) (nw J G \ freeN I J G) :=
  Sec4.sibData h.hβR h.hDJ (nw J G \ freeN I J G) (bro I) (fun r hr => bro_spec h hr) (bnd h)
    (bnd_agree h)

theorem old_countable (h : Good γ β J I G) : (nw J G \ freeN I J G).Countable :=
  (nw_countable h).mono Set.diff_subset

/-- The cover of the old part. -/
def covR (h : Good γ β J I G) : ℕ → Sec4.KC → RO (Sec4.PB γ J) := (sib h).cov (old_countable h)

theorem isCover (h : Good γ β J I G) : Sec4.IsCover (K h) (freeN I J G) (covR h) :=
  Sec4.SibData.isCover (K := K h) (old_countable h) (sib h)

theorem free_countable (h : Good γ β J I G) : (freeN I J G).Countable :=
  (nw_countable h).mono fun _ hr => hr.1

/-- The box values of `G` in `B * K`. -/
def Mbox (h : Good γ β J I G) (σ : Stem) : RO (Sec4.BK (K h)) :=
  (meetsF (Sec4.kAtom (hβγ := h.hβγ) h.hβR h.hDJ (Set.injOn_id _) (fun _ _ => rfl) (hLD h) h.hJd
    (hdisj h)) G σ).val

/-- The colors (9) of Lemma 4. -/
def Gam (h : Good γ β J I G) (p : Sec4.KC) (j : Sec4.Spec (freeN I J G)) :
    Stem → RO (Sec4.PB γ J) :=
  Sec4.Gamma (K h) (freeN I J G) (covR h) G.dim (Mbox h) p j

/-- A tuple of point codes of `B`. -/
def xB (γ : Th) (J : Set Node) (x : ℕ → PCode) : ℕ → Bits (Sec4.PB γ J) :=
  fun i => (x i).bits (Sec4.repB γ J).atom

theorem Mbox_crossing (h : Good γ β J I G) {σ τ : Stem} (hστ : Crossing G.dim σ τ) :
    Mbox h σ ⊓ Mbox h τ = ⊥ :=
  meetsF_crossing_bot _ G hστ

theorem Gam_crossing (h : Good γ β J I G) (p : Sec4.KC) (j : Sec4.Spec (freeN I J G))
    {σ τ : Stem} (hστ : Crossing G.dim σ τ) : Gam h p j σ ⊓ Gam h p j τ = ⊥ :=
  Sec4.gamma_indep (isCover h) (fun _ _ hc => Mbox_crossing h hc) p j hστ

theorem kccc (h : Good γ β J I G) (hS : (Sec4.LS γ).ICCC) : (K h).toData.ICCC :=
  Sec4.Kc_iccc hS h.hβR h.hJd h.hDJ (Set.injOn_id _) (fun _ _ => rfl) (hLD h) (hdisj h) (hJL h)
    (hJLd h)

/-- The pair `(q, ∅)` of `C_γ * S[J]`. -/
def top (q : C γ) : Sec4.PB γ J :=
  ⟨⟨(q.val, Word.empty), q.mem, L2.Sok_empty _ _⟩, Sec4.supp_empty_subset J⟩

/-- **Lemma 4 for one tuple** (with the countable set of forbidden free positions chosen in the
ground, below a strengthening `q'` of `q`), for a tuple `x` of point codes of `B`. -/
theorem lemma4R (h : Good γ β J I G) (hS : (Sec4.LS γ).ICCC) (η : Om1) (x : ℕ → PCode)
    (q : C γ)
    (hav : ∀ p, Sec4.LowRoot (freeN I J G) η p → ∀ j, ∀ y : Sec4.PB γ J,
      (Sec4.repB γ J).c y ≤ q → ¬ y ⊩ Sec4.memB G.dim (Gam h p j) (xB γ J x)) :
    ∃ q' ≤ q, ∃ E : Set (Node × Om1), E.Countable ∧ (∀ e ∈ E, η ≤ e.2) ∧
      ∀ a : Sec4.KC, (∀ τ ∈ (a.restrict (freeN I J G)).trip, (τ.1.par, τ.2.2) ∉ E) →
        ∀ y : Sec4.PB γ J, (Sec4.repB γ J).c y ≤ q' →
          y ⊩ ((K h).inK a ⊓ Sec4.inPa (K h) G.dim (Mbox h) a (xB γ J x))ᶜ := by
  have hy : top q ⊩ Sec4.avoidGamma (K h) (freeN I J G) (covR h) G.dim (Mbox h) η (xB γ J x) := by
    unfold Sec4.avoidGamma
    refine forces_iInf.2 fun p => forces_iInf.2 fun hp => forces_iInf.2 fun j =>
      forces_compl.2 fun y hy hm => hav p hp j y (le_trans hy.1 le_rfl) hm
  obtain ⟨c', hc', E, hEc, hEη, hE⟩ := Sec4.lemma4_ground_par (Sec4.repB γ J) (countablyClosed_C γ)
    (Sec4.LJ_iccc hS h.hJγ h.hJd) (free_countable h) (isCover h) (kccc h hS) η (xB γ J x)
    (top q) hy
  refine ⟨c', hc', E, hEc, hEη, fun a ha y hyc => hE a ha y hyc ?_⟩
  show y.val.val.2 ≤ Word.empty
  exact Word.le_def.2 ⟨fun _ => List.nil_prefix, fun _ _ => Finset.empty_subset _⟩

end RK

end Sec6

end

end OCA
