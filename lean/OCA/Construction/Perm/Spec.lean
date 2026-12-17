import OCA.Construction.Perm.Generic

/-!
# §4 (permutations): admissible permutations are automorphisms of the construction

By recursion on the stages, the legality of the entries, the order, word legality and the clique
statements are invariant under every admissible permutation (`PRelab.hinv`; the nodes of every
stage are invariant by definition of admissibility).  Hence an admissible permutation acts on
`C_α`, on `C_α * S_β` and on all Boolean values built from the atoms (the codes read the same
values after renaming), and the action commutes with restriction to initial segments.
-/

namespace OCA

open Classical Transport

noncomputable section

variable {α β β' : WithTop Th} {π σ : NodeEquiv}

/-- The listed nodes of a legal entry belong to the stage. -/
theorem listed_subset_of_legal {ξ : Th} {x : Datum} {p : Cond} (h : p ∈ (spec ξ).legal x) :
    x.listed ⊆ D ξ := by
  rw [spec_legal] at h
  split_ifs at h with h0
  · obtain ⟨-, rfl⟩ := h
    exact Set.empty_subset _
  · exact h.2.2.1

/-! ## The induction over the stages -/

theorem layer_inv_aux (ξ : Th) : ∀ (α : WithTop Th) (π : NodeEquiv), PRelab α π →
    (ξ : WithTop Th) < α →
    (∀ x p, p.map π ∈ (spec ξ).legal (x.map π) ↔ p ∈ (spec ξ).legal x) ∧
    (∀ x' x p, x.listed ⊆ D ξ →
      (p.map π ∈ (spec ξ).le (x'.map π) (x.map π) ↔ p ∈ (spec ξ).le x' x)) := by
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    have one : ∀ (α : WithTop Th) (π : NodeEquiv), PRelab α π → (ξ : WithTop Th) < α →
        (∀ x p, p ∈ (spec ξ).legal x → p.map π ∈ (spec ξ).legal (x.map π)) ∧
        (∀ x' x p, x.listed ⊆ D ξ → p ∈ (spec ξ).le x' x →
          p.map π ∈ (spec ξ).le (x'.map π) (x.map π)) := by
      intro α π h hξ
      have hH : HInv spec π ξ :=
        ⟨fun η hη n => h.mem_D_iff (lt_trans hη hξ) n,
          fun η _ x p hp => listed_subset_of_legal hp,
          fun η hη => (ih η (Th.coe_lt_coe.1 hη) α π h (lt_trans hη hξ)).1,
          fun η hη => (ih η (Th.coe_lt_coe.1 hη) α π h (lt_trans hη hξ)).2⟩
      have hcv : CvInv π (cliqueVal spec) ξ := cvInv_cliqueVal h.shape hH
      have hpred : ∀ t ∈ D ξ, (π.toEquiv t).pred = π.toEquiv '' t.pred :=
        fun t ht => h.pred t (mem_Dlt_of_mem_D ht hξ)
      have hD : ∀ n ∈ layerNodes spec ξ, π.toEquiv n ∈ layerNodes spec ξ := by
        intro n hn
        rw [← spec_nodes] at hn ⊢
        exact (h.mem_D_iff hξ n).2 hn
      have hpred' : ∀ t ∈ layerNodes spec ξ, (π.toEquiv t).pred = π.toEquiv '' t.pred := by
        intro t ht
        rw [← spec_nodes] at ht
        exact hpred t ht
      refine ⟨fun x p hp => ?_, fun x' x p hx hp => ?_⟩
      · rw [spec_eq ξ] at hp ⊢
        exact buildLayer_legal_map_of h.shape hH hcv hD hpred' hp
      · rw [spec_eq ξ] at hp ⊢
        exact buildLayer_le_map_of h.shape hH hcv (fun t ht => hpred t (hx ht)) hp
    intro α π h hξ
    obtain ⟨l1, e1⟩ := one α π h hξ
    obtain ⟨l2, e2⟩ := one α π.symm h.symm hξ
    refine ⟨fun x p => ⟨fun hp => ?_, l1 x p⟩, fun x' x p hx => ⟨fun hp => ?_, e1 x' x p hx⟩⟩
    · have := l2 _ _ hp
      rwa [Cond.map_symm_map, Datum.map_symm_map] at this
    · have hx' : (x.map π).listed ⊆ D ξ := by
        rintro _ ⟨n, hn, rfl⟩
        exact (h.mem_D_iff hξ n).2 (hx hn)
      have := e2 _ _ _ hx' hp
      rwa [Cond.map_symm_map, Datum.map_symm_map, Datum.map_symm_map] at this

/-! ## Admissible permutations act on the construction -/

namespace PRelab

/-- The stages below `α` are invariant. -/
theorem hinv (h : PRelab α π) : HInv spec π α :=
  ⟨fun _η hη n => h.mem_D_iff hη n, fun _η _ _x _p hp => listed_subset_of_legal hp,
    fun η hη => (layer_inv_aux η α π h hη).1, fun η hη => (layer_inv_aux η α π h hη).2⟩

theorem cvInv (h : PRelab α π) : CvInv π (cliqueVal spec) α := cvInv_cliqueVal h.shape h.hinv

/-- The data for the action on `C_β * S_β'`. -/
theorem ctx (h : PRelab α π) (hβ : β ≤ α) (hβ' : β' ≤ α) :
    Ctx spec (cliqueVal spec) π β β' :=
  ⟨h.shape, h.hinv.mono hβ, h.hinv.mono hβ', h.cvInv.mono hβ'⟩

/-- The automorphism of `C_β * S_β'` induced by an admissible permutation. -/
def pmap (h : PRelab α π) (hβ : β ≤ α) (hβ' : β' ≤ α) : Pt β β' ≃o Pt β β' :=
  (h.ctx hβ hβ').ptMap

theorem Cs_iff (h : PRelab α π) (hβ : β ≤ α) (p : Cond) : p.map π ∈ Cs β ↔ p ∈ Cs β :=
  (h.hinv.mono hβ).Cset_map p

theorem Cle_iff (h : PRelab α π) (hβ : β ≤ α) (p q : Cond) :
    Cle β (p.map π) (q.map π) ↔ Cle β p q :=
  (h.hinv.mono hβ).CLe_map p q

theorem Sok_iff (h : PRelab α π) (hβ : β ≤ α) (w : Word) (p : Cond) :
    p.map π ∈ Sok β (w.map π) ↔ p ∈ Sok β w :=
  inSWith_map h.shape (h.hinv.mono hβ) (h.cvInv.mono hβ) w p

/-! ### Atoms and code values -/

theorem filledAtom_image (h : PRelab α π) (hβ : β ≤ α) (hβ' : β' ≤ α) (γ : Th) (t : Node)
    (ξ : Om1) :
    h.pmap hβ hβ' '' (filledAtom γ t ξ : Set (Pt β β')) = filledAtom γ (π.toEquiv t) ξ :=
  (h.ctx hβ hβ').filledAtom_image γ t ξ

theorem slotBits_map (h : PRelab α π) (hβ : β ≤ α) (hβ' : β' ≤ α) (γ : Th) (t : Node)
    (ξ : Om1) :
    mapBits (h.pmap hβ hβ') (slotBits γ t ξ : Bits (Pt β β')) = slotBits γ (π.toEquiv t) ξ :=
  (h.ctx hβ hβ').slotBits_map γ t ξ

/-! ### Histories agreeing with the construction below `γ` -/

/-- A history agreeing with the construction below `γ` is invariant below `γ`. -/
theorem hinv_of_agree (h : PRelab α π) {γ : WithTop Th} (hγ : γ ≤ α) {H : Th → LayerSpec}
    (hH : Agree H spec γ) : HInv H π γ where
  nodes η hη n := by
    rw [hH η hη]
    exact h.hinv.nodes η (lt_of_lt_of_le hη hγ) n
  listed η hη x p hp := by
    rw [hH η hη] at hp ⊢
    exact h.hinv.listed η (lt_of_lt_of_le hη hγ) x p hp
  legal η hη x p := by
    rw [hH η hη]
    exact h.hinv.legal η (lt_of_lt_of_le hη hγ) x p
  le η hη x' x p hx := by
    rw [hH η hη] at hx ⊢
    exact h.hinv.le η (lt_of_lt_of_le hη hγ) x' x p hx

/-- The action on `C_γ * S_γ` built from such a history. -/
theorem ctx_of_agree (h : PRelab α π) {γ : WithTop Th} (hγ : γ ≤ α) {H : Th → LayerSpec}
    (hH : Agree H spec γ) : Ctx H (cliqueVal H) π γ γ :=
  ⟨h.shape, h.hinv_of_agree hγ hH, h.hinv_of_agree hγ hH,
    cvInv_cliqueVal h.shape (h.hinv_of_agree hγ hH)⟩

/-- `(p, w) ⊩ x ∈ F` in `C_γ * S_γ` is transported. -/
theorem forcesPair_memF_iff (h : PRelab α π) {γ : Th} (hγ : (γ : WithTop Th) ≤ α)
    {H : Th → LayerSpec} (hH : Agree H spec γ) (F : CCode) (x : ℕ → PCode) (p : Cond)
    (w : Word) :
    (∃ hm : (p.map π, w.map π) ∈ PSet H (cliqueVal H) γ γ, (⟨(p.map π, w.map π), hm⟩ : PG H γ) ⊩
      (memF wordAtom (F.map π) (fun i => codeBits ((x i).map π))).val) ↔
    (∃ hm : (p, w) ∈ PSet H (cliqueVal H) γ γ, (⟨(p, w), hm⟩ : PG H γ) ⊩
      (memF wordAtom F (fun i => codeBits (x i))).val) := by
  have cx := h.ctx_of_agree hγ hH
  rw [← cx.roMap_memF_codes]
  constructor
  · rintro ⟨hm, hf⟩
    refine ⟨(cx.PSet_map p w).1 hm, ?_⟩
    rw [← forces_roMap_apply cx.ptMap]
    exact hf
  · rintro ⟨hm, hf⟩
    refine ⟨(cx.PSet_map p w).2 hm, ?_⟩
    rw [← forces_roMap_apply cx.ptMap] at hf
    exact hf

end PRelab

namespace Relab

theorem refl : Relab NodeEquiv.refl := PRelab.refl

theorem symm (h : Relab π) : Relab π.symm := PRelab.symm h

theorem trans (h : Relab π) (h' : Relab σ) : Relab (π.trans σ) := PRelab.trans h h'

end Relab

/-! ## Agreement below a stage -/

/-- Two shapes agreeing on the stages below `γ` have inverses agreeing there. -/
theorem symm_agree {γ : WithTop Th} (hπ : IsShape π) (_hσ : IsShape σ)
    (h : ∀ n : Node, (n.layer : WithTop Th) < γ → π.toEquiv n = σ.toEquiv n) :
    ∀ n : Node, (n.layer : WithTop Th) < γ → π.toEquiv.symm n = σ.toEquiv.symm n := by
  intro n hn
  have hm : ((π.toEquiv.symm n).layer : WithTop Th) < γ := by rw [hπ.symm_layer]; exact hn
  rw [eq_comm, Equiv.symm_apply_eq, ← h _ hm, Equiv.apply_symm_apply]

/-- Admissibility below `γ` only depends on the permutation on `D_{<γ}`. -/
theorem PRelab.congr_D {γ : WithTop Th} (h : PRelab γ π) (hσ : IsShape σ)
    (hag : ∀ n ∈ Dlt γ, π.toEquiv n = σ.toEquiv n) : PRelab γ σ where
  shape := hσ
  mem t ht := by
    rw [← hag t ht]
    exact h.mem t ht
  mem_symm t ht := by
    have hm : π.toEquiv.symm t ∈ Dlt γ := h.mem_symm t ht
    have : σ.toEquiv.symm t = π.toEquiv.symm t := by
      rw [Equiv.symm_apply_eq, ← hag _ hm, Equiv.apply_symm_apply]
    rw [this]
    exact hm
  pred t ht := by
    rw [← hag t ht, h.pred t ht]
    obtain ⟨hl, hD⟩ := OCA.mem_Dlt_iff.1 ht
    refine Set.image_congr fun n hn => hag n ?_
    exact nodesBelow_subset_of_le hl.le (pred_subset_Dlt hD hn)

/-- Admissibility below `γ` only depends on the permutation below `γ`. -/
theorem PRelab.congr {γ : WithTop Th} (h : PRelab γ π) (hσ : IsShape σ)
    (hag : ∀ n : Node, (n.layer : WithTop Th) < γ → π.toEquiv n = σ.toEquiv n) : PRelab γ σ :=
  h.congr_D hσ fun n hn => hag n (layer_lt_of_mem_Dlt hn)

end

end OCA
