import OCA.Construction.Perm.Shape

/-!
# PROOF.md §3 (置换): invariance of the derived objects of a history

For a history `H` (the layers computed so far) and a bijection of nodes `π` under which the layers
of `H` below `β` are invariant (`HInv H π β`), every object derived from `H` below `β` is invariant:
the conditions and the order of `C_β` (`HInv.ctMap`), the two-step preorders `C_α * S_β`
(`Ctx.ptMap`, given an invariant clique valuation), the atoms, the Boolean values of the code
statements, the forcing statements over `1_S`, and the legality and strengthening relations of the
next layer.  The clique valuation of `H` is invariant as well (`cliqueVal_map`).
-/

namespace OCA

open Classical Transport

set_option linter.unusedSectionVars false

noncomputable section

variable {H : Th → LayerSpec} {π : NodeEquiv}

/-! ## Regular open sets -/

theorem roMap_meets {P P' : Type} [Preorder P] [Preorder P'] (e : P ≃o P') (A : Set P) :
    roMap e (BForm.meets A).val = (BForm.meets (e '' A)).val := by
  rw [← val_bmap]
  rfl

theorem roMap_eqF {P P' : Type} [Preorder P] [Preorder P'] (e : P ≃o P') (x x' : Bits P) :
    roMap e (eqF x x').val = (eqF (mapBits e x) (mapBits e x')).val := by
  rw [← val_bmap, bmap_eqF]

theorem roMap_adjF {P P' : Type} [Preorder P] [Preorder P'] (e : P ≃o P') (x x' : Bits P) :
    roMap e (adjF x x').val = (adjF (mapBits e x) (mapBits e x')).val := by
  rw [← val_bmap, bmap_adjF]

/-! ## Invariant histories -/

/-- The layers of `H` below `β` are invariant under `π`. -/
structure HInv (H : Th → LayerSpec) (π : NodeEquiv) (β : WithTop Th) : Prop where
  nodes : ∀ η : Th, (η : WithTop Th) < β → ∀ n, π.toEquiv n ∈ (H η).nodes ↔ n ∈ (H η).nodes
  legal : ∀ η : Th, (η : WithTop Th) < β → ∀ x p,
    p.map π ∈ (H η).legal (x.map π) ↔ p ∈ (H η).legal x
  le : ∀ η : Th, (η : WithTop Th) < β → ∀ x' x p,
    p.map π ∈ (H η).le (x'.map π) (x.map π) ↔ p ∈ (H η).le x' x

namespace HInv

variable {β γ : WithTop Th}

theorem mono (h : HInv H π β) (hγ : γ ≤ β) : HInv H π γ :=
  ⟨fun η hη => h.nodes η (lt_of_lt_of_le hη hγ), fun η hη => h.legal η (lt_of_lt_of_le hη hγ),
    fun η hη => h.le η (lt_of_lt_of_le hη hγ)⟩

theorem symm (h : HInv H π β) : HInv H π.symm β where
  nodes η hη n := by
    have := h.nodes η hη (π.toEquiv.symm n)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  legal η hη x p := by
    have := h.legal η hη (x.map π.symm) (p.map π.symm)
    rw [Cond.map_map_symm, LDatum.map_map_symm] at this
    exact this.symm
  le η hη x' x p := by
    have := h.le η hη (x'.map π.symm) (x.map π.symm) (p.map π.symm)
    rw [Cond.map_map_symm, LDatum.map_map_symm, LDatum.map_map_symm] at this
    exact this.symm

theorem mem_nodesBelow_map (h : HInv H π β) (n : Node) :
    π.toEquiv n ∈ nodesBelow H β ↔ n ∈ nodesBelow H β := by
  constructor
  · rintro ⟨η, hη, hn⟩
    exact ⟨η, hη, (h.nodes η hη n).1 hn⟩
  · rintro ⟨η, hη, hn⟩
    exact ⟨η, hη, (h.nodes η hη n).2 hn⟩

theorem image_subset_nodesBelow_iff (h : HInv H π β) (S : Set Node) :
    π.toEquiv '' S ⊆ nodesBelow H β ↔ S ⊆ nodesBelow H β := by
  constructor
  · intro hS n hn
    exact (h.mem_nodesBelow_map n).1 (hS ⟨n, hn, rfl⟩)
  · rintro hS _ ⟨n, hn, rfl⟩
    exact (h.mem_nodesBelow_map n).2 (hS hn)

theorem Cset_map (h : HInv H π β) (p : Cond) : p.map π ∈ Cset H β ↔ p ∈ Cset H β := by
  show (p.map π).Small ∧ (∀ η : Th, ¬ (η : WithTop Th) < β → (p.map π) η = LDatum.empty) ∧
      (∀ η : Th, (η : WithTop Th) < β → (p.map π).restrict η ∈ (H η).legal ((p.map π) η)) ↔
    p.Small ∧ (∀ η : Th, ¬ (η : WithTop Th) < β → p η = LDatum.empty) ∧
      (∀ η : Th, (η : WithTop Th) < β → p.restrict η ∈ (H η).legal (p η))
  rw [Cond.small_map]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · refine forall_congr' fun η => forall_congr' fun _ => ?_
    rw [Cond.map_apply, LDatum.map_eq_empty]
  · refine forall_congr' fun η => forall_congr' fun hη => ?_
    rw [← Cond.restrict_map, Cond.map_apply]
    exact h.legal η hη _ _

theorem Rle_map (h : HInv H π β) (p q : Cond) :
    Rle H β (p.map π) (q.map π) ↔ Rle H β p q := by
  unfold Rle
  refine forall_congr' fun η => forall_congr' fun hη => ?_
  rw [← Cond.restrict_map, Cond.map_apply, Cond.map_apply]
  exact h.le η hη _ _ _

/-- The action on `C_β`. -/
def ctFun (h : HInv H π β) (x : CT H β) : CT H β := ⟨x.val.map π, (h.Cset_map x.val).2 x.mem⟩

theorem ctFun_le (h : HInv H π β) {x y : CT H β} (hxy : x ≤ y) : h.ctFun x ≤ h.ctFun y := by
  rw [CT.le_def] at hxy ⊢
  exact Relation.ReflTransGen.lift h.ctFun (fun a b hab => (h.Rle_map a.val b.val).2 hab) _ _ hxy

end HInv

theorem CT.ext_val {β : WithTop Th} {x y : CT H β} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

namespace HInv

variable {β : WithTop Th}

theorem ctFun_symm_ctFun (h : HInv H π β) (x : CT H β) : h.symm.ctFun (h.ctFun x) = x :=
  CT.ext_val (Cond.map_symm_map π x.val)

theorem ctFun_ctFun_symm (h : HInv H π β) (x : CT H β) : h.ctFun (h.symm.ctFun x) = x :=
  CT.ext_val (Cond.map_map_symm π x.val)

/-- The automorphism of `C_β` induced by `π`. -/
def ctMap (h : HInv H π β) : CT H β ≃o CT H β where
  toFun := h.ctFun
  invFun := h.symm.ctFun
  left_inv := h.ctFun_symm_ctFun
  right_inv := h.ctFun_ctFun_symm
  map_rel_iff' := by
    intro a b
    constructor
    · intro hab
      have := h.symm.ctFun_le hab
      change h.symm.ctFun (h.ctFun a) ≤ h.symm.ctFun (h.ctFun b) at this
      rwa [h.ctFun_symm_ctFun, h.ctFun_symm_ctFun] at this
    · exact h.ctFun_le

@[simp] theorem ctMap_val (h : HInv H π β) (x : CT H β) : (h.ctMap x).val = x.val.map π := rfl

@[simp] theorem ctMap_symm_val (h : HInv H π β) (x : CT H β) :
    (h.ctMap.symm x).val = x.val.map π.symm := rfl

theorem CLe_map (h : HInv H π β) (p q : Cond) :
    CLe H β (p.map π) (q.map π) ↔ CLe H β p q := by
  constructor
  · rintro ⟨hp, hq, hpq⟩
    have hp' := (h.Cset_map p).1 hp
    have hq' := (h.Cset_map q).1 hq
    exact ⟨hp', hq', (h.ctMap.le_iff_le (x := ⟨p, hp'⟩) (y := ⟨q, hq'⟩)).1 hpq⟩
  · rintro ⟨hp, hq, hpq⟩
    exact ⟨(h.Cset_map p).2 hp, (h.Cset_map q).2 hq, h.ctFun_le hpq⟩

end HInv

/-! ## Clique valuations and the two-step preorders -/

/-- Invariance of a clique valuation at the `R` layers below `β`. -/
def CvInv (π : NodeEquiv) (cv : Th → Word → Set (Cond × Word)) (β : WithTop Th) : Prop :=
  ∀ ρ : Th, ρ.IsR → (ρ : WithTop Th) < β → ∀ w p v,
    (p.map π, v.map π) ∈ cv ρ (w.map π) ↔ (p, v) ∈ cv ρ w

theorem CvInv.symm {cv : Th → Word → Set (Cond × Word)} {β : WithTop Th} (h : CvInv π cv β) :
    CvInv π.symm cv β := by
  intro ρ hR hρ w p v
  have := h ρ hR hρ (w.map π.symm) (p.map π.symm) (v.map π.symm)
  rw [Cond.map_map_symm, Word.map_map_symm, Word.map_map_symm] at this
  exact this.symm

theorem CvInv.mono {cv : Th → Word → Set (Cond × Word)} {β γ : WithTop Th} (h : CvInv π cv β)
    (hγ : γ ≤ β) : CvInv π cv γ :=
  fun ρ hR hρ => h ρ hR (lt_of_lt_of_le hρ hγ)

/-- The data making the action on `C_α * S_β` well defined. -/
structure Ctx (H : Th → LayerSpec) (cv : Th → Word → Set (Cond × Word)) (π : NodeEquiv)
    (α β : WithTop Th) : Prop where
  shape : IsShape π
  hα : HInv H π α
  hβ : HInv H π β
  cv : CvInv π cv β

theorem inSWith_map {cv : Th → Word → Set (Cond × Word)} {β : WithTop Th} (hS : IsShape π)
    (hβ : HInv H π β) (hcv : CvInv π cv β) (w : Word) (p : Cond) :
    p.map π ∈ inSWith H cv β (w.map π) ↔ p ∈ inSWith H cv β w := by
  show (w.map π).Fin ∧ (w.map π).supp ⊆ nodesBelow H β ∧
      (∀ r n, (w.map π).fin r n ≠ ∅ → r.IsRNode) ∧
      (∀ ρ : Th, ρ.IsR → (ρ : WithTop Th) < β → (w.map π).atLayer ρ ≠ Word.empty →
        ((p.map π).restrict ρ.succ, (w.map π).below ρ) ∈ cv ρ (w.map π)) ↔
    w.Fin ∧ w.supp ⊆ nodesBelow H β ∧ (∀ r n, w.fin r n ≠ ∅ → r.IsRNode) ∧
      (∀ ρ : Th, ρ.IsR → (ρ : WithTop Th) < β → w.atLayer ρ ≠ Word.empty →
        (p.restrict ρ.succ, w.below ρ) ∈ cv ρ w)
  rw [Word.fin_map, Word.supp_map, hβ.image_subset_nodesBelow_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ (forall_congr' fun ρ =>
    forall_congr' fun hR => forall_congr' fun hρ => ?_)))
  · constructor
    · intro h r n hr
      have h' := h (π.toEquiv r) n (by rw [Word.map_fin, Equiv.symm_apply_apply]; exact hr)
      exact (hS.isRNode_iff r).1 h'
    · intro h r n hr
      rw [Word.map_fin] at hr
      exact (hS.symm.isRNode_iff r).1 (h _ n hr)
  · rw [Word.atLayer_map hS, Ne, Word.map_eq_empty, ← Cond.restrict_map, Word.below_map hS,
      hcv ρ hR hρ]

namespace Ctx

variable {cv : Th → Word → Set (Cond × Word)} {α β : WithTop Th}

theorem symm (c : Ctx H cv π α β) : Ctx H cv π.symm α β :=
  ⟨c.shape.symm, c.hα.symm, c.hβ.symm, c.cv.symm⟩

theorem PSet_map (c : Ctx H cv π α β) (p : Cond) (w : Word) :
    (p.map π, w.map π) ∈ PSet H cv α β ↔ (p, w) ∈ PSet H cv α β :=
  and_congr (c.hα.Cset_map p) (inSWith_map c.shape c.hβ c.cv w p)

/-- The action on `C_α * S_β`. -/
def ptFun (c : Ctx H cv π α β) (x : PT H cv α β) : PT H cv α β :=
  ⟨(x.val.1.map π, x.val.2.map π), (c.PSet_map x.val.1 x.val.2).2 x.mem⟩

theorem ptFun_le (c : Ctx H cv π α β) {x y : PT H cv α β} (hxy : x ≤ y) :
    c.ptFun x ≤ c.ptFun y :=
  ⟨c.hα.ctFun_le hxy.1, Word.map_le_map_of_le π hxy.2⟩

theorem _root_.OCA.PT.ext' {x y : PT H cv α β} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

theorem ptFun_symm_ptFun (c : Ctx H cv π α β) (x : PT H cv α β) :
    c.symm.ptFun (c.ptFun x) = x :=
  PT.ext' (Prod.ext (Cond.map_symm_map π x.val.1) (Word.map_symm_map π x.val.2))

theorem ptFun_ptFun_symm (c : Ctx H cv π α β) (x : PT H cv α β) :
    c.ptFun (c.symm.ptFun x) = x :=
  PT.ext' (Prod.ext (Cond.map_map_symm π x.val.1) (Word.map_map_symm π x.val.2))

/-- The automorphism of `C_α * S_β` induced by `π`. -/
def ptMap (c : Ctx H cv π α β) : PT H cv α β ≃o PT H cv α β where
  toFun := c.ptFun
  invFun := c.symm.ptFun
  left_inv := c.ptFun_symm_ptFun
  right_inv := c.ptFun_ptFun_symm
  map_rel_iff' := by
    intro a b
    constructor
    · intro hab
      have := c.symm.ptFun_le hab
      change c.symm.ptFun (c.ptFun a) ≤ c.symm.ptFun (c.ptFun b) at this
      rwa [c.ptFun_symm_ptFun, c.ptFun_symm_ptFun] at this
    · exact c.ptFun_le

@[simp] theorem ptMap_val (c : Ctx H cv π α β) (x : PT H cv α β) :
    (c.ptMap x).val = (x.val.1.map π, x.val.2.map π) := rfl

@[simp] theorem ptMap_symm_val (c : Ctx H cv π α β) (x : PT H cv α β) :
    (c.ptMap.symm x).val = (x.val.1.map π.symm, x.val.2.map π.symm) := rfl

/-! ### Atoms -/

theorem wordAtom_image (c : Ctx H cv π α β) (w : Word) :
    c.ptMap '' (wordAtom w : Set (PT H cv α β)) = wordAtom (w.map π) := by
  rw [OrderIso.image_eq_preimage_symm]
  ext x
  show (c.ptMap.symm x).val.2 ≤ w ↔ x.val.2 ≤ w.map π
  rw [ptMap_symm_val, ← Word.map_le_map π, Word.map_map_symm]

theorem condAtom_image (c : Ctx H cv π α β) (p : Cond) :
    c.ptMap '' (condAtom p : Set (PT H cv α β)) = condAtom (p.map π) := by
  rw [OrderIso.image_eq_preimage_symm]
  ext x
  show CLe H α (c.ptMap.symm x).val.1 p ↔ CLe H α x.val.1 (p.map π)
  rw [ptMap_symm_val, ← c.hα.CLe_map, Cond.map_map_symm]

theorem codeBits_map (c : Ctx H cv π α β) (y : PCode) :
    mapBits c.ptMap (codeBits y : Bits (PT H cv α β)) = codeBits (y.map π) := by
  unfold codeBits
  rw [mapBits_bits]
  have : (fun w => c.ptMap '' (wordAtom w : Set (PT H cv α β))) = wordAtom ∘ Word.map π :=
    funext fun w => c.wordAtom_image w
  rw [this, PtCode.bits_comp]
  rfl

theorem inAAtom_image (c : Ctx H cv π α β) (ρ : Th) (r : Node) (ξ : Om1) :
    c.ptMap '' (inAAtom ρ r ξ : Set (PT H cv α β)) = inAAtom ρ (π.toEquiv r) ξ := by
  rw [OrderIso.image_eq_preimage_symm]
  ext x
  show r ∈ ((c.ptMap.symm x).val.1 ρ).r.nodes ∧ ξ < ((c.ptMap.symm x).val.1 ρ).r.height ∧
      ((c.ptMap.symm x).val.1 ρ).r.str r ξ = true ↔
    π.toEquiv r ∈ (x.val.1 ρ).r.nodes ∧ ξ < (x.val.1 ρ).r.height ∧
      (x.val.1 ρ).r.str (π.toEquiv r) ξ = true
  rw [ptMap_symm_val]
  dsimp only
  rw [Cond.map_apply, LDatum.map_r, RData.map_nodes, RData.map_height,
    RData.map_str, NodeEquiv.symm_toEquiv, Equiv.symm_symm, Equiv.image_eq_preimage_symm,
    Equiv.symm_symm]
  rfl

theorem filledAtom_image (c : Ctx H cv π α β) (γ : Th) (t : Node) (ξ : Om1) :
    c.ptMap '' (filledAtom γ t ξ : Set (PT H cv α β)) = filledAtom γ (π.toEquiv t) ξ := by
  rw [OrderIso.image_eq_preimage_symm]
  ext x
  show ((c.ptMap.symm x).val.1 γ).t.stem t ξ ≠ none ↔ (x.val.1 γ).t.stem (π.toEquiv t) ξ ≠ none
  rw [ptMap_symm_val]
  dsimp only
  rw [Cond.map_apply, LDatum.map_t, TData.map_stem, NodeEquiv.symm_toEquiv,
    Equiv.symm_symm, Ne, Option.map_eq_none_iff]

theorem slotBits_map (c : Ctx H cv π α β) (γ : Th) (t : Node) (ξ : Om1) :
    mapBits c.ptMap (slotBits γ t ξ : Bits (PT H cv α β)) = slotBits γ (π.toEquiv t) ξ := by
  funext n b
  show c.ptMap '' slotBits γ t ξ n b = slotBits γ (π.toEquiv t) ξ n b
  rw [OrderIso.image_eq_preimage_symm]
  ext x
  show (∃ y : PCode, ((c.ptMap.symm x).val.1 γ).t.stem t ξ = some y ∧
        ∃ w, (n, b, w) ∈ y.entries ∧ (c.ptMap.symm x).val.2 ≤ w) ↔
      ∃ y : PCode, (x.val.1 γ).t.stem (π.toEquiv t) ξ = some y ∧
        ∃ w, (n, b, w) ∈ y.entries ∧ x.val.2 ≤ w
  rw [ptMap_symm_val]
  dsimp only
  rw [Cond.map_apply, LDatum.map_t, TData.map_stem, NodeEquiv.symm_toEquiv,
    Equiv.symm_symm]
  constructor
  · rintro ⟨y, hy, w, hw, hle⟩
    rw [Option.map_eq_some_iff] at hy
    obtain ⟨y0, hy0, rfl⟩ := hy
    obtain ⟨⟨n', b', w0⟩, hw0, he⟩ := hw
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    refine ⟨y0, hy0, w0, hw0, ?_⟩
    rwa [Word.map_le_map] at hle
  · rintro ⟨y0, hy0, w0, hw0, hle⟩
    refine ⟨y0.map π.symm, by rw [hy0]; rfl, w0.map π.symm, ⟨(n, b, w0), hw0, rfl⟩, ?_⟩
    exact Word.map_le_map_of_le π.symm hle

/-! ### Boolean values -/

theorem roMap_memF (c : Ctx H cv π α β) (F : CCode) (x : ℕ → Bits (PT H cv α β)) :
    roMap c.ptMap (memF wordAtom F x).val =
      (memF wordAtom (F.map π) (fun i => mapBits c.ptMap (x i))).val := by
  rw [← val_bmap, bmap_memF]
  have : (fun w => c.ptMap '' (wordAtom w : Set (PT H cv α β))) = wordAtom ∘ Word.map π :=
    funext fun w => c.wordAtom_image w
  rw [this, memF_comp]
  rfl

theorem roMap_eqColorF (c : Ctx H cv π α β) (F F' : CCode) :
    roMap c.ptMap (eqColorF (wordAtom : Word → Set (PT H cv α β)) F F').val =
      (eqColorF wordAtom (F.map π) (F'.map π)).val := by
  rw [← val_bmap, bmap_eqColorF]
  have : (fun w => c.ptMap '' (wordAtom w : Set (PT H cv α β))) = wordAtom ∘ Word.map π :=
    funext fun w => c.wordAtom_image w
  rw [this, eqColorF_comp]
  rfl

theorem mem_val_image_roMap (c : Ctx H cv π α β) (φ : RO (PT H cv α β)) (p : Cond) (v : Word) :
    (p.map π, v.map π) ∈ PT.val '' (roMap c.ptMap φ).carrier ↔ (p, v) ∈ PT.val '' φ.carrier := by
  constructor
  · rintro ⟨x, hx, hxv⟩
    refine ⟨c.ptMap.symm x, hx, ?_⟩
    rw [ptMap_symm_val, hxv]
    simp
  · rintro ⟨x, hx, hxv⟩
    refine ⟨c.ptMap x, ?_, ?_⟩
    · show c.ptMap.symm (c.ptMap x) ∈ φ.carrier
      rw [OrderIso.symm_apply_apply]
      exact hx
    · rw [ptMap_val, hxv]

end Ctx

/-! ## Forcing over `1_S` -/

namespace Ctx

variable {γ : Th}

theorem forcedOne_map (c : Ctx H (cliqueVal H) π γ γ) (φ : RO (PG H γ)) (p : Cond) :
    p.map π ∈ forcedOne H γ (roMap c.ptMap φ) ↔ p ∈ forcedOne H γ φ := by
  constructor
  · rintro ⟨h, hf⟩
    have h0 : (p, Word.empty) ∈ PSet H (cliqueVal H) γ γ := (c.PSet_map p Word.empty).1 h
    refine ⟨h0, ?_⟩
    rw [← forces_roMap_apply c.ptMap]
    exact hf
  · rintro ⟨h, hf⟩
    refine ⟨(c.PSet_map p Word.empty).2 h, ?_⟩
    rw [← forces_roMap_apply c.ptMap] at hf
    exact hf

theorem forcedOneRO_map (c : Ctx H (cliqueVal H) π γ γ) (φ : RO (PG H γ)) :
    roMap c.hα.ctMap (forcedOneRO H γ φ) = forcedOneRO H γ (roMap c.ptMap φ) := by
  unfold forcedOneRO
  rw [roMap_reg]
  congr 1
  ext x
  rw [OrderIso.image_eq_preimage_symm]
  show (c.hα.ctMap.symm x).val ∈ forcedOne H γ φ ↔ x.val ∈ forcedOne H γ (roMap c.ptMap φ)
  rw [HInv.ctMap_symm_val, ← c.forcedOne_map φ (x.val.map π.symm), Cond.map_map_symm]

theorem inXRO_map (c : Ctx H (cliqueVal H) π γ γ) (τ : TypeData) (x : Bits (PG H γ)) :
    roMap c.ptMap (inXRO H γ τ x) = inXRO H γ (τ.map π) (mapBits c.ptMap x) := by
  unfold inXRO
  rw [TypeData.map_tab, iSup_image]
  simp only [roMap_iSup, roMap_inf, roMap_meets, condAtom_image, wordAtom_image, roMap_eqF,
    codeBits_map, TypeData.entryMap_apply]

theorem inXtRO_map (c : Ctx H (cliqueVal H) π γ γ) {t : Node}
    (ht : typeOf (π.toEquiv t) = (typeOf t).map (TypeData.map π)) (x : Bits (PG H γ)) :
    roMap c.ptMap (inXtRO H γ t x) = inXtRO H γ (π.toEquiv t) (mapBits c.ptMap x) := by
  unfold inXtRO
  rw [ht]
  rcases Option.eq_none_or_eq_some (typeOf t) with h | ⟨τ, h⟩ <;> rw [h]
  · exact roMap_bot _
  · exact c.inXRO_map τ x

end Ctx

/-! ## The `T` layers -/

section TLayer

variable {γ : Th}

theorem NewSlots_map (x' x : TData) (e : Finset ℕ) (par : ℕ → Node) (ξs : ℕ → Om1) :
    NewSlots (x'.map π) (x.map π) e (π.toEquiv ∘ par) ξs ↔ NewSlots x' x e par ξs := by
  unfold NewSlots
  refine and_congr (forall_congr' fun i => forall_congr' fun _ => ?_)
    (forall_congr' fun i => forall_congr' fun _ => forall_congr' fun i' => forall_congr' fun _ =>
      forall_congr' fun _ => ?_)
  · rw [TData.map_height, TData.map_height, Function.comp_apply, TData.map_stem_apply, Ne,
      Option.map_eq_none_iff]
  · simp only [Function.comp_apply, ne_eq, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq]

theorem tupleCodes_map (x' : TData) (par : ℕ → Node) (ξs : ℕ → Om1) :
    tupleCodes (x'.map π) (π.toEquiv ∘ par) ξs = fun i => (tupleCodes x' par ξs i).map π := by
  funext i
  unfold tupleCodes
  rw [Function.comp_apply, TData.map_stem_apply]
  rcases Option.eq_none_or_eq_some (x'.stem (par i) (ξs i)) with h | ⟨y, h⟩ <;> rw [h]
  · exact (PCode.empty_map π).symm
  · rfl

theorem tRules_map (c : Ctx H (cliqueVal H) π γ γ) (x' x : TData) :
    roMap c.hα.ctMap (tRules H γ x' x) = tRules H γ (x'.map π) (x.map π) := by
  unfold tRules
  rw [roMap_iInf, TData.map_side, iInf_image]
  refine iInf_congr fun s => ?_
  rw [roMap_iInf]
  refine iInf_congr fun _ => ?_
  rw [roMap_inf]
  congr 1
  · rw [roMap_iInf]
    refine iInf_congr fun ξs => ?_
    rw [roMap_iInf]
    refine iInf_congr_Prop (NewSlots_map x' x s.d s.par ξs).symm fun _ => ?_
    beta_reduce
    have hcodes : (fun i => codeBits (tupleCodes (x'.map π) (π.toEquiv ∘ s.par) ξs i)) =
        (fun i => mapBits c.ptMap (codeBits (tupleCodes x' s.par ξs i) : Bits (PG H γ))) := by
      rw [tupleCodes_map]
      funext i
      rw [c.codeBits_map]
    rw [c.forcedOneRO_map, roMap_compl, c.roMap_memF]
    erw [hcodes]
    try rfl
  · rw [roMap_iInf]
    refine iInf_congr fun e => ?_
    rw [roMap_iInf]
    refine iInf_congr fun _ => ?_
    rw [roMap_iInf]
    refine iInf_congr fun _ => ?_
    rw [roMap_iInf]
    refine iInf_congr fun ξs => ?_
    rw [roMap_iInf]
    refine iInf_congr_Prop (NewSlots_map x' x e s.par ξs).symm fun _ => ?_
    rw [roMap_iSup, TData.map_side, iSup_image]
    refine iSup_congr fun s' => ?_
    rw [roMap_iSup]
    refine iSup_congr fun _ => ?_
    rw [roMap_iSup]
    refine iSup_congr_Prop ?_ fun _ => ?_
    · show s'.d = s.d \ e ∧ (∀ i ∈ s.d \ e, s'.par i = s.par i) ↔
        s'.d = s.d \ e ∧ ∀ i ∈ s.d \ e, π.toEquiv (s'.par i) = π.toEquiv (s.par i)
      simp only [EmbeddingLike.apply_eq_iff_eq]
    · beta_reduce
      have hsec : CCode.map π (ColorCode.sec s.F e (tupleCodes x' s.par ξs)) =
          ColorCode.sec (s.F.map π) e (tupleCodes (x'.map π) (π.toEquiv ∘ s.par) ξs) := by
        rw [CCode.map_sec, tupleCodes_map]
      rw [c.forcedOneRO_map, c.roMap_eqColorF, hsec]
      try rfl

theorem tLegal_map_of (c : Ctx H (cliqueVal H) π γ γ) {Dγ : Set Node}
    (hD : ∀ n ∈ Dγ, π.toEquiv n ∈ Dγ)
    (htype : ∀ t ∈ Dγ, typeOf (π.toEquiv t) = (typeOf t).map (TypeData.map π)) {x : LDatum}
    {p : Cond} (hp : p ∈ tLegal H γ Dγ x) : p.map π ∈ tLegal H γ Dγ (x.map π) := by
  obtain ⟨hC, hr, hs, hpar, hstem, hside⟩ := hp
  refine ⟨(c.hα.Cset_map p).2 hC, ?_, (TData.small_map π).2 hs, ?_, ?_, ?_⟩
  · show x.r.map π = RData.empty
    rw [hr, RData.empty_map]
  · rintro _ ⟨n, hn, rfl⟩
    exact hD n (hpar hn)
  · intro t ξ y hy
    obtain ⟨u, rfl⟩ : ∃ u, t = π.toEquiv u := ⟨π.toEquiv.symm t, by simp⟩
    change (x.t.map π).stem (π.toEquiv u) ξ = some y at hy
    rw [TData.map_stem_apply, Option.map_eq_some_iff] at hy
    obtain ⟨y0, hy0, rfl⟩ := hy
    obtain ⟨hn, hf⟩ := hstem u ξ y0 hy0
    have huD : u ∈ Dγ := hpar (hs.2.2.1 u ξ (by rw [hy0]; exact Option.some_ne_none _)).1
    refine ⟨?_, ?_⟩
    · rw [PCode.nodes_map, imageOf_map (htype u huD)]
      exact Set.image_mono hn
    · rw [← c.codeBits_map, ← c.inXtRO_map (htype u huD)]
      exact (c.forcedOne_map _ p).2 hf
  · rintro _ ⟨s, hs', rfl⟩
    obtain ⟨hne, hpars, hdim, hnodes, hclos⟩ := hside s hs'
    refine ⟨hne, fun i => ⟨s.par i, hpars i, rfl⟩, ?_, ?_, ?_⟩
    · show (s.F.map π).dim = s.d
      rw [CCode.dim_map]
      exact hdim
    · show (s.F.map π).nodes ⊆ _
      rw [CCode.nodes_map, c.hα.image_subset_nodesBelow_iff]
      exact hnodes
    · intro e he hes σ' τ' hcr
      exact ⟨⟨e, s.par, .dop s.F e σ'.toStem τ'.toStem⟩, hclos e he hes σ' τ' hcr, rfl⟩

theorem tLe_map_of (c : Ctx H (cliqueVal H) π γ γ) {x' x : LDatum} {p : Cond}
    (hp : p ∈ tLe H γ x' x) : p.map π ∈ tLe H γ (x'.map π) (x.map π) := by
  obtain ⟨hC, hpar, hh, hstem, hside, hf⟩ := hp
  refine ⟨(c.hα.Cset_map p).2 hC, Set.image_mono hpar, hh, ?_, Set.image_mono hside, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩ ξ hξ
    show (x'.t.map π).stem (π.toEquiv t) ξ = (x.t.map π).stem (π.toEquiv t) ξ
    rw [TData.map_stem_apply, TData.map_stem_apply, hstem t ht ξ hξ]
  · have := (forces_roMap_apply c.hα.ctMap (tRules H γ x'.t x.t) ⟨p, hC⟩).2 hf
    rw [tRules_map c] at this
    exact this

end TLayer

/-! ## The `R` layers and the trivial layers -/

theorem rLegal_map_of {ξ : Th} (hH : HInv H π ξ) {Dξ : Set Node}
    (hD : ∀ n ∈ Dξ, π.toEquiv n ∈ Dξ) {x : LDatum} {p : Cond} (hp : p ∈ rLegal H ξ Dξ x) :
    p.map π ∈ rLegal H ξ Dξ (x.map π) := by
  obtain ⟨hC, ht, hs, hn⟩ := hp
  refine ⟨(hH.Cset_map p).2 hC, ?_, (RData.small_map π).2 hs, ?_⟩
  · show x.t.map π = TData.empty
    rw [ht, TData.empty_map]
  · rintro _ ⟨n, hn', rfl⟩
    exact hD n (hn hn')

theorem rLe_map_of {ξ : Th} (hS : IsShape π) (hH : HInv H π ξ) {x' x : LDatum} {p : Cond}
    (hp : p ∈ rLe H ξ x' x) : p.map π ∈ rLe H ξ (x'.map π) (x.map π) := by
  obtain ⟨hC, hn, hh, hstr, hsib⟩ := hp
  refine ⟨(hH.Cset_map p).2 hC, Set.image_mono hn, hh, ?_, ?_⟩
  · rintro _ ⟨r, hr, rfl⟩ ζ hζ
    show x'.r.str (π.toEquiv.symm (π.toEquiv r)) ζ = x.r.str (π.toEquiv.symm (π.toEquiv r)) ζ
    rw [Equiv.symm_apply_apply]
    exact hstr r hr ζ hζ
  · rintro _ ⟨r, hr, rfl⟩ _ ⟨r', hr', rfl⟩ hpar ζ hζ1 hζ2
    show x'.r.str (π.toEquiv.symm (π.toEquiv r)) ζ = x'.r.str (π.toEquiv.symm (π.toEquiv r')) ζ
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rw [hS.par, hS.par] at hpar
    exact hsib r hr r' hr' (π.toEquiv.injective hpar) ζ hζ1 hζ2

/-! ## Types -/

section Types

variable {γ : Th}

theorem Cond4_map_of (c : Ctx H (cliqueVal H) π γ γ) {τ : TypeData} (h4 : Cond4 H γ τ) :
    Cond4 H γ (τ.map π) := by
  intro F hF p hp
  have hF0 : ∀ j, (∃ i, ((F j).map π.symm).dim = {i}) ∧ ((F j).map π.symm).Ctbl ∧
      (∀ w ∈ ((F j).map π.symm).words, w.Fin) ∧
      ((F j).map π.symm).nodes ⊆ nodesBelow H γ := by
    intro j
    obtain ⟨h1, h2, h3, h5⟩ := hF j
    refine ⟨by obtain ⟨i0, hi0⟩ := h1; exact ⟨i0, by rw [CCode.dim_map]; exact hi0⟩,
      (CCode.ctbl_map _).2 h2,
      (CCode.words_fin_map _).2 h3, ?_⟩
    rw [CCode.nodes_map, c.symm.hα.image_subset_nodesBelow_iff]
    exact h5
  obtain ⟨q, hq, y, hyc, hyf, hyn, hforce⟩ :=
    h4 (fun j => (F j).map π.symm) hF0 (p.map π.symm) ((c.symm.hα.Cset_map p).2 hp)
  refine ⟨q.map π, ?_, y.map π, (PCode.ctbl_map π).2 hyc, (PCode.words_fin_map π).2 hyf, ?_, ?_⟩
  · have := (c.hα.CLe_map q (p.map π.symm)).2 hq
    rwa [Cond.map_map_symm] at this
  · rw [PCode.nodes_map, TypeData.range_map]
    exact Set.image_mono hyn
  · have key : roMap c.ptMap (inXRO H γ τ (codeBits y) ⊓
        ⨅ j, (memF wordAtom ((F j).map π.symm) (fun _ => codeBits y)).valᶜ) =
        inXRO H γ (τ.map π) (codeBits (y.map π)) ⊓
          ⨅ j, (memF wordAtom (F j) (fun _ => codeBits (y.map π))).valᶜ := by
      rw [roMap_inf, c.inXRO_map, c.codeBits_map, roMap_iInf]
      congr 1
      refine iInf_congr fun j => ?_
      rw [roMap_compl, c.roMap_memF]
      simp only [c.codeBits_map, CCode.map_map_symm]
    rw [← key]
    exact (c.forcedOne_map _ q).2 hforce

theorem Included_map_of (c : Ctx H (cliqueVal H) π γ γ)
    (hpred : ∀ n ∈ nodesBelow H γ, (π.toEquiv n).pred = π.toEquiv '' n.pred) {τ : TypeData}
    (hτ : Included H γ τ) : Included H γ (τ.map π) := by
  obtain ⟨hs, hinj, hrange, hdc, htab, h4⟩ := hτ
  refine ⟨hs.map π, π.toEquiv.injective.comp hinj, ?_, ?_, ?_, Cond4_map_of c h4⟩
  · rw [TypeData.range_map, c.hα.image_subset_nodesBelow_iff]
    exact hrange
  · rw [TypeData.range_map]
    exact hdc.image fun n hn => hpred n (hrange hn)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h1, h2, h3, h5⟩ := htab x hx
    rw [TypeData.range_map]
    refine ⟨(c.hα.Cset_map x.1).2 h1, ?_, ?_, ?_⟩
    · show (x.1.map π).nodes ⊆ _
      rw [Cond.nodes_map]
      exact Set.image_mono h2
    · show (x.2.1.map π).supp ⊆ _
      rw [Word.supp_map]
      exact Set.image_mono h3
    · show (x.2.2.map π).nodes ⊆ _
      rw [PCode.nodes_map]
      exact Set.image_mono h5

end Types

/-! ## One layer -/

section Layer

variable {ξ : Th}

theorem layerNodes_map_of (hS : IsShape π) (hH : HInv H π ξ) (hcv : CvInv π (cliqueVal H) ξ)
    (hpred : ∀ n ∈ nodesBelow H ξ, (π.toEquiv n).pred = π.toEquiv '' n.pred)
    (htype : ∀ t ∈ layerNodes H ξ, typeOf (π.toEquiv t) = (typeOf t).map (TypeData.map π))
    {n : Node} (hn : n ∈ layerNodes H ξ) : π.toEquiv n ∈ layerNodes H ξ := by
  have ht := htype n hn
  unfold layerNodes at hn ⊢
  split_ifs at hn ⊢ with h0 hT hR
  · obtain ⟨i, rfl⟩ := hn
    exact ⟨π.coh i, π.map_cohen i⟩
  · obtain ⟨j, i, τ, rfl, hj, hinc⟩ := hn
    obtain ⟨j', i', h'⟩ := hS.parent ξ j i
    rw [h'] at ht ⊢
    rw [typeOf_parent, typeOf_parent, hj] at ht
    exact ⟨j', i', τ.map π, rfl, ht, Included_map_of ⟨hS, hH, hH, hcv⟩ hpred hinc⟩
  · obtain ⟨γ, j, i, k, rfl, hγT, hγξ, hpar⟩ := hn
    obtain ⟨j', i', k', h1, h2⟩ := hS.rnode γ j i k
    rw [h2]
    refine ⟨γ, j', i', k', rfl, hγT, hγξ, ?_⟩
    rw [← h1]
    exact (hH.nodes γ (Th.coe_lt_coe.2 (hγξ ▸ Th.lt_succ γ)) _).2 hpar
  · exact hn.elim

theorem buildLayer_legal_map_of (hS : IsShape π) (hH : HInv H π ξ)
    (hcv : CvInv π (cliqueVal H) ξ)
    (hD : ∀ n ∈ layerNodes H ξ, π.toEquiv n ∈ layerNodes H ξ)
    (htype : ∀ t ∈ layerNodes H ξ, typeOf (π.toEquiv t) = (typeOf t).map (TypeData.map π))
    {x : LDatum} {p : Cond} (hp : p ∈ (buildLayer H ξ).legal x) :
    p.map π ∈ (buildLayer H ξ).legal (x.map π) := by
  rw [buildLayer_legal] at hp ⊢
  split_ifs at hp ⊢ with hT hR
  · exact tLegal_map_of ⟨hS, hH, hH, hcv⟩ hD htype hp
  · exact rLegal_map_of hH hD hp
  · obtain ⟨hC, rfl⟩ := hp
    exact ⟨(hH.Cset_map p).2 hC, LDatum.empty_map π⟩

theorem buildLayer_le_map_of (hS : IsShape π) (hH : HInv H π ξ)
    (hcv : CvInv π (cliqueVal H) ξ) {x' x : LDatum} {p : Cond}
    (hp : p ∈ (buildLayer H ξ).le x' x) :
    p.map π ∈ (buildLayer H ξ).le (x'.map π) (x.map π) := by
  rw [buildLayer_le] at hp ⊢
  split_ifs at hp ⊢ with hT hR
  · exact tLe_map_of ⟨hS, hH, hH, hcv⟩ hp
  · exact rLe_map_of hS hH hp
  · exact (hH.Cset_map p).2 hp

end Layer

/-! ## The clique valuation -/

theorem cliqueRO_map {cv : Th → Word → Set (Cond × Word)} {ρ : Th}
    (c : Ctx H cv π (ρ.succ : WithTop Th) (ρ : WithTop Th)) (w : Word) :
    roMap c.ptMap (cliqueRO H cv ρ w) = cliqueRO H cv ρ (w.map π) := by
  unfold cliqueRO
  conv_rhs => rw [← π.toEquiv.iInf_comp]
  simp only [roMap_iInf, roMap_inf, roMap_meets, roMap_adjF, c.inAAtom_image, c.filledAtom_image,
    c.slotBits_map, Word.map_fin, Equiv.symm_apply_apply, c.shape.layer, c.shape.par]

theorem cliqueVal_map (hS : IsShape π) (ρ : Th) :
    HInv H π (ρ.succ : WithTop Th) → ∀ w p v,
      (p.map π, v.map π) ∈ cliqueVal H ρ (w.map π) ↔ (p, v) ∈ cliqueVal H ρ w := by
  induction ρ using WellFoundedLT.induction with
  | ind ρ ih =>
    intro hH w p v
    rw [cliqueVal_eq, cliqueVal_eq]
    by_cases hR : ρ.IsR
    · rw [if_pos hR, if_pos hR]
      have hcv : CvInv π (cliqueVal H) ρ := by
        intro ρ' _ hρ' w' p' v'
        have hlt : ρ' < ρ := Th.coe_lt_coe.1 hρ'
        exact ih ρ' hlt (hH.mono (Th.coe_le_coe.2 (Th.succ_le_succ_iff.2 hlt.le))) w' p' v'
      have c : Ctx H (cliqueVal H) π (ρ.succ : WithTop Th) (ρ : WithTop Th) :=
        ⟨hS, hH, hH.mono (Th.coe_le_coe.2 (Th.lt_succ ρ).le), hcv⟩
      rw [← cliqueRO_map c w]
      exact c.mem_val_image_roMap _ p v
    · rw [if_neg hR, if_neg hR]
      simp

/-- The clique valuation of an invariant history is invariant. -/
theorem cvInv_cliqueVal (hS : IsShape π) {β : WithTop Th} (hH : HInv H π β) :
    CvInv π (cliqueVal H) β :=
  fun ρ _ hρ => cliqueVal_map hS ρ (hH.mono (Th.succ_le_of_coe_lt hρ))

end

end OCA
