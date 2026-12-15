import OCA.Construction.Perm.Shape

/-!
# §4 (permutations): invariance of the derived objects of a history

For a history `H` (the stages computed so far) and a bijection of nodes `π` under which the stages
of `H` below `β` are invariant (`HInv H π β`), every object derived from `H` below `β` is invariant:
the conditions and the order of `C_β` (`HInv.ctMap`), the two-step preorders `C_α * S_β`
(`Ctx.ptMap`, given an invariant clique valuation), the atoms, the Boolean values of the code
statements, the forcing statements over `1_S`, and the legality and strengthening relations of the
next stage.  The clique valuation of `H` is invariant as well (`cliqueVal_map`).

The strengthening relation of a stage compares the positions `(A_t, ξ)` of the listed nodes, so its
invariance is stated for entries whose listed nodes belong to the stage (as in every condition).
-/

namespace OCA

open Classical Transport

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

/-- The stages of `H` below `β` are invariant under `π`; the listed nodes of a legal entry belong
to the stage. -/
structure HInv (H : Th → LayerSpec) (π : NodeEquiv) (β : WithTop Th) : Prop where
  nodes : ∀ η : Th, (η : WithTop Th) < β → ∀ n, π.toEquiv n ∈ (H η).nodes ↔ n ∈ (H η).nodes
  listed : ∀ η : Th, (η : WithTop Th) < β → ∀ x p, p ∈ (H η).legal x → x.listed ⊆ (H η).nodes
  legal : ∀ η : Th, (η : WithTop Th) < β → ∀ x p,
    p.map π ∈ (H η).legal (x.map π) ↔ p ∈ (H η).legal x
  le : ∀ η : Th, (η : WithTop Th) < β → ∀ x' x p, x.listed ⊆ (H η).nodes →
    (p.map π ∈ (H η).le (x'.map π) (x.map π) ↔ p ∈ (H η).le x' x)

namespace HInv

variable {β γ : WithTop Th}

theorem mono (h : HInv H π β) (hγ : γ ≤ β) : HInv H π γ :=
  ⟨fun η hη => h.nodes η (lt_of_lt_of_le hη hγ), fun η hη => h.listed η (lt_of_lt_of_le hη hγ),
    fun η hη => h.legal η (lt_of_lt_of_le hη hγ), fun η hη => h.le η (lt_of_lt_of_le hη hγ)⟩

theorem listed_map (h : HInv H π β) {η : Th} (hη : (η : WithTop Th) < β) {x : Datum}
    (hx : x.listed ⊆ (H η).nodes) : (x.map π).listed ⊆ (H η).nodes := by
  rintro _ ⟨n, hn, rfl⟩
  exact (h.nodes η hη n).2 (hx hn)

theorem symm (h : HInv H π β) : HInv H π.symm β where
  nodes η hη n := by
    have := h.nodes η hη (π.toEquiv.symm n)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  listed := h.listed
  legal η hη x p := by
    have := h.legal η hη (x.map π.symm) (p.map π.symm)
    rw [Cond.map_map_symm, Datum.map_map_symm] at this
    exact this.symm
  le η hη x' x p hx := by
    have hx' : (x.map π.symm).listed ⊆ (H η).nodes := by
      rintro _ ⟨n, hn, rfl⟩
      have := (h.nodes η hη (π.toEquiv.symm n)).1
      rw [Equiv.apply_symm_apply] at this
      exact this (hx hn)
    have := h.le η hη (x'.map π.symm) (x.map π.symm) (p.map π.symm) hx'
    rw [Cond.map_map_symm, Datum.map_map_symm, Datum.map_map_symm] at this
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
  show (p.map π).Small ∧ (∀ η : Th, ¬ (η : WithTop Th) < β → (p.map π) η = Datum.empty) ∧
      (∀ η : Th, (η : WithTop Th) < β → (p.map π).restrict η ∈ (H η).legal ((p.map π) η)) ↔
    p.Small ∧ (∀ η : Th, ¬ (η : WithTop Th) < β → p η = Datum.empty) ∧
      (∀ η : Th, (η : WithTop Th) < β → p.restrict η ∈ (H η).legal (p η))
  rw [Cond.small_map]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · refine forall_congr' fun η => forall_congr' fun _ => ?_
    rw [Cond.map_apply, Datum.map_eq_empty]
  · refine forall_congr' fun η => forall_congr' fun hη => ?_
    rw [← Cond.restrict_map, Cond.map_apply]
    exact h.legal η hη _ _

/-- The listed nodes of the entries of a condition belong to their stages. -/
theorem listed_of_Cset (h : HInv H π β) {q : Cond} (hq : q ∈ Cset H β) {η : Th}
    (hη : (η : WithTop Th) < β) : (q η).listed ⊆ (H η).nodes :=
  h.listed η hη _ _ (hq.2.2 η hη)

theorem Rle_map (h : HInv H π β) {p q : Cond} (hq : q ∈ Cset H β) :
    Rle H β (p.map π) (q.map π) ↔ Rle H β p q := by
  unfold Rle
  refine forall_congr' fun η => forall_congr' fun hη => ?_
  rw [← Cond.restrict_map, Cond.map_apply, Cond.map_apply]
  exact h.le η hη _ _ _ (h.listed_of_Cset hq hη)

/-- The action on `C_β`. -/
def ctFun (h : HInv H π β) (x : CT H β) : CT H β := ⟨x.val.map π, (h.Cset_map x.val).2 x.mem⟩

theorem ctFun_le (h : HInv H π β) {x y : CT H β} (hxy : x ≤ y) : h.ctFun x ≤ h.ctFun y := by
  rw [CT.le_def] at hxy ⊢
  exact Relation.ReflTransGen.lift h.ctFun (fun a b hab => (h.Rle_map b.mem).2 hab) _ _ hxy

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

/-- Invariance of a clique valuation at the positive stages below `β`. -/
def CvInv (π : NodeEquiv) (cv : Th → Word → Set (Cond × Word)) (β : WithTop Th) : Prop :=
  ∀ ρ : Th, ¬ ρ.IsZero → (ρ : WithTop Th) < β → ∀ w p v,
    (p.map π, v.map π) ∈ cv ρ (w.map π) ↔ (p, v) ∈ cv ρ w

theorem CvInv.symm {cv : Th → Word → Set (Cond × Word)} {β : WithTop Th} (h : CvInv π cv β) :
    CvInv π.symm cv β := by
  intro ρ h0 hρ w p v
  have := h ρ h0 hρ (w.map π.symm) (p.map π.symm) (v.map π.symm)
  rw [Cond.map_map_symm, Word.map_map_symm, Word.map_map_symm] at this
  exact this.symm

theorem CvInv.mono {cv : Th → Word → Set (Cond × Word)} {β γ : WithTop Th} (h : CvInv π cv β)
    (hγ : γ ≤ β) : CvInv π cv γ :=
  fun ρ h0 hρ => h ρ h0 (lt_of_lt_of_le hρ hγ)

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
      (∀ r, (w.map π).fin r ≠ ∅ → r.IsNode) ∧
      (∀ ρ : Th, ¬ ρ.IsZero → (ρ : WithTop Th) < β → (w.map π).atLayer ρ ≠ Word.empty →
        ((p.map π).restrict ρ.succ, (w.map π).below ρ) ∈ cv ρ (w.map π)) ↔
    w.Fin ∧ w.supp ⊆ nodesBelow H β ∧ (∀ r, w.fin r ≠ ∅ → r.IsNode) ∧
      (∀ ρ : Th, ¬ ρ.IsZero → (ρ : WithTop Th) < β → w.atLayer ρ ≠ Word.empty →
        (p.restrict ρ.succ, w.below ρ) ∈ cv ρ w)
  rw [Word.fin_map, Word.supp_map, hβ.image_subset_nodesBelow_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ (forall_congr' fun ρ =>
    forall_congr' fun h0 => forall_congr' fun hρ => ?_)))
  · constructor
    · intro h r hr
      have h' := h (π.toEquiv r) (by rw [Word.map_fin, Equiv.symm_apply_apply]; exact hr)
      exact (hS.isNode_iff r).1 h'
    · intro h r hr
      rw [Word.map_fin] at hr
      exact (hS.symm.isNode_iff r).1 (h _ hr)
  · rw [Word.atLayer_map hS, Ne, Word.map_eq_empty, ← Cond.restrict_map, Word.below_map hS,
      hcv ρ h0 hρ]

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

theorem filledAtom_image (c : Ctx H cv π α β) (γ : Th) (t : Node) (ξ : Om1) :
    c.ptMap '' (filledAtom γ t ξ : Set (PT H cv α β)) = filledAtom γ (π.toEquiv t) ξ := by
  rw [OrderIso.image_eq_preimage_symm]
  ext x
  show ((c.ptMap.symm x).val.1 γ).seq t ξ ≠ none ↔ (x.val.1 γ).seq (π.toEquiv t) ξ ≠ none
  rw [ptMap_symm_val]
  dsimp only
  rw [Cond.map_apply, Datum.map_seq, NodeEquiv.symm_toEquiv,
    Equiv.symm_symm, Ne, Ne, Option.map_eq_none_iff]

theorem slotBits_map (c : Ctx H cv π α β) (γ : Th) (t : Node) (ξ : Om1) :
    mapBits c.ptMap (slotBits γ t ξ : Bits (PT H cv α β)) = slotBits γ (π.toEquiv t) ξ := by
  funext n b
  show c.ptMap '' slotBits γ t ξ n b = slotBits γ (π.toEquiv t) ξ n b
  rw [OrderIso.image_eq_preimage_symm]
  ext x
  show (∃ y : PCode, ((c.ptMap.symm x).val.1 γ).seq t ξ = some y ∧
        ∃ w, (n, b, w) ∈ y.entries ∧ (c.ptMap.symm x).val.2 ≤ w) ↔
      ∃ y : PCode, (x.val.1 γ).seq (π.toEquiv t) ξ = some y ∧
        ∃ w, (n, b, w) ∈ y.entries ∧ x.val.2 ≤ w
  rw [ptMap_symm_val]
  dsimp only
  rw [Cond.map_apply, Datum.map_seq, NodeEquiv.symm_toEquiv, Equiv.symm_symm]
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

/-- `[x ∈ F]` for a tuple of point codes is transported to the renamed codes. -/
theorem roMap_memF_codes (c : Ctx H cv π α β) (F : CCode) (y : ℕ → PCode) :
    roMap c.ptMap (memF wordAtom F (fun i => codeBits (y i) : ℕ → Bits (PT H cv α β))).val =
      (memF wordAtom (F.map π) (fun i => codeBits ((y i).map π))).val := by
  rw [c.roMap_memF]
  simp only [c.codeBits_map]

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

end Ctx

/-! ## The positive stages -/

section PosStage

variable {γ : Th}

/-- Composition with `π` as a bijection of sequences of nodes. -/
def NodeEquiv.seqEquiv (π : NodeEquiv) : (ℕ → Node) ≃ (ℕ → Node) where
  toFun ts := π.toEquiv ∘ ts
  invFun ts := π.toEquiv.symm ∘ ts
  left_inv ts := by funext i; simp
  right_inv ts := by funext i; simp

@[simp] theorem NodeEquiv.seqEquiv_apply (π : NodeEquiv) (ts : ℕ → Node) :
    π.seqEquiv ts = π.toEquiv ∘ ts := rfl

theorem NewSlots_map (x' x : Datum) (d : Finset ℕ) (ts : ℕ → Node) (ξs : ℕ → Om1)
    (hpred : ∀ t ∈ x.listed, (π.toEquiv t).pred = π.toEquiv '' t.pred) :
    NewSlots (x'.map π) (x.map π) d (π.toEquiv ∘ ts) ξs ↔ NewSlots x' x d ts ξs := by
  have h1 : ∀ i, (π.toEquiv (ts i) ∈ (x.map π).listed ∧ (x.map π).height ≤ ξs i ∧
      ξs i < (x'.map π).height ∧ (x'.map π).seq (π.toEquiv (ts i)) (ξs i) ≠ none) ↔
      (ts i ∈ x.listed ∧ x.height ≤ ξs i ∧ ξs i < x'.height ∧ x'.seq (ts i) (ξs i) ≠ none) := by
    intro i
    rw [Datum.map_listed, π.toEquiv.injective.mem_set_image, Datum.map_height, Datum.map_height,
      Datum.map_seq_apply, Ne, Ne, Option.map_eq_none_iff]
  have h2 : ∀ i i', ts i ∈ x.listed → ts i' ∈ x.listed →
      (((π.toEquiv (ts i)).pred, ξs i) ≠ ((π.toEquiv (ts i')).pred, ξs i') ↔
        ((ts i).pred, ξs i) ≠ ((ts i').pred, ξs i')) := by
    intro i i' hi hi'
    rw [hpred _ hi, hpred _ hi', Ne, Ne, Prod.mk.injEq, Prod.mk.injEq,
      (Set.image_injective.2 π.toEquiv.injective).eq_iff]
  unfold NewSlots
  simp only [Function.comp_apply]
  constructor
  · rintro ⟨ha, hb⟩
    have ha' : ∀ i ∈ d, ts i ∈ x.listed ∧ x.height ≤ ξs i ∧ ξs i < x'.height ∧
        x'.seq (ts i) (ξs i) ≠ none := fun i hi => (h1 i).1 (ha i hi)
    exact ⟨ha', fun i hi i' hi' hne =>
      (h2 i i' (ha' i hi).1 (ha' i' hi').1).1 (hb i hi i' hi' hne)⟩
  · rintro ⟨ha, hb⟩
    exact ⟨fun i hi => (h1 i).2 (ha i hi), fun i hi i' hi' hne =>
      (h2 i i' (ha i hi).1 (ha i' hi').1).2 (hb i hi i' hi' hne)⟩

theorem tupleCodes_map (x' : Datum) (ts : ℕ → Node) (ξs : ℕ → Om1) :
    tupleCodes (x'.map π) (π.toEquiv ∘ ts) ξs = fun i => (tupleCodes x' ts ξs i).map π := by
  funext i
  unfold tupleCodes
  rw [Function.comp_apply, Datum.map_seq_apply]
  rcases Option.eq_none_or_eq_some (x'.seq (ts i) (ξs i)) with h | ⟨y, h⟩ <;> rw [h]
  · exact (PCode.empty_map π).symm
  · rfl

theorem posRules_map (c : Ctx H (cliqueVal H) π γ γ) (x' x : Datum)
    (hpred : ∀ t ∈ x.listed, (π.toEquiv t).pred = π.toEquiv '' t.pred) :
    roMap c.hα.ctMap (posRules H γ x' x) = posRules H γ (x'.map π) (x.map π) := by
  unfold posRules
  rw [Datum.map_colors, iInf_image, roMap_iInf]
  refine iInf_congr fun F => ?_
  rw [roMap_iInf]
  refine iInf_congr fun _ => ?_
  rw [roMap_iInf]
  conv_rhs => rw [← π.seqEquiv.iInf_comp]
  refine iInf_congr fun ts => ?_
  rw [roMap_iInf]
  refine iInf_congr fun ξs => ?_
  rw [roMap_iInf, NodeEquiv.seqEquiv_apply, CCode.dim_map]
  refine iInf_congr_Prop (NewSlots_map x' x F.dim ts ξs hpred).symm fun _ => ?_
  rw [c.forcedOneRO_map, roMap_compl, c.roMap_memF_codes, tupleCodes_map]

theorem posLegal_map_of (c : Ctx H (cliqueVal H) π γ γ) {Dγ : Set Node}
    (hD : ∀ n ∈ Dγ, π.toEquiv n ∈ Dγ)
    (hpred : ∀ t ∈ Dγ, (π.toEquiv t).pred = π.toEquiv '' t.pred) {x : Datum}
    {p : Cond} (hp : p ∈ posLegal H γ Dγ x) : p.map π ∈ posLegal H γ Dγ (x.map π) := by
  obtain ⟨hC, hs, hlist, hseq, hcol, hdop, hsec⟩ := hp
  refine ⟨(c.hα.Cset_map p).2 hC, (Datum.small_map π).2 hs, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨n, hn, rfl⟩
    exact hD n (hlist hn)
  · intro t ξ y hy
    obtain ⟨u, rfl⟩ : ∃ u, t = π.toEquiv u := ⟨π.toEquiv.symm t, by simp⟩
    rw [Datum.map_seq_apply, Option.map_eq_some_iff] at hy
    obtain ⟨y0, hy0, rfl⟩ := hy
    have huD : u ∈ Dγ := hlist (hs.2.2.1 u ξ (by rw [hy0]; exact Option.some_ne_none _)).1
    rw [PCode.nodes_map, hpred u huD]
    exact Set.image_mono (hseq u ξ y0 hy0)
  · rintro _ ⟨F, hF, rfl⟩
    obtain ⟨hne, hnodes⟩ := hcol F hF
    refine ⟨by rw [CCode.dim_map]; exact hne, ?_⟩
    rw [CCode.nodes_map, c.hα.image_subset_nodesBelow_iff]
    exact hnodes
  · rintro _ ⟨F, hF, rfl⟩
    rw [CCode.dim_map]
    intro e he hes σ τ hcr
    exact ⟨_, hdop F hF e he hes σ τ hcr, rfl⟩
  · rintro _ ⟨F, hF, rfl⟩ e he hes y hy
    rw [CCode.dim_map] at hes
    have hy0 : (fun i => (y i).map π.symm) ∈ secCodes x e := by
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have h1 : y i ∈ PCode.map π '' x.codes := by
          rw [← Datum.codes_map]
          exact hy.1 i hi
        obtain ⟨y1, hy1, he1⟩ := h1
        show (y i).map π.symm ∈ x.codes
        rw [← he1, PCode.map_symm_map]
        exact hy1
      · show (y i).map π.symm = ⟨∅⟩
        rw [hy.2 i hi]
        exact PCode.empty_map π.symm
    refine ⟨_, hsec F hF e he hes _ hy0, ?_⟩
    rw [CCode.map_sec]
    congr 1
    funext i
    exact PCode.map_map_symm π (y i)

theorem posLe_map_of (c : Ctx H (cliqueVal H) π γ γ) {x' x : Datum} {p : Cond}
    (hpred : ∀ t ∈ x.listed, (π.toEquiv t).pred = π.toEquiv '' t.pred)
    (hp : p ∈ posLe H γ x' x) : p.map π ∈ posLe H γ (x'.map π) (x.map π) := by
  obtain ⟨hC, hlist, hh, hseq, hcol, hcopy, hf⟩ := hp
  refine ⟨(c.hα.Cset_map p).2 hC, Set.image_mono hlist, hh, ?_, Set.image_mono hcol, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩ ξ hξ
    rw [Datum.map_seq_apply, Datum.map_seq_apply, hseq t ht ξ hξ]
  · rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ hpr ξ h1 h2
    rw [Datum.map_seq_apply, Datum.map_seq_apply]
    rw [hpred t ht, hpred t' ht'] at hpr
    rw [hcopy t ht t' ht' (Set.image_injective.2 π.toEquiv.injective hpr) ξ h1 h2]
  · have := (forces_roMap_apply c.hα.ctMap (posRules H γ x' x) ⟨p, hC⟩).2 hf
    rw [posRules_map c x' x hpred] at this
    exact this

end PosStage

/-! ## One stage -/

section Stage

variable {ξ : Th}

theorem buildLayer_legal_map_of (hS : IsShape π) (hH : HInv H π ξ)
    (hcv : CvInv π (cliqueVal H) ξ)
    (hD : ∀ n ∈ layerNodes H ξ, π.toEquiv n ∈ layerNodes H ξ)
    (hpred : ∀ t ∈ layerNodes H ξ, (π.toEquiv t).pred = π.toEquiv '' t.pred)
    {x : Datum} {p : Cond} (hp : p ∈ (buildLayer H ξ).legal x) :
    p.map π ∈ (buildLayer H ξ).legal (x.map π) := by
  rw [buildLayer_legal] at hp ⊢
  split_ifs at hp ⊢ with h0
  · obtain ⟨hC, rfl⟩ := hp
    exact ⟨(hH.Cset_map p).2 hC, Datum.empty_map π⟩
  · exact posLegal_map_of ⟨hS, hH, hH, hcv⟩ hD hpred hp

theorem buildLayer_le_map_of (hS : IsShape π) (hH : HInv H π ξ)
    (hcv : CvInv π (cliqueVal H) ξ) {x' x : Datum} {p : Cond}
    (hpred : ∀ t ∈ x.listed, (π.toEquiv t).pred = π.toEquiv '' t.pred)
    (hp : p ∈ (buildLayer H ξ).le x' x) :
    p.map π ∈ (buildLayer H ξ).le (x'.map π) (x.map π) := by
  rw [buildLayer_le] at hp ⊢
  split_ifs at hp ⊢ with h0
  · exact (hH.Cset_map p).2 hp
  · exact posLe_map_of ⟨hS, hH, hH, hcv⟩ hpred hp

end Stage

/-! ## The clique valuation -/

theorem cliqueRO_map {cv : Th → Word → Set (Cond × Word)} {ρ : Th}
    (c : Ctx H cv π (ρ.succ : WithTop Th) (ρ : WithTop Th)) (w : Word) :
    roMap c.ptMap (cliqueRO H cv ρ w) = cliqueRO H cv ρ (w.map π) := by
  unfold cliqueRO
  conv_rhs => rw [← π.toEquiv.iInf_comp]
  simp only [roMap_iInf, roMap_inf, roMap_meets, roMap_adjF, c.filledAtom_image,
    c.slotBits_map, Word.map_fin, Equiv.symm_apply_apply, c.shape.layer]

theorem cliqueVal_map (hS : IsShape π) (ρ : Th) :
    HInv H π (ρ.succ : WithTop Th) → ∀ w p v,
      (p.map π, v.map π) ∈ cliqueVal H ρ (w.map π) ↔ (p, v) ∈ cliqueVal H ρ w := by
  induction ρ using WellFoundedLT.induction with
  | ind ρ ih =>
    intro hH w p v
    rw [cliqueVal_eq, cliqueVal_eq]
    by_cases h0 : ρ.IsZero
    · rw [ite_eq_left h0, ite_eq_left h0]
      simp
    · rw [ite_eq_right h0, ite_eq_right h0]
      have hcv : CvInv π (cliqueVal H) ρ := by
        intro ρ' _ hρ' w' p' v'
        have hlt : ρ' < ρ := Th.coe_lt_coe.1 hρ'
        exact ih ρ' hlt (hH.mono (Th.coe_le_coe.2 (Th.succ_le_succ_iff.2 hlt.le))) w' p' v'
      have c : Ctx H (cliqueVal H) π (ρ.succ : WithTop Th) (ρ : WithTop Th) :=
        ⟨hS, hH, hH.mono (Th.coe_le_coe.2 (Th.lt_succ ρ).le), hcv⟩
      rw [← cliqueRO_map c w]
      exact c.mem_val_image_roMap _ p v

/-- The clique valuation of an invariant history is invariant. -/
theorem cvInv_cliqueVal (hS : IsShape π) {β : WithTop Th} (hH : HInv H π β) :
    CvInv π (cliqueVal H) β :=
  fun ρ _ hρ => cliqueVal_map hS ρ (hH.mono (Th.succ_le_of_coe_lt hρ))

end

end OCA
