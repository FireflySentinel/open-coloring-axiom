import OCA.Construction.Perm.Generic

/-!
# PROOF.md §3 (置换): admissible permutations are automorphisms of the construction

By recursion on the layers, condition (4), the nodes of every layer, the legality of the layer
data, the order, word legality and the clique statements are invariant under every admissible
permutation (`PRelab.hinv`).  Hence an admissible permutation acts on `C_α`, on `C_α * S_β` and
on all Boolean values built from the atoms, and the action commutes with restriction to initial
segments.  A permutation fixing a node fixes its predecessors pointwise.
-/

namespace OCA

open Classical Transport

set_option linter.unusedSectionVars false

noncomputable section

variable {α β β' : WithTop Th} {π σ : NodeEquiv}

/-! ## Nodes of the construction -/

theorem mem_D_iff_layerNodes {ξ : Th} {n : Node} : n ∈ D ξ ↔ n ∈ layerNodes spec ξ := by
  show n ∈ (spec ξ).nodes ↔ _
  rw [spec_nodes]

theorem layer_of_mem_D {ξ : Th} {n : Node} (h : n ∈ D ξ) : n.layer = ξ :=
  mem_layerNodes_layer (mem_D_iff_layerNodes.1 h)

theorem mem_Dlt_iff {n : Node} : n ∈ Dlt β ↔ (n.layer : WithTop Th) < β ∧ n ∈ D n.layer := by
  constructor
  · rintro ⟨η, hη, hn⟩
    rw [layer_of_mem_D hn]
    exact ⟨hη, hn⟩
  · rintro ⟨h1, h2⟩
    exact ⟨n.layer, h1, h2⟩

theorem layer_lt_of_mem_Dlt {n : Node} (h : n ∈ Dlt β) : (n.layer : WithTop Th) < β :=
  (mem_Dlt_iff.1 h).1

/-- An `R` node of the construction has its parent in the construction. -/
theorem parent_mem_D_of_rnode {ξ γ : Th} {j i k : Dl} (h : Node.rnode γ j i k ∈ D ξ) :
    Node.parent γ j i ∈ D γ ∧ γ.succ = ξ ∧ γ.IsT := by
  have h' := mem_D_iff_layerNodes.1 h
  unfold layerNodes at h'
  split_ifs at h'
  · obtain ⟨_, h''⟩ := h'
    cases h''
  · obtain ⟨_, _, _, h'', -⟩ := h'
    cases h''
  · obtain ⟨γ', j', i', k', h'', hT, hs, hp⟩ := h'
    cases h''
    exact ⟨hp, hs, hT⟩
  · exact h'.elim

/-- A parent node of the construction lies in its own layer and has an included type. -/
theorem parent_mem_D {ξ γ : Th} {j i : Dl} (h : Node.parent γ j i ∈ D ξ) :
    γ = ξ ∧ ∃ τ, typeDec j = some τ ∧ Included spec ξ τ := by
  have h' := mem_D_iff_layerNodes.1 h
  unfold layerNodes at h'
  split_ifs at h'
  · obtain ⟨_, h''⟩ := h'
    cases h''
  · obtain ⟨j', i', τ, h'', hj, hinc⟩ := h'
    cases h''
    exact ⟨rfl, τ, hj, hinc⟩
  · obtain ⟨_, _, _, _, h'', -⟩ := h'
    cases h''
  · exact h'.elim

/-- A parent node of the construction has an included type. -/
theorem included_of_mem_D {ξ : Th} {t : Node} (h : t ∈ D ξ) {τ : TypeData}
    (hτ : typeOf t = some τ) : Included spec ξ τ := by
  have h' := mem_D_iff_layerNodes.1 h
  unfold layerNodes at h'
  split_ifs at h'
  · obtain ⟨_, rfl⟩ := h'
    cases hτ
  · obtain ⟨j, i, τ', rfl, hj, hinc⟩ := h'
    rw [typeOf_parent, hj] at hτ
    cases hτ
    exact hinc
  · obtain ⟨_, _, _, _, rfl, -⟩ := h'
    cases hτ
  · exact h'.elim

/-- The nodes used by an included type lie in the layers below. -/
theorem layer_lt_of_included {γ : Th} {τ : TypeData} (h : Included spec γ τ) {n : Node}
    (hn : n ∈ τ.nodes) : n.layer < γ := by
  have hr : ∀ m ∈ Set.range τ.e, m.layer < γ := fun m hm =>
    Th.coe_lt_coe.1 (layer_lt_of_mem_Dlt (h.2.2.1 hm))
  rcases hn with hn | hn
  · exact hr n hn
  · obtain ⟨x, hx, hn⟩ := Set.mem_iUnion₂.1 hn
    obtain ⟨-, h2, h3, h4⟩ := h.2.2.2.2.1 x hx
    rcases hn with (hn | hn) | hn
    · exact hr n (h2 hn)
    · exact hr n (h3 hn)
    · exact hr n (h4 hn)

theorem tab_small_of_included {γ : Th} {τ : TypeData} (h : Included spec γ τ) :
    ∀ x ∈ τ.tab, x.1.Small :=
  fun x hx => (h.2.2.2.2.1 x hx).1.1

/-! ## The induction over the layers -/

theorem PRelab.pred_map (h : PRelab α π) {n : Node} (hn : n ∈ Dlt α) :
    (π.toEquiv n).pred = π.toEquiv '' n.pred := by
  obtain ⟨η, hη, hnη⟩ := hn
  cases n with
  | cohen i =>
    rw [π.map_cohen]
    show (∅ : Set Node) = π.toEquiv '' ∅
    rw [Set.image_empty]
  | parent γ j i => exact pred_map_parent h.shape (h.type _ ⟨η, hη, hnη⟩)
  | rnode γ j i k =>
    obtain ⟨hp, hs, -⟩ := parent_mem_D_of_rnode hnη
    refine pred_map_rnode h.shape (h.type _ ⟨γ, ?_, hp⟩)
    exact lt_trans (Th.coe_lt_coe.2 (hs ▸ Th.lt_succ γ)) hη

theorem layer_inv_aux (ξ : Th) : ∀ (α : WithTop Th) (π : NodeEquiv), PRelab α π →
    (ξ : WithTop Th) < α →
    (∀ n, π.toEquiv n ∈ D ξ ↔ n ∈ D ξ) ∧
    (∀ x p, p.map π ∈ (spec ξ).legal (x.map π) ↔ p ∈ (spec ξ).legal x) ∧
    (∀ x' x p, p.map π ∈ (spec ξ).le (x'.map π) (x.map π) ↔ p ∈ (spec ξ).le x' x) := by
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    have one : ∀ (α : WithTop Th) (π : NodeEquiv), PRelab α π → (ξ : WithTop Th) < α →
        (∀ n ∈ D ξ, π.toEquiv n ∈ D ξ) ∧
        (∀ x p, p ∈ (spec ξ).legal x → p.map π ∈ (spec ξ).legal (x.map π)) ∧
        (∀ x' x p, p ∈ (spec ξ).le x' x → p.map π ∈ (spec ξ).le (x'.map π) (x.map π)) := by
      intro α π h hξ
      have hH : HInv spec π ξ :=
        ⟨fun η hη => (ih η (Th.coe_lt_coe.1 hη) α π h (lt_trans hη hξ)).1,
          fun η hη => (ih η (Th.coe_lt_coe.1 hη) α π h (lt_trans hη hξ)).2.1,
          fun η hη => (ih η (Th.coe_lt_coe.1 hη) α π h (lt_trans hη hξ)).2.2⟩
      have hcv : CvInv π (cliqueVal spec) ξ := cvInv_cliqueVal h.shape hH
      have hpred : ∀ n ∈ nodesBelow spec ξ, (π.toEquiv n).pred = π.toEquiv '' n.pred :=
        fun n hn => (h.mono hξ.le).pred_map hn
      have htype : ∀ t ∈ layerNodes spec ξ,
          typeOf (π.toEquiv t) = (typeOf t).map (TypeData.map π) :=
        fun t ht => h.type t ⟨ξ, hξ, mem_D_iff_layerNodes.2 ht⟩
      have hD : ∀ n ∈ layerNodes spec ξ, π.toEquiv n ∈ layerNodes spec ξ :=
        fun n hn => layerNodes_map_of h.shape hH hcv hpred htype hn
      refine ⟨fun n hn => ?_, fun x p hp => ?_, fun x' x p hp => ?_⟩
      · exact mem_D_iff_layerNodes.2 (hD n (mem_D_iff_layerNodes.1 hn))
      · rw [spec_eq ξ] at hp ⊢
        exact buildLayer_legal_map_of h.shape hH hcv hD htype hp
      · rw [spec_eq ξ] at hp ⊢
        exact buildLayer_le_map_of h.shape hH hcv hp
    intro α π h hξ
    obtain ⟨n1, l1, e1⟩ := one α π h hξ
    obtain ⟨n2, l2, e2⟩ := one α π.symm h.symm hξ
    refine ⟨fun n => ⟨fun hn => ?_, n1 n⟩, fun x p => ⟨fun hp => ?_, l1 x p⟩,
      fun x' x p => ⟨fun hp => ?_, e1 x' x p⟩⟩
    · have := n2 _ hn
      rwa [NodeEquiv.symm_toEquiv, Equiv.symm_apply_apply] at this
    · have := l2 _ _ hp
      rwa [Cond.map_symm_map, LDatum.map_symm_map] at this
    · have := e2 _ _ _ hp
      rwa [Cond.map_symm_map, LDatum.map_symm_map, LDatum.map_symm_map] at this

/-! ## Admissible permutations act on the construction -/

namespace PRelab

/-- The layers below `α` are invariant. -/
theorem hinv (h : PRelab α π) : HInv spec π α :=
  ⟨fun η hη => (layer_inv_aux η α π h hη).1, fun η hη => (layer_inv_aux η α π h hη).2.1,
    fun η hη => (layer_inv_aux η α π h hη).2.2⟩

theorem mem_D_iff (h : PRelab α π) {ξ : Th} (hξ : (ξ : WithTop Th) < α) (n : Node) :
    π.toEquiv n ∈ D ξ ↔ n ∈ D ξ :=
  (layer_inv_aux ξ α π h hξ).1 n

theorem mem_Dlt_iff (h : PRelab α π) (hβ : β ≤ α) (n : Node) :
    π.toEquiv n ∈ Dlt β ↔ n ∈ Dlt β :=
  (h.hinv.mono hβ).mem_nodesBelow_map n

theorem cvInv (h : PRelab α π) : CvInv π (cliqueVal spec) α := cvInv_cliqueVal h.shape h.hinv

/-- The data for the action on `C_β * S_β'`. -/
theorem ctx (h : PRelab α π) (hβ : β ≤ α) (hβ' : β' ≤ α) :
    Ctx spec (cliqueVal spec) π β β' :=
  ⟨h.shape, h.hinv.mono hβ, h.hinv.mono hβ', h.cvInv.mono hβ'⟩

/-- The automorphism of `C_β` induced by an admissible permutation. -/
def cmap (h : PRelab α π) (hβ : β ≤ α) : C β ≃o C β := (h.hinv.mono hβ).ctMap

/-- The automorphism of `C_β * S_β'` induced by an admissible permutation. -/
def pmap (h : PRelab α π) (hβ : β ≤ α) (hβ' : β' ≤ α) : Pt β β' ≃o Pt β β' :=
  (h.ctx hβ hβ').ptMap

@[simp] theorem cmap_val (h : PRelab α π) (hβ : β ≤ α) (p : C β) :
    (h.cmap hβ p).val = p.val.map π := rfl

@[simp] theorem cmap_symm_val (h : PRelab α π) (hβ : β ≤ α) (p : C β) :
    ((h.cmap hβ).symm p).val = p.val.map π.symm := rfl

@[simp] theorem pmap_val (h : PRelab α π) (hβ : β ≤ α) (hβ' : β' ≤ α) (x : Pt β β') :
    (h.pmap hβ hβ' x).val = (x.val.1.map π, x.val.2.map π) := rfl

@[simp] theorem pmap_symm_val (h : PRelab α π) (hβ : β ≤ α) (hβ' : β' ≤ α) (x : Pt β β') :
    ((h.pmap hβ hβ').symm x).val = (x.val.1.map π.symm, x.val.2.map π.symm) := rfl

theorem Cs_iff (h : PRelab α π) (hβ : β ≤ α) (p : Cond) : p.map π ∈ Cs β ↔ p ∈ Cs β :=
  (h.hinv.mono hβ).Cset_map p

theorem Cle_iff (h : PRelab α π) (hβ : β ≤ α) (p q : Cond) :
    Cle β (p.map π) (q.map π) ↔ Cle β p q :=
  (h.hinv.mono hβ).CLe_map p q

theorem Sok_iff (h : PRelab α π) (hβ : β ≤ α) (w : Word) (p : Cond) :
    p.map π ∈ Sok β (w.map π) ↔ p ∈ Sok β w :=
  inSWith_map h.shape (h.hinv.mono hβ) (h.cvInv.mono hβ) w p

theorem cliqueVal_iff (h : PRelab α π) {ρ : Th} (hρ : (ρ.succ : WithTop Th) ≤ α) (w : Word)
    (p : Cond) (v : Word) :
    (p.map π, v.map π) ∈ cliqueVal spec ρ (w.map π) ↔ (p, v) ∈ cliqueVal spec ρ w :=
  cliqueVal_map h.shape ρ (h.hinv.mono hρ) w p v

theorem included_map (h : PRelab α π) {γ : Th} (hγ : (γ : WithTop Th) ≤ α) {τ : TypeData}
    (hτ : Included spec γ τ) : Included spec γ (τ.map π) :=
  Included_map_of (h.ctx hγ hγ) (fun n hn => (h.mono hγ).pred_map hn) hτ

theorem included_iff (h : PRelab α π) {γ : Th} (hγ : (γ : WithTop Th) ≤ α) (τ : TypeData) :
    Included spec γ (τ.map π) ↔ Included spec γ τ := by
  refine ⟨fun hτ => ?_, h.included_map hγ⟩
  have := h.symm.included_map hγ hτ
  rwa [TypeData.map_symm_map] at this

theorem cond4_iff (h : PRelab α π) {γ : Th} (hγ : (γ : WithTop Th) ≤ α) (τ : TypeData) :
    Cond4 spec γ (τ.map π) ↔ Cond4 spec γ τ := by
  refine ⟨fun h4 => ?_, Cond4_map_of (h.ctx hγ hγ)⟩
  have := Cond4_map_of (h.symm.ctx hγ hγ) h4
  rwa [TypeData.map_symm_map] at this

/-- The action commutes with restriction to initial segments. -/
theorem restrict_map_val (h : PRelab α π) (hβ : β ≤ α) (p : C β) (γ : Th) :
    (h.cmap hβ p).val.restrict γ = (p.val.restrict γ).map π :=
  (Cond.restrict_map π p.val γ).symm

/-- Composition of admissible permutations. -/
theorem trans (h : PRelab α π) (h' : PRelab α σ) : PRelab α (π.trans σ) where
  shape := h.shape.trans h'.shape
  type t ht := by
    rw [NodeEquiv.trans_toEquiv, Equiv.trans_apply, h'.type _ ((h.mem_Dlt_iff le_rfl t).2 ht),
      h.type t ht, Option.map_map]
    congr 1
    funext τ
    exact TypeData.map_map π σ τ
  type_symm t ht := by
    have ht' : σ.toEquiv.symm t ∈ Dlt α := (h'.symm.mem_Dlt_iff le_rfl t).2 ht
    show typeOf (π.toEquiv.symm (σ.toEquiv.symm t)) = _
    rw [h.type_symm _ ht', h'.type_symm t ht, Option.map_map]
    congr 1
    funext τ
    show (τ.map σ.symm).map π.symm = τ.map (π.trans σ).symm
    rw [TypeData.map_map]
    rfl

/-- A permutation fixing a node of the construction fixes its predecessors pointwise. -/
theorem fix_pred (h : PRelab α π) {n : Node} (hn : n ∈ Dlt α) (hfix : π.toEquiv n = n) :
    ∀ m ∈ n.pred, π.toEquiv m = m := by
  have hpar : ∀ {γ : Th} {j i : Dl}, Node.parent γ j i ∈ Dlt α →
      π.toEquiv (.parent γ j i) = .parent γ j i → ∀ m ∈ typeImage j, π.toEquiv m = m := by
    intro γ j i ht hf m hm
    have h1 := h.type _ ht
    rw [hf, typeOf_parent] at h1
    rcases Option.eq_none_or_eq_some (typeDec j) with hj | ⟨τ, hj⟩
    · rw [typeImage_of_none hj] at hm
      exact hm.elim
    · rw [typeImage_of_some hj] at hm
      rw [hj] at h1
      obtain ⟨k, rfl⟩ := hm
      have h2 : τ.map π = τ := (Option.some.inj h1).symm
      have h3 := congrArg (fun τ' : TypeData => τ'.e k) h2
      exact h3
  cases n with
  | cohen i => intro m hm; exact hm.elim
  | parent γ j i => exact hpar hn hfix
  | rnode γ j i k =>
    obtain ⟨j', i', k', h1, h2⟩ := h.shape.rnode γ j i k
    rw [h2] at hfix
    cases hfix
    obtain ⟨η, hη, hnη⟩ := hn
    obtain ⟨hp, hs, -⟩ := parent_mem_D_of_rnode hnη
    have hpD : Node.parent γ j i ∈ Dlt α :=
      ⟨γ, lt_trans (Th.coe_lt_coe.2 (hs ▸ Th.lt_succ γ)) hη, hp⟩
    intro m hm
    rw [pred_rnode] at hm
    rcases hm with rfl | hm
    · exact h1
    · exact hpar hpD h1 m hm

end PRelab

/-! ## Forcing over `1_S` -/

namespace PRelab

/-- Forcing over `1_S` is preserved. -/
theorem forcedOne_iff (h : PRelab α π) {γ : Th} (hγ : (γ : WithTop Th) ≤ α) (φ : RO (PG spec γ))
    (q : Cond) :
    q.map π ∈ forcedOne spec γ (roMap (h.ctx hγ hγ).ptMap φ) ↔ q ∈ forcedOne spec γ φ :=
  (h.ctx hγ hγ).forcedOne_map φ q

theorem forcedOne_memF_iff (h : PRelab α π) {γ : Th} (hγ : (γ : WithTop Th) ≤ α) (F : CCode)
    (x : ℕ → PCode) (q : Cond) :
    q.map π ∈ forcedOne spec γ (memF wordAtom (F.map π) (fun i => codeBits ((x i).map π))).val ↔
      q ∈ forcedOne spec γ (memF wordAtom F (fun i => codeBits (x i))).val := by
  have c := h.ctx hγ hγ
  refine Iff.trans ?_ (c.forcedOne_map _ q)
  rw [c.roMap_memF]
  simp only [c.codeBits_map]

theorem forcedOne_memF_compl_iff (h : PRelab α π) {γ : Th} (hγ : (γ : WithTop Th) ≤ α)
    (F : CCode) (x : ℕ → PCode) (q : Cond) :
    q.map π ∈ forcedOne spec γ (memF wordAtom (F.map π) (fun i => codeBits ((x i).map π))).valᶜ ↔
      q ∈ forcedOne spec γ (memF wordAtom F (fun i => codeBits (x i))).valᶜ := by
  have c := h.ctx hγ hγ
  refine Iff.trans ?_ (c.forcedOne_map _ q)
  rw [roMap_compl, c.roMap_memF]
  simp only [c.codeBits_map]

/-- The unary case: all coordinates read the same point code. -/
theorem forcedOne_memF_const_iff (h : PRelab α π) {γ : Th} (hγ : (γ : WithTop Th) ≤ α)
    (F : CCode) (y : PCode) (q : Cond) :
    q.map π ∈ forcedOne spec γ (memF wordAtom (F.map π) (fun _ => codeBits (y.map π))).val ↔
      q ∈ forcedOne spec γ (memF wordAtom F (fun _ => codeBits y)).val :=
  h.forcedOne_memF_iff hγ F (fun _ => y) q

theorem forcedOne_memF_const_compl_iff (h : PRelab α π) {γ : Th} (hγ : (γ : WithTop Th) ≤ α)
    (F : CCode) (y : PCode) (q : Cond) :
    q.map π ∈ forcedOne spec γ (memF wordAtom (F.map π) (fun _ => codeBits (y.map π))).valᶜ ↔
      q ∈ forcedOne spec γ (memF wordAtom F (fun _ => codeBits y)).valᶜ :=
  h.forcedOne_memF_compl_iff hγ F (fun _ => y) q

theorem forcedOne_inXRO_iff (h : PRelab α π) {γ : Th} (hγ : (γ : WithTop Th) ≤ α)
    (τ : TypeData) (y : PCode) (q : Cond) :
    q.map π ∈ forcedOne spec γ (inXRO spec γ (τ.map π) (codeBits (y.map π))) ↔
      q ∈ forcedOne spec γ (inXRO spec γ τ (codeBits y)) := by
  have c := h.ctx hγ hγ
  refine Iff.trans ?_ (c.forcedOne_map _ q)
  rw [c.inXRO_map, c.codeBits_map]

/-! ### Histories agreeing with the construction below `γ` -/

/-- A history agreeing with the construction below `γ` is invariant below `γ`. -/
theorem hinv_of_agree (h : PRelab α π) {γ : WithTop Th} (hγ : γ ≤ α) {H : Th → LayerSpec}
    (hH : Agree H spec γ) : HInv H π γ where
  nodes η hη n := by
    rw [hH η hη]
    exact h.hinv.nodes η (lt_of_lt_of_le hη hγ) n
  legal η hη x p := by
    rw [hH η hη]
    exact h.hinv.legal η (lt_of_lt_of_le hη hγ) x p
  le η hη x' x p := by
    rw [hH η hη]
    exact h.hinv.le η (lt_of_lt_of_le hη hγ) x' x p

/-- The action on `C_γ * S_γ` built from such a history. -/
theorem ctx_of_agree (h : PRelab α π) {γ : WithTop Th} (hγ : γ ≤ α) {H : Th → LayerSpec}
    (hH : Agree H spec γ) : Ctx H (cliqueVal H) π γ γ :=
  ⟨h.shape, h.hinv_of_agree hγ hH, h.hinv_of_agree hγ hH,
    cvInv_cliqueVal h.shape (h.hinv_of_agree hγ hH)⟩

/-- `p ⊩ (1_S ⊩ y ∈ X_t)` is transported, for a parent node `t` of the construction. -/
theorem forcedOne_inXt_map (h : PRelab α π) {γ : Th} (hγ : (γ : WithTop Th) ≤ α)
    {H : Th → LayerSpec} (hH : Agree H spec γ) {t : Node} (ht : t ∈ Dlt α) {y : PCode}
    {c : Cond} (hc : c ∈ forcedOne H γ (inXtRO H γ t (codeBits y))) :
    c.map π ∈ forcedOne H γ (inXtRO H γ (π.toEquiv t) (codeBits (y.map π))) := by
  have cx := h.ctx_of_agree hγ hH
  rw [← cx.codeBits_map, ← cx.inXtRO_map (h.type t ht)]
  exact (cx.forcedOne_map _ c).2 hc

/-- `(p, w) ⊩ x ∈ F` in `C_γ * S_γ` is transported. -/
theorem forcesPair_memF_iff (h : PRelab α π) {γ : Th} (hγ : (γ : WithTop Th) ≤ α)
    {H : Th → LayerSpec} (hH : Agree H spec γ) (F : CCode) (x : ℕ → PCode) (p : Cond)
    (w : Word) :
    (∃ hm : (p.map π, w.map π) ∈ PSet H (cliqueVal H) γ γ, (⟨(p.map π, w.map π), hm⟩ : PG H γ) ⊩
      (memF wordAtom (F.map π) (fun i => codeBits ((x i).map π))).val) ↔
    (∃ hm : (p, w) ∈ PSet H (cliqueVal H) γ γ, (⟨(p, w), hm⟩ : PG H γ) ⊩
      (memF wordAtom F (fun i => codeBits (x i))).val) := by
  have cx := h.ctx_of_agree hγ hH
  have key : (memF wordAtom (F.map π) (fun i => codeBits ((x i).map π)) :
      BForm (PG H γ)).val = roMap cx.ptMap (memF wordAtom F (fun i => codeBits (x i))).val := by
    rw [cx.roMap_memF]
    simp only [cx.codeBits_map]
  rw [key]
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

/-! ## Agreement below a layer -/

/-- Two shapes agreeing on the layers below `γ` have inverses agreeing there. -/
theorem symm_agree {γ : WithTop Th} (hπ : IsShape π) (hσ : IsShape σ)
    (h : ∀ n : Node, (n.layer : WithTop Th) < γ → π.toEquiv n = σ.toEquiv n) :
    ∀ n : Node, (n.layer : WithTop Th) < γ → π.toEquiv.symm n = σ.toEquiv.symm n := by
  intro n hn
  have hm : ((π.toEquiv.symm n).layer : WithTop Th) < γ := by rw [hπ.symm_layer]; exact hn
  rw [eq_comm, Equiv.symm_apply_eq, ← h _ hm, Equiv.apply_symm_apply]

/-- Admissibility below `γ` only depends on the permutation below `γ`. -/
theorem PRelab.congr {γ : WithTop Th} (h : PRelab γ π) (hσ : IsShape σ)
    (hag : ∀ n : Node, (n.layer : WithTop Th) < γ → π.toEquiv n = σ.toEquiv n) : PRelab γ σ where
  shape := hσ
  type t ht := by
    obtain ⟨hlt, hD⟩ := OCA.mem_Dlt_iff.1 ht
    rw [← hag t hlt, h.type t ht]
    rcases Option.eq_none_or_eq_some (typeOf t) with h0 | ⟨τ, h0⟩ <;> rw [h0]
    · rfl
    · have hinc := included_of_mem_D hD h0
      exact congrArg some (TypeData.map_congr (tab_small_of_included hinc) fun n hn =>
        hag n (lt_trans (Th.coe_lt_coe.2 (layer_lt_of_included hinc hn)) hlt))
  type_symm t ht := by
    obtain ⟨hlt, hD⟩ := OCA.mem_Dlt_iff.1 ht
    have hsag := symm_agree h.shape hσ hag
    rw [show σ.toEquiv.symm t = π.toEquiv.symm t from (hsag t hlt).symm, h.type_symm t ht]
    rcases Option.eq_none_or_eq_some (typeOf t) with h0 | ⟨τ, h0⟩ <;> rw [h0]
    · rfl
    · have hinc := included_of_mem_D hD h0
      exact congrArg some (TypeData.map_congr (tab_small_of_included hinc) fun n hn =>
        hsag n (lt_trans (Th.coe_lt_coe.2 (layer_lt_of_included hinc hn)) hlt))

/-- The nodes used by an included type lie in `D_{<ξ}`. -/
theorem nodes_subset_of_included {ξ : Th} {τ : TypeData} (h : Included spec ξ τ) :
    τ.nodes ⊆ Dlt ξ := by
  intro n hn
  rcases hn with hn | hn
  · exact h.2.2.1 hn
  · obtain ⟨x, hx, hn⟩ := Set.mem_iUnion₂.1 hn
    obtain ⟨-, h2, h3, h4⟩ := h.2.2.2.2.1 x hx
    rcases hn with (hn | hn) | hn
    · exact h.2.2.1 (h2 hn)
    · exact h.2.2.1 (h3 hn)
    · exact h.2.2.1 (h4 hn)

/-- Admissibility below `γ` only depends on the permutation on `D_{<γ}`. -/
theorem PRelab.congr_D {γ : WithTop Th} (h : PRelab γ π) (hσ : IsShape σ)
    (hag : ∀ n ∈ Dlt γ, π.toEquiv n = σ.toEquiv n) : PRelab γ σ where
  shape := hσ
  type t ht := by
    obtain ⟨hlt, hD⟩ := OCA.mem_Dlt_iff.1 ht
    rw [← hag t ht, h.type t ht]
    rcases Option.eq_none_or_eq_some (typeOf t) with h0 | ⟨τ, h0⟩ <;> rw [h0]
    · rfl
    · have hinc := included_of_mem_D hD h0
      exact congrArg some (TypeData.map_congr (tab_small_of_included hinc) fun n hn =>
        hag n (nodesBelow_subset_of_le hlt.le (nodes_subset_of_included hinc hn)))
  type_symm t ht := by
    have hsymm : ∀ n ∈ Dlt γ, π.toEquiv.symm n = σ.toEquiv.symm n := by
      intro n hn
      have hm : π.toEquiv.symm n ∈ Dlt γ := (h.symm.mem_Dlt_iff le_rfl n).2 hn
      rw [eq_comm, Equiv.symm_apply_eq, ← hag _ hm, Equiv.apply_symm_apply]
    obtain ⟨hlt, hD⟩ := OCA.mem_Dlt_iff.1 ht
    rw [← hsymm t ht, h.type_symm t ht]
    rcases Option.eq_none_or_eq_some (typeOf t) with h0 | ⟨τ, h0⟩ <;> rw [h0]
    · rfl
    · have hinc := included_of_mem_D hD h0
      exact congrArg some (TypeData.map_congr (tab_small_of_included hinc) fun n hn =>
        hsymm n (nodesBelow_subset_of_le hlt.le (nodes_subset_of_included hinc hn)))

end

end OCA
