import OCA.Construction.Perm.Action
import OCA.Construction.API
import OCA.Construction.Unfold

/-!
# §4 (permutations): admissible permutations of the nodes

A bijection of nodes has the *shape* of a permutation of the construction if it sends Cohen nodes
to Cohen nodes (this is part of `NodeEquiv`) and positive-stage nodes to nodes of the same stage.
It is *admissible below `α`* (`PRelab α π`) if moreover `π` and `π⁻¹` map `D_{<α}` into itself and
`π` maps the predecessors of every node of `D_{<α}` onto the predecessors of its image: at a
positive stage the copies over `A` go to copies over `π A`.  `Relab π` is admissibility at all
stages.
-/

namespace OCA

open Classical

noncomputable section

/-! ## Shape -/

/-- The shape condition: positive-stage nodes go to nodes of the same stage. -/
structure IsShape (π : NodeEquiv) : Prop where
  node : ∀ γ j i, ∃ j' i', π.toEquiv (.node γ j i) = .node γ j' i'

namespace IsShape

variable {π σ : NodeEquiv}

theorem layer (h : IsShape π) (n : Node) : (π.toEquiv n).layer = n.layer := by
  cases n with
  | cohen i => rw [π.map_cohen]; rfl
  | node γ j i =>
    obtain ⟨j', i', h'⟩ := h.node γ j i
    rw [h']; rfl

theorem symm (h : IsShape π) : IsShape π.symm := by
  constructor
  intro γ j' i'
  show ∃ j i, π.toEquiv.symm (.node γ j' i') = .node γ j i
  have hπn : π.toEquiv (π.toEquiv.symm (.node γ j' i')) = .node γ j' i' :=
    Equiv.apply_symm_apply _ _
  generalize π.toEquiv.symm (.node γ j' i') = n at hπn ⊢
  cases n with
  | cohen i => rw [π.map_cohen] at hπn; cases hπn
  | node γ0 j i =>
    obtain ⟨j'', i'', h'⟩ := h.node γ0 j i
    rw [h'] at hπn
    cases hπn
    exact ⟨j, i, rfl⟩

theorem refl : IsShape NodeEquiv.refl := ⟨fun _γ j i => ⟨j, i, rfl⟩⟩

theorem trans (h : IsShape π) (h' : IsShape σ) : IsShape (π.trans σ) := by
  constructor
  intro γ j i
  obtain ⟨j₁, i₁, h₁⟩ := h.node γ j i
  obtain ⟨j₂, i₂, h₂⟩ := h'.node γ j₁ i₁
  refine ⟨j₂, i₂, ?_⟩
  simp only [NodeEquiv.trans_toEquiv, Equiv.trans_apply, h₁, h₂]

theorem symm_layer (h : IsShape π) (n : Node) : (π.toEquiv.symm n).layer = n.layer :=
  h.symm.layer n

theorem image_layer (h : IsShape π) (S : Th → Prop) :
    π.toEquiv '' {n | S n.layer} = {n | S n.layer} := by
  ext n
  constructor
  · rintro ⟨m, hm, rfl⟩
    show S (π.toEquiv m).layer
    rw [h.layer]
    exact hm
  · intro hn
    refine ⟨π.toEquiv.symm n, ?_, Equiv.apply_symm_apply _ _⟩
    show S (π.toEquiv.symm n).layer
    rw [h.symm_layer]
    exact hn

theorem image_layer_eq (h : IsShape π) (ρ : Th) :
    π.toEquiv '' {n | n.layer = ρ} = {n | n.layer = ρ} :=
  h.image_layer (fun l => l = ρ)

theorem image_layer_lt (h : IsShape π) (ρ : Th) :
    π.toEquiv '' {n | n.layer < ρ} = {n | n.layer < ρ} :=
  h.image_layer (fun l => l < ρ)

theorem isNode_iff (h : IsShape π) (n : Node) : (π.toEquiv n).IsNode ↔ n.IsNode := by
  cases n with
  | cohen i => rw [π.map_cohen]; exact Iff.rfl
  | node γ j i =>
    obtain ⟨j', i', h'⟩ := h.node γ j i
    rw [h']; exact Iff.rfl

end IsShape

/-! ## Words under a shape -/

theorem Word.atLayer_map {π : NodeEquiv} (h : IsShape π) (w : Word) (ρ : Th) :
    (w.map π).atLayer ρ = (w.atLayer ρ).map π := by
  unfold Word.atLayer
  rw [Word.restrict_map, h.image_layer_eq]

theorem Word.below_map {π : NodeEquiv} (h : IsShape π) (w : Word) (ρ : Th) :
    (w.map π).below ρ = (w.below ρ).map π := by
  unfold Word.below
  rw [Word.restrict_map, h.image_layer_lt]

/-! ## Nodes of the construction -/

theorem nodesBelow_subset_of_le {H : Th → LayerSpec} {α β : WithTop Th} (h : α ≤ β) :
    nodesBelow H α ⊆ nodesBelow H β :=
  fun _ ⟨η, hη, hn⟩ => ⟨η, lt_of_lt_of_le hη h, hn⟩

theorem layer_of_mem_D {ξ : Th} {n : Node} (h : n ∈ D ξ) : n.layer = ξ :=
  layer_of_mem_spec_nodes h

theorem mem_Dlt_iff {β : WithTop Th} {n : Node} :
    n ∈ Dlt β ↔ (n.layer : WithTop Th) < β ∧ n ∈ D n.layer :=
  mem_nodesBelow_spec

theorem layer_lt_of_mem_Dlt {β : WithTop Th} {n : Node} (h : n ∈ Dlt β) :
    (n.layer : WithTop Th) < β :=
  (mem_Dlt_iff.1 h).1

theorem mem_D_of_mem_Dlt {β : WithTop Th} {n : Node} (h : n ∈ Dlt β) : n ∈ D n.layer :=
  (mem_Dlt_iff.1 h).2

theorem mem_Dlt_of_mem_D {β : WithTop Th} {ξ : Th} {n : Node} (h : n ∈ D ξ)
    (hξ : (ξ : WithTop Th) < β) : n ∈ Dlt β :=
  ⟨ξ, hξ, h⟩

/-- The predecessors of a node of `D(ξ)` lie in `D_{<ξ}`. -/
theorem pred_subset_Dlt {ξ : Th} {n : Node} (h : n ∈ D ξ) : n.pred ⊆ Dlt ξ :=
  pred_subset_of_mem_spec_nodes h

/-- The predecessors of a node lie at earlier stages. -/
theorem layer_lt_of_mem_pred {ξ : Th} {n m : Node} (h : n ∈ D ξ) (hm : m ∈ n.pred) :
    m.layer < ξ :=
  Th.coe_lt_coe.1 (layer_lt_of_mem_Dlt (pred_subset_Dlt h hm))

/-! ## Admissible permutations -/

/-- `π` is admissible below `α`: it has the right shape, `π` and `π⁻¹` map `D_{<α}` into itself,
and the predecessors of the image of a node of `D_{<α}` are the images of its predecessors. -/
structure PRelab (α : WithTop Th) (π : NodeEquiv) : Prop where
  shape : IsShape π
  mem : ∀ t ∈ Dlt α, π.toEquiv t ∈ Dlt α
  mem_symm : ∀ t ∈ Dlt α, π.toEquiv.symm t ∈ Dlt α
  pred : ∀ t ∈ Dlt α, (π.toEquiv t).pred = π.toEquiv '' t.pred

/-- Admissible permutations: the permutations of §4. -/
abbrev Relab (π : NodeEquiv) : Prop := PRelab ⊤ π

namespace PRelab

variable {α β : WithTop Th} {π σ : NodeEquiv}

theorem mem_Dlt_iff (h : PRelab α π) (n : Node) : π.toEquiv n ∈ Dlt α ↔ n ∈ Dlt α := by
  refine ⟨fun hn => ?_, h.mem n⟩
  have := h.mem_symm _ hn
  rwa [Equiv.symm_apply_apply] at this

theorem pred_symm (h : PRelab α π) (t : Node) (ht : t ∈ Dlt α) :
    (π.toEquiv.symm t).pred = π.toEquiv.symm '' t.pred := by
  have h1 := h.pred _ (h.mem_symm t ht)
  rw [Equiv.apply_symm_apply] at h1
  rw [h1, Equiv.symm_image_image]

theorem symm (h : PRelab α π) : PRelab α π.symm where
  shape := h.shape.symm
  mem := h.mem_symm
  mem_symm t ht := by
    show π.toEquiv.symm.symm t ∈ _
    rw [Equiv.symm_symm]
    exact h.mem t ht
  pred t ht := h.pred_symm t ht

theorem refl : PRelab α NodeEquiv.refl where
  shape := IsShape.refl
  mem _ ht := ht
  mem_symm _ ht := ht
  pred _ _ := (Set.image_id' _).symm

theorem trans (h : PRelab α π) (h' : PRelab α σ) : PRelab α (π.trans σ) where
  shape := h.shape.trans h'.shape
  mem t ht := h'.mem _ (h.mem t ht)
  mem_symm t ht := h.mem_symm _ (h'.mem_symm t ht)
  pred t ht := by
    show (σ.toEquiv (π.toEquiv t)).pred = (π.toEquiv.trans σ.toEquiv) '' t.pred
    rw [h'.pred _ (h.mem t ht), h.pred t ht, Set.image_image]
    rfl

/-- Membership in a stage below `α` is invariant. -/
theorem mem_D_iff (h : PRelab α π) {ξ : Th} (hξ : (ξ : WithTop Th) < α) (n : Node) :
    π.toEquiv n ∈ D ξ ↔ n ∈ D ξ := by
  constructor
  · intro hn
    have h1 := (h.mem_Dlt_iff n).1 (mem_Dlt_of_mem_D hn hξ)
    have h2 := mem_D_of_mem_Dlt h1
    rwa [← h.shape.layer n, layer_of_mem_D hn] at h2
  · intro hn
    have h1 := h.mem n (mem_Dlt_of_mem_D hn hξ)
    have h2 := mem_D_of_mem_Dlt h1
    rwa [h.shape.layer n, layer_of_mem_D hn] at h2

theorem mono (h : PRelab β π) (hαβ : α ≤ β) : PRelab α π where
  shape := h.shape
  mem t ht := by
    obtain ⟨hl, hD⟩ := OCA.mem_Dlt_iff.1 ht
    refine OCA.mem_Dlt_iff.2 ⟨by rw [h.shape.layer]; exact hl, ?_⟩
    have := mem_D_of_mem_Dlt (h.mem t (nodesBelow_subset_of_le hαβ ht))
    exact this
  mem_symm t ht := by
    obtain ⟨hl, hD⟩ := OCA.mem_Dlt_iff.1 ht
    refine OCA.mem_Dlt_iff.2 ⟨by rw [h.shape.symm_layer]; exact hl, ?_⟩
    exact mem_D_of_mem_Dlt (h.mem_symm t (nodesBelow_subset_of_le hαβ ht))
  pred t ht := h.pred t (nodesBelow_subset_of_le hαβ ht)

/-- A permutation fixing a node of `D_{<α}` maps its set of predecessors onto itself. -/
theorem image_pred_of_fix (h : PRelab α π) {n : Node} (hn : n ∈ Dlt α)
    (hfix : π.toEquiv n = n) : π.toEquiv '' n.pred = n.pred := by
  rw [← h.pred n hn, hfix]

/-- Pointwise invariance of the predecessors on a set. -/
theorem pred_map_of_mem (h : PRelab α π) {n : Node} (hn : n ∈ Dlt α) :
    (π.toEquiv n).pred = π.toEquiv '' n.pred := h.pred n hn

end PRelab

end

end OCA
