import OCA.Construction.Perm.Action
import OCA.Construction.API
import OCA.Construction.Unfold

/-!
# PROOF.md §3 (置换): admissible permutations of the nodes

A bijection of nodes has the *shape* of a permutation of the construction if it sends Cohen nodes
to Cohen nodes, parent nodes to parent nodes of the same layer, and the `R` children of a parent
node `t` to `R` children of the image of `t` (layer numbers, slot numbers and the copy number `n`
are not touched: they are not part of the nodes).  It is *admissible below `α`* (`PRelab α π`) if
moreover at every parent node `t ∈ D_{<α}` the type `(e, 𝒳)` of `t` is sent to `(π ∘ e, π𝒳)`, and
the same holds for the inverse.  `Relab π` is admissibility at all layers.
-/

namespace OCA

open Classical

set_option linter.unusedSectionVars false

noncomputable section

/-! ## Shape -/

/-- The shape conditions. -/
structure IsShape (π : NodeEquiv) : Prop where
  parent : ∀ γ j i, ∃ j' i', π.toEquiv (.parent γ j i) = .parent γ j' i'
  rnode : ∀ γ j i k, ∃ j' i' k', π.toEquiv (.parent γ j i) = .parent γ j' i' ∧
    π.toEquiv (.rnode γ j i k) = .rnode γ j' i' k'

namespace IsShape

variable {π σ : NodeEquiv}

theorem layer (h : IsShape π) (n : Node) : (π.toEquiv n).layer = n.layer := by
  cases n with
  | cohen i => rw [π.map_cohen]; rfl
  | parent γ j i =>
    obtain ⟨j', i', h'⟩ := h.parent γ j i
    rw [h']; rfl
  | rnode γ j i k =>
    obtain ⟨j', i', k', -, h'⟩ := h.rnode γ j i k
    rw [h']; rfl

theorem par (h : IsShape π) (n : Node) : (π.toEquiv n).par = π.toEquiv n.par := by
  cases n with
  | cohen i =>
    show _ = π.toEquiv (.cohen i)
    rw [π.map_cohen]; rfl
  | parent γ j i =>
    obtain ⟨j', i', h'⟩ := h.parent γ j i
    show _ = π.toEquiv (.parent γ j i)
    rw [h']; rfl
  | rnode γ j i k =>
    obtain ⟨j', i', k', h1, h2⟩ := h.rnode γ j i k
    rw [h2]
    exact h1.symm

theorem symm (h : IsShape π) : IsShape π.symm := by
  constructor
  · intro γ j' i'
    show ∃ j i, π.toEquiv.symm (.parent γ j' i') = .parent γ j i
    have hπn : π.toEquiv (π.toEquiv.symm (.parent γ j' i')) = .parent γ j' i' :=
      Equiv.apply_symm_apply _ _
    generalize π.toEquiv.symm (.parent γ j' i') = n at hπn ⊢
    cases n with
    | cohen i => rw [π.map_cohen] at hπn; cases hπn
    | parent γ0 j i =>
      obtain ⟨j'', i'', h'⟩ := h.parent γ0 j i
      rw [h'] at hπn
      cases hπn
      exact ⟨j, i, rfl⟩
    | rnode γ0 j i k =>
      obtain ⟨_, _, _, -, h'⟩ := h.rnode γ0 j i k
      rw [h'] at hπn
      cases hπn
  · intro γ j' i' k'
    show ∃ j i k, π.toEquiv.symm (.parent γ j' i') = .parent γ j i ∧
      π.toEquiv.symm (.rnode γ j' i' k') = .rnode γ j i k
    have hπn : π.toEquiv (π.toEquiv.symm (.rnode γ j' i' k')) = .rnode γ j' i' k' :=
      Equiv.apply_symm_apply _ _
    generalize π.toEquiv.symm (.rnode γ j' i' k') = n at hπn ⊢
    cases n with
    | cohen i => rw [π.map_cohen] at hπn; cases hπn
    | parent γ0 j i =>
      obtain ⟨j'', i'', h'⟩ := h.parent γ0 j i
      rw [h'] at hπn
      cases hπn
    | rnode γ0 j i k =>
      obtain ⟨j'', i'', k'', h1, h2⟩ := h.rnode γ0 j i k
      rw [h2] at hπn
      cases hπn
      refine ⟨j, i, k, ?_, rfl⟩
      rw [Equiv.symm_apply_eq]
      exact h1.symm

theorem refl : IsShape NodeEquiv.refl :=
  ⟨fun γ j i => ⟨j, i, rfl⟩, fun γ j i k => ⟨j, i, k, rfl, rfl⟩⟩

theorem trans (h : IsShape π) (h' : IsShape σ) : IsShape (π.trans σ) := by
  constructor
  · intro γ j i
    obtain ⟨j₁, i₁, h₁⟩ := h.parent γ j i
    obtain ⟨j₂, i₂, h₂⟩ := h'.parent γ j₁ i₁
    refine ⟨j₂, i₂, ?_⟩
    simp only [NodeEquiv.trans_toEquiv, Equiv.trans_apply, h₁, h₂]
  · intro γ j i k
    obtain ⟨j₁, i₁, k₁, h₁, h₁'⟩ := h.rnode γ j i k
    obtain ⟨j₂, i₂, k₂, h₂, h₂'⟩ := h'.rnode γ j₁ i₁ k₁
    refine ⟨j₂, i₂, k₂, ?_, ?_⟩
    · simp only [NodeEquiv.trans_toEquiv, Equiv.trans_apply, h₁, h₂]
    · simp only [NodeEquiv.trans_toEquiv, Equiv.trans_apply, h₁', h₂']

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
    have := h.symm.layer n
    rw [NodeEquiv.symm_toEquiv] at this
    rw [this]
    exact hn

theorem image_layer_eq (h : IsShape π) (ρ : Th) :
    π.toEquiv '' {n | n.layer = ρ} = {n | n.layer = ρ} :=
  h.image_layer (fun l => l = ρ)

theorem image_layer_lt (h : IsShape π) (ρ : Th) :
    π.toEquiv '' {n | n.layer < ρ} = {n | n.layer < ρ} :=
  h.image_layer (fun l => l < ρ)

theorem symm_layer (h : IsShape π) (n : Node) : (π.toEquiv.symm n).layer = n.layer :=
  h.symm.layer n

theorem symm_par (h : IsShape π) (n : Node) : (π.toEquiv.symm n).par = π.toEquiv.symm n.par :=
  h.symm.par n

theorem isRNode_iff (h : IsShape π) (n : Node) : (π.toEquiv n).IsRNode ↔ n.IsRNode := by
  cases n with
  | cohen i => rw [π.map_cohen]; exact Iff.rfl
  | parent γ j i =>
    obtain ⟨j', i', h'⟩ := h.parent γ j i
    rw [h']; exact Iff.rfl
  | rnode γ j i k =>
    obtain ⟨_, _, _, -, h'⟩ := h.rnode γ j i k
    rw [h']; exact Iff.rfl

theorem apply_parent_isParent (h : IsShape π) (γ : Th) (j i : Dl) :
    (π.toEquiv (.parent γ j i)).IsParent := by
  obtain ⟨j', i', h'⟩ := h.parent γ j i
  rw [h']; trivial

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

/-! ## Types and predecessors -/

theorem typeImage_of_some {j : Dl} {τ : TypeData} (h : typeDec j = some τ) :
    typeImage j = Set.range τ.e := by
  unfold typeImage
  rw [h]

theorem typeImage_of_none {j : Dl} (h : typeDec j = none) : typeImage j = ∅ := by
  unfold typeImage
  rw [h]

theorem typeOf_parent (γ : Th) (j i : Dl) : typeOf (.parent γ j i) = typeDec j := rfl

theorem typeOf_cohen (i : Dl) : typeOf (.cohen i) = none := rfl

theorem typeOf_rnode (γ : Th) (j i k : Dl) : typeOf (.rnode γ j i k) = none := rfl

theorem imageOf_eq (t : Node) : imageOf t = match typeOf t with
    | some τ => Set.range τ.e
    | none => ∅ := rfl

theorem imageOf_map {π : NodeEquiv} {t : Node}
    (ht : typeOf (π.toEquiv t) = (typeOf t).map (TypeData.map π)) :
    imageOf (π.toEquiv t) = π.toEquiv '' imageOf t := by
  rw [imageOf_eq, imageOf_eq, ht]
  rcases Option.eq_none_or_eq_some (typeOf t) with h | ⟨τ, h⟩ <;> rw [h]
  · simp
  · simp [Set.range_comp]

theorem pred_parent (γ : Th) (j i : Dl) : (Node.parent γ j i).pred = typeImage j := rfl

theorem pred_rnode (γ : Th) (j i k : Dl) :
    (Node.rnode γ j i k).pred = insert (Node.parent γ j i) (typeImage j) := rfl

theorem typeImage_map {π : NodeEquiv} {j j' : Dl}
    (h : typeDec j' = (typeDec j).map (TypeData.map π)) :
    typeImage j' = π.toEquiv '' typeImage j := by
  rcases Option.eq_none_or_eq_some (typeDec j) with hj | ⟨τ, hj⟩
  · rw [hj] at h
    rw [typeImage_of_none h, typeImage_of_none hj, Set.image_empty]
  · rw [hj] at h
    rw [typeImage_of_some h, typeImage_of_some hj, TypeData.range_map]

/-- Predecessors of the image of a parent node. -/
theorem pred_map_parent {π : NodeEquiv} (hs : IsShape π) {γ : Th} {j i : Dl}
    (ht : typeOf (π.toEquiv (.parent γ j i)) = (typeOf (.parent γ j i)).map (TypeData.map π)) :
    (π.toEquiv (.parent γ j i)).pred = π.toEquiv '' (Node.parent γ j i).pred := by
  obtain ⟨j', i', h'⟩ := hs.parent γ j i
  rw [h'] at ht ⊢
  exact typeImage_map ht

/-- Predecessors of the image of an `R` node. -/
theorem pred_map_rnode {π : NodeEquiv} (hs : IsShape π) {γ : Th} {j i k : Dl}
    (ht : typeOf (π.toEquiv (.parent γ j i)) = (typeOf (.parent γ j i)).map (TypeData.map π)) :
    (π.toEquiv (.rnode γ j i k)).pred = π.toEquiv '' (Node.rnode γ j i k).pred := by
  obtain ⟨j', i', k', h1, h2⟩ := hs.rnode γ j i k
  rw [h2, pred_rnode, pred_rnode, Set.image_insert_eq, ← h1]
  rw [h1] at ht
  rw [typeImage_map ht]

theorem DownClosed.image {π : NodeEquiv} {J : Set Node} (hJ : DownClosed J)
    (hpred : ∀ n ∈ J, (π.toEquiv n).pred = π.toEquiv '' n.pred) : DownClosed (π.toEquiv '' J) := by
  rintro _ ⟨n, hn, rfl⟩
  rw [hpred n hn]
  exact Set.image_mono (hJ n hn)

/-! ## Node sets of the syntax -/

section NodesMap

variable {π σ : NodeEquiv}

theorem TData.mem_nodes {x : TData} {n : Node} :
    n ∈ x.nodes ↔ n ∈ x.parents ∨ (∃ t ξ y, x.stem t ξ = some y ∧ n ∈ y.nodes) ∨
      ∃ s ∈ x.side, (∃ i, s.par i = n) ∨ n ∈ s.F.nodes := by
  simp only [TData.nodes, Set.mem_union, Set.mem_iUnion, Set.mem_range, Option.mem_def,
    exists_prop, or_assoc]

theorem TData.nodes_map_subset (x : TData) : (x.map π).nodes ⊆ π.toEquiv '' x.nodes := by
  intro n hn
  rw [TData.mem_nodes] at hn
  rcases hn with hn | ⟨t, ξ, y, hy, hn⟩ | ⟨s, hs, ⟨i, rfl⟩ | hn⟩
  · obtain ⟨m, hm, rfl⟩ := hn
    exact ⟨m, TData.mem_nodes.2 (Or.inl hm), rfl⟩
  · rw [TData.map_stem, Option.map_eq_some_iff] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    rw [PCode.nodes_map] at hn
    obtain ⟨m, hm, rfl⟩ := hn
    exact ⟨m, TData.mem_nodes.2 (Or.inr (Or.inl ⟨_, ξ, y', hy', hm⟩)), rfl⟩
  · obtain ⟨s', hs', rfl⟩ := hs
    exact ⟨s'.par i, TData.mem_nodes.2 (Or.inr (Or.inr ⟨s', hs', Or.inl ⟨i, rfl⟩⟩)), rfl⟩
  · obtain ⟨s', hs', rfl⟩ := hs
    rw [SideItem.map_F, CCode.nodes_map] at hn
    obtain ⟨m, hm, rfl⟩ := hn
    exact ⟨m, TData.mem_nodes.2 (Or.inr (Or.inr ⟨s', hs', Or.inr hm⟩)), rfl⟩

theorem RData.nodes_map' (x : RData) : (x.map π).nodes = π.toEquiv '' x.nodes := rfl

theorem Cond.mem_nodes {p : Cond} {n : Node} :
    n ∈ p.nodes ↔ ∃ ξ, n ∈ (p ξ).t.nodes ∨ n ∈ (p ξ).r.nodes := by
  simp only [Cond.nodes, Set.mem_iUnion, Set.mem_union]

theorem Cond.nodes_map_subset (p : Cond) : (p.map π).nodes ⊆ π.toEquiv '' p.nodes := by
  intro n hn
  rw [Cond.mem_nodes] at hn
  obtain ⟨ξ, hn | hn⟩ := hn
  · rw [Cond.map_apply, LDatum.map_t] at hn
    obtain ⟨m, hm, rfl⟩ := TData.nodes_map_subset _ hn
    exact ⟨m, Cond.mem_nodes.2 ⟨ξ, Or.inl hm⟩, rfl⟩
  · rw [Cond.map_apply, LDatum.map_r, RData.nodes_map'] at hn
    obtain ⟨m, hm, rfl⟩ := hn
    exact ⟨m, Cond.mem_nodes.2 ⟨ξ, Or.inr hm⟩, rfl⟩

theorem Cond.nodes_map (p : Cond) : (p.map π).nodes = π.toEquiv '' p.nodes := by
  refine (Cond.nodes_map_subset p).antisymm ?_
  have h := Cond.nodes_map_subset (π := π.symm) (p.map π)
  rw [Cond.map_symm_map, NodeEquiv.symm_toEquiv] at h
  intro n hn
  obtain ⟨m, hm, rfl⟩ := hn
  obtain ⟨m', hm', hmm'⟩ := h hm
  rw [Equiv.symm_apply_eq] at hmm'
  rw [← hmm']
  exact hm'

theorem TData.map_congr {x : TData} (hx : x.Small)
    (h : ∀ n ∈ x.nodes, π.toEquiv n = σ.toEquiv n) : x.map π = x.map σ := by
  refine TData.ext' ?_ rfl (fun t ξ => ?_) ?_
  · exact Set.image_congr fun n hn => h n (TData.mem_nodes.2 (Or.inl hn))
  · rw [TData.map_stem, TData.map_stem]
    have hst : x.stem (π.toEquiv.symm t) ξ = x.stem (σ.toEquiv.symm t) ξ :=
      Perm.comp_symm_congr π.toEquiv σ.toEquiv (fun u => x.stem u ξ) none
        (fun u hu => h u (TData.mem_nodes.2 (Or.inl (hx.2.2.1 u ξ hu).1))) t
    rw [hst]
    rcases Option.eq_none_or_eq_some (x.stem (σ.toEquiv.symm t) ξ) with hy | ⟨y, hy⟩
    · rw [hy]; rfl
    · rw [hy]
      exact congrArg some (PCode.map_congr π σ fun n hn =>
        h n (TData.mem_nodes.2 (Or.inr (Or.inl ⟨_, ξ, y, hy, hn⟩))))
  · simp only [TData.map_side]
    refine Set.image_congr fun s hs => SideItem.ext' rfl (funext fun i => ?_) ?_
    · exact h _ (TData.mem_nodes.2 (Or.inr (Or.inr ⟨s, hs, Or.inl ⟨i, rfl⟩⟩)))
    · exact CCode.map_congr π σ fun n hn => h n (TData.mem_nodes.2 (Or.inr (Or.inr ⟨s, hs, Or.inr hn⟩)))

theorem RData.map_congr {x : RData} (hx : x.Small)
    (h : ∀ n ∈ x.nodes, π.toEquiv n = σ.toEquiv n) : x.map π = x.map σ := by
  refine RData.ext' (Set.image_congr h) rfl (fun r ξ => ?_)
  rw [RData.map_str, RData.map_str]
  exact Perm.comp_symm_congr π.toEquiv σ.toEquiv (fun u => x.str u ξ) false
    (fun u hu => h u (hx.2 u ξ (by simpa using hu)).1) r

theorem Cond.map_congr {p : Cond} (hp : p.Small)
    (h : ∀ n ∈ p.nodes, π.toEquiv n = σ.toEquiv n) : p.map π = p.map σ := by
  funext ξ
  rw [Cond.map_apply, Cond.map_apply]
  show LDatum.mk _ _ = LDatum.mk _ _
  rw [TData.map_congr (hp.2 ξ).1 fun n hn => h n (Cond.mem_nodes.2 ⟨ξ, Or.inl hn⟩),
    RData.map_congr (hp.2 ξ).2 fun n hn => h n (Cond.mem_nodes.2 ⟨ξ, Or.inr hn⟩)]

theorem Cond.map_eq_self {p : Cond} (hp : p.Small) (h : ∀ n ∈ p.nodes, π.toEquiv n = n) :
    p.map π = p :=
  (Cond.map_congr hp h).trans (Cond.map_refl p)

/-- The nodes used by a type. -/
def TypeData.nodes (τ : TypeData) : Set Node :=
  Set.range τ.e ∪ ⋃ x ∈ τ.tab, x.1.nodes ∪ x.2.1.supp ∪ x.2.2.nodes

theorem TypeData.map_congr {τ : TypeData} (hτ : ∀ x ∈ τ.tab, x.1.Small)
    (h : ∀ n ∈ τ.nodes, π.toEquiv n = σ.toEquiv n) : τ.map π = τ.map σ := by
  have hmem : ∀ x ∈ τ.tab, ∀ n, n ∈ x.1.nodes ∨ n ∈ x.2.1.supp ∨ n ∈ x.2.2.nodes →
      n ∈ τ.nodes := by
    intro x hx n hn
    refine Or.inr (Set.mem_iUnion₂.2 ⟨x, hx, ?_⟩)
    rcases hn with hn | hn | hn
    · exact Or.inl (Or.inl hn)
    · exact Or.inl (Or.inr hn)
    · exact Or.inr hn
  refine TypeData.ext' (funext fun m => h _ (Or.inl ⟨m, rfl⟩)) ?_
  simp only [TypeData.map_tab]
  refine Set.image_congr fun x hx => ?_
  simp only [TypeData.entryMap_apply, Prod.mk.injEq]
  refine ⟨Cond.map_congr (hτ x hx) fun n hn => h n (hmem x hx n (Or.inl hn)),
    Word.map_congr π σ fun n hn => h n (hmem x hx n (Or.inr (Or.inl hn))),
    PCode.map_congr π σ fun n hn => h n (hmem x hx n (Or.inr (Or.inr hn)))⟩

theorem TypeData.nodes_map_subset (τ : TypeData) : (τ.map π).nodes ⊆ π.toEquiv '' τ.nodes := by
  rintro n (⟨m, rfl⟩ | hn)
  · exact ⟨τ.e m, Or.inl ⟨m, rfl⟩, rfl⟩
  · obtain ⟨x, hx, hn⟩ := Set.mem_iUnion₂.1 hn
    obtain ⟨x0, hx0, rfl⟩ := hx
    have hsub : ∀ m, m ∈ x0.1.nodes ∨ m ∈ x0.2.1.supp ∨ m ∈ x0.2.2.nodes → m ∈ τ.nodes :=
      fun m hm => Or.inr (Set.mem_iUnion₂.2 ⟨x0, hx0, by
        rcases hm with hm | hm | hm
        · exact Or.inl (Or.inl hm)
        · exact Or.inl (Or.inr hm)
        · exact Or.inr hm⟩)
    simp only [TypeData.entryMap_apply] at hn
    rcases hn with (hn | hn) | hn
    · obtain ⟨m, hm, rfl⟩ := Cond.nodes_map_subset _ hn
      exact ⟨m, hsub m (Or.inl hm), rfl⟩
    · rw [Word.supp_map] at hn
      obtain ⟨m, hm, rfl⟩ := hn
      exact ⟨m, hsub m (Or.inr (Or.inl hm)), rfl⟩
    · rw [PCode.nodes_map] at hn
      obtain ⟨m, hm, rfl⟩ := hn
      exact ⟨m, hsub m (Or.inr (Or.inr hm)), rfl⟩

end NodesMap

theorem nodesBelow_subset_of_le {H : Th → LayerSpec} {α β : WithTop Th} (h : α ≤ β) :
    nodesBelow H α ⊆ nodesBelow H β :=
  fun _ ⟨η, hη, hn⟩ => ⟨η, lt_of_lt_of_le hη h, hn⟩

@[simp] theorem NodeEquiv.refl_symm : NodeEquiv.refl.symm = NodeEquiv.refl :=
  NodeEquiv.ext' (fun _ => rfl) (fun _ => rfl)

@[simp] theorem TypeData.map_refl (τ : TypeData) : τ.map NodeEquiv.refl = τ := by
  refine TypeData.ext' rfl ?_
  ext x
  simp only [TypeData.map_tab, Set.mem_image, TypeData.entryMap_apply, Cond.map_refl,
    Word.map_refl, PCode.map_refl]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-! ## Admissible permutations -/

/-- `π` is admissible below `α`: it has the right shape, and at every parent node of `D_{<α}` it
sends the type `(e, 𝒳)` to `(π ∘ e, π𝒳)`; the same for `π⁻¹`. -/
structure PRelab (α : WithTop Th) (π : NodeEquiv) : Prop where
  shape : IsShape π
  type : ∀ t ∈ Dlt α, typeOf (π.toEquiv t) = (typeOf t).map (TypeData.map π)
  type_symm : ∀ t ∈ Dlt α, typeOf (π.toEquiv.symm t) = (typeOf t).map (TypeData.map π.symm)

/-- Admissible permutations: the permutations of PROOF.md §3. -/
abbrev Relab (π : NodeEquiv) : Prop := PRelab ⊤ π

namespace PRelab

variable {α β : WithTop Th} {π σ : NodeEquiv}

theorem symm (h : PRelab α π) : PRelab α π.symm where
  shape := h.shape.symm
  type t ht := h.type_symm t ht
  type_symm t ht := by
    rw [NodeEquiv.symm_symm]
    exact h.type t ht

theorem mono (h : PRelab β π) (hαβ : α ≤ β) : PRelab α π where
  shape := h.shape
  type t ht := h.type t (nodesBelow_subset_of_le hαβ ht)
  type_symm t ht := h.type_symm t (nodesBelow_subset_of_le hαβ ht)

theorem refl : PRelab α NodeEquiv.refl where
  shape := IsShape.refl
  type t _ := by
    show typeOf t = _
    rcases Option.eq_none_or_eq_some (typeOf t) with h | ⟨τ, h⟩ <;> rw [h] <;> simp
  type_symm t _ := by
    show typeOf t = _
    rcases Option.eq_none_or_eq_some (typeOf t) with h | ⟨τ, h⟩ <;> rw [h] <;> simp

end PRelab

end

end OCA
