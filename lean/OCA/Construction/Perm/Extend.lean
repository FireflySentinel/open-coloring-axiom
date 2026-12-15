import OCA.Construction.Perm.Spec

/-!
# PROOF.md §3 (置换): extending permutations

* `ShapeData`: a bijection of the Cohen indices, for every layer `γ` a bijection of the parent
  indices `(j, i)`, and for every parent index a bijection of the child indices; it determines a
  bijection of the nodes of the right shape, and every such bijection arises this way
  (`ShapeData.ofShape`).
* `exists_relab_fixing`: an admissible permutation of the layers below `α` that fixes the part of a
  downward closed `I` below `α` pointwise extends to an admissible permutation of all layers fixing
  `I` pointwise (above `α` the type of a parent node is moved along, copy and child indices are
  kept).
* `exists_relab_prescribe`: moreover, on the layer `α` the images of at most `μ` nodes outside
  `I` can be prescribed, each in the fiber where the prefix sends it (Cohen nodes; parent nodes
  of type `(π∘e, π𝒳)`; children of `π t`), outside `I` and injectively (`|I| ≤ μ`).
* `exists_relab_glue`: coherent admissible permutations of increasing initial segments glue, and
  extend to an admissible permutation fixing `I`.
-/

namespace OCA

open Classical Cardinal

set_option linter.unusedSectionVars false

noncomputable section

/-! ## Shape data -/

/-- Data of a permutation of the right shape. -/
structure ShapeData where
  coh : Dl ≃ Dl
  P : Th → (Dl × Dl) ≃ (Dl × Dl)
  Q : Th → Dl × Dl → Dl ≃ Dl

namespace ShapeData

variable (s : ShapeData)

def fwd : Node → Node
  | .cohen i => .cohen (s.coh i)
  | .parent γ j i => .parent γ (s.P γ (j, i)).1 (s.P γ (j, i)).2
  | .rnode γ j i k => .rnode γ (s.P γ (j, i)).1 (s.P γ (j, i)).2 (s.Q γ (j, i) k)

def bwd : Node → Node
  | .cohen i => .cohen (s.coh.symm i)
  | .parent γ j i => .parent γ ((s.P γ).symm (j, i)).1 ((s.P γ).symm (j, i)).2
  | .rnode γ j i k => .rnode γ ((s.P γ).symm (j, i)).1 ((s.P γ).symm (j, i)).2
      ((s.Q γ ((s.P γ).symm (j, i))).symm k)

theorem bwd_fwd (n : Node) : s.bwd (s.fwd n) = n := by
  cases n with
  | cohen i => simp [fwd, bwd]
  | parent γ j i => simp [fwd, bwd]
  | rnode γ j i k => simp [fwd, bwd]

theorem fwd_bwd (n : Node) : s.fwd (s.bwd n) = n := by
  cases n with
  | cohen i => simp [fwd, bwd]
  | parent γ j i => simp [fwd, bwd]
  | rnode γ j i k => simp [fwd, bwd]

/-- The bijection of nodes. -/
def toNodeEquiv : NodeEquiv := ⟨⟨s.fwd, s.bwd, s.bwd_fwd, s.fwd_bwd⟩, s.coh, fun _ => rfl⟩

@[simp] theorem toNodeEquiv_apply (n : Node) : s.toNodeEquiv.toEquiv n = s.fwd n := rfl

@[simp] theorem toNodeEquiv_symm_apply (n : Node) : s.toNodeEquiv.toEquiv.symm n = s.bwd n := rfl

theorem isShape : IsShape s.toNodeEquiv :=
  ⟨fun _ _ _ => ⟨_, _, rfl⟩, fun _ _ _ _ => ⟨_, _, _, rfl, rfl⟩⟩

end ShapeData

/-- Components of a node. -/
def Node.jc : Node → Dl
  | .cohen i => i
  | .parent _ j _ => j
  | .rnode _ j _ _ => j

def Node.ic : Node → Dl
  | .cohen i => i
  | .parent _ _ i => i
  | .rnode _ _ i _ => i

def Node.kc : Node → Dl
  | .cohen i => i
  | .parent _ _ i => i
  | .rnode _ _ _ k => k

namespace IsShape

variable {π : NodeEquiv}

theorem apply_parent_eq (h : IsShape π) (γ : Th) (j i : Dl) :
    π.toEquiv (.parent γ j i) =
      .parent γ (π.toEquiv (.parent γ j i)).jc (π.toEquiv (.parent γ j i)).ic := by
  obtain ⟨j', i', h'⟩ := h.parent γ j i
  rw [h']
  rfl

theorem apply_rnode_eq (h : IsShape π) (γ : Th) (j i k : Dl) :
    π.toEquiv (.rnode γ j i k) =
      .rnode γ (π.toEquiv (.parent γ j i)).jc (π.toEquiv (.parent γ j i)).ic
        (π.toEquiv (.rnode γ j i k)).kc := by
  obtain ⟨j', i', k', h1, h2⟩ := h.rnode γ j i k
  rw [h1, h2]
  rfl

end IsShape

namespace ShapeData

variable {π : NodeEquiv}

/-- The parent part of a shape. -/
def ofShapeP (π : NodeEquiv) (h : IsShape π) (γ : Th) : (Dl × Dl) ≃ (Dl × Dl) where
  toFun ji := ((π.toEquiv (.parent γ ji.1 ji.2)).jc, (π.toEquiv (.parent γ ji.1 ji.2)).ic)
  invFun ji := ((π.toEquiv.symm (.parent γ ji.1 ji.2)).jc,
    (π.toEquiv.symm (.parent γ ji.1 ji.2)).ic)
  left_inv ji := by
    obtain ⟨j, i⟩ := ji
    show ((π.toEquiv.symm (.parent γ (π.toEquiv (.parent γ j i)).jc
        (π.toEquiv (.parent γ j i)).ic)).jc, _) = (j, i)
    rw [← h.apply_parent_eq γ j i, Equiv.symm_apply_apply]
    rfl
  right_inv ji := by
    obtain ⟨j, i⟩ := ji
    have h' := h.symm.apply_parent_eq γ j i
    rw [NodeEquiv.symm_toEquiv] at h'
    show ((π.toEquiv (.parent γ (π.toEquiv.symm (.parent γ j i)).jc
        (π.toEquiv.symm (.parent γ j i)).ic)).jc, _) = (j, i)
    rw [← h', Equiv.apply_symm_apply]
    rfl

/-- The child part of a shape. -/
def ofShapeQ (π : NodeEquiv) (h : IsShape π) (γ : Th) (ji : Dl × Dl) : Dl ≃ Dl where
  toFun k := (π.toEquiv (.rnode γ ji.1 ji.2 k)).kc
  invFun k := (π.toEquiv.symm (.rnode γ (ofShapeP π h γ ji).1 (ofShapeP π h γ ji).2 k)).kc
  left_inv k := by
    obtain ⟨j, i⟩ := ji
    show (π.toEquiv.symm (.rnode γ (π.toEquiv (.parent γ j i)).jc (π.toEquiv (.parent γ j i)).ic
      (π.toEquiv (.rnode γ j i k)).kc)).kc = k
    rw [← h.apply_rnode_eq γ j i k, Equiv.symm_apply_apply]
    rfl
  right_inv k := by
    obtain ⟨j, i⟩ := ji
    set j' := (π.toEquiv (.parent γ j i)).jc
    set i' := (π.toEquiv (.parent γ j i)).ic
    show (π.toEquiv (.rnode γ j i (π.toEquiv.symm (.rnode γ j' i' k)).kc)).kc = k
    have hp : π.toEquiv (.parent γ j i) = .parent γ j' i' := h.apply_parent_eq γ j i
    have hs := h.symm.apply_rnode_eq γ j' i' k
    rw [NodeEquiv.symm_toEquiv] at hs
    have hps : π.toEquiv.symm (.parent γ j' i') = .parent γ j i := by
      rw [Equiv.symm_apply_eq]; exact hp.symm
    rw [hps] at hs
    have hr : π.toEquiv.symm (.rnode γ j' i' k) =
        .rnode γ j i (π.toEquiv.symm (.rnode γ j' i' k)).kc := hs
    rw [← hr, Equiv.apply_symm_apply]
    rfl

/-- The data of a shape. -/
def ofShape (π : NodeEquiv) (h : IsShape π) : ShapeData :=
  ⟨π.coh, ofShapeP π h, ofShapeQ π h⟩

theorem ofShape_P (h : IsShape π) (γ : Th) (j i : Dl) :
    (ofShape π h).P γ (j, i) =
      ((π.toEquiv (.parent γ j i)).jc, (π.toEquiv (.parent γ j i)).ic) := rfl

theorem ofShape_fwd (h : IsShape π) (n : Node) : (ofShape π h).fwd n = π.toEquiv n := by
  cases n with
  | cohen i => exact (π.map_cohen i).symm
  | parent γ j i => exact (h.apply_parent_eq γ j i).symm
  | rnode γ j i k => exact (h.apply_rnode_eq γ j i k).symm

theorem toNodeEquiv_ofShape (h : IsShape π) : (ofShape π h).toNodeEquiv = π :=
  NodeEquiv.ext' (ofShape_fwd h) (fun _ => rfl)

end ShapeData

/-! ## Types and their codes -/

/-- `j` codes a type included at the layer `γ`. -/
def InclCode (γ : Th) (j : Dl) : Prop := ∃ τ, typeDec j = some τ ∧ Included spec γ τ

/-- Decoding with a default. -/
def decTy (j : Dl) : TypeData := (typeDec j).getD ⟨fun _ => .cohen (∅ : Set Th), ∅⟩

theorem decTy_of {j : Dl} {τ : TypeData} (h : typeDec j = some τ) : decTy j = τ := by
  simp [decTy, h]

theorem typeDec_typeEnc (τ : {τ : TypeData // τ.Small}) : typeDec (typeEnc τ) = some τ.1 := by
  have h : ∃ τ', typeEnc τ' = typeEnc τ := ⟨τ, rfl⟩
  unfold typeDec
  rw [dif_pos h, typeEnc.injective (Classical.choose_spec h)]

theorem typeEnc_eq_of_typeDec {j : Dl} {τ : TypeData} (h : typeDec j = some τ) (hs : τ.Small) :
    typeEnc ⟨τ, hs⟩ = j := by
  by_cases h' : ∃ τ', typeEnc τ' = j
  · unfold typeDec at h
    rw [dif_pos h'] at h
    have e := Option.some.inj h
    have : (⟨τ, hs⟩ : {τ : TypeData // τ.Small}) = Classical.choose h' := Subtype.ext e.symm
    rw [this]
    exact Classical.choose_spec h'
  · unfold typeDec at h
    rw [dif_neg h'] at h
    cases h

theorem InclCode.small_map {γ : Th} {j : Dl} (h : InclCode γ j) (σ : NodeEquiv) :
    ((decTy j).map σ).Small := by
  obtain ⟨τ, hτ, hinc⟩ := h
  rw [decTy_of hτ]
  exact hinc.1.map σ

/-- `σ` moves the types included at `γ` among themselves. -/
def Good (σ : NodeEquiv) (γ : Th) : Prop :=
  ∀ τ, Included spec γ τ → Included spec γ (τ.map σ) ∧ Included spec γ (τ.map σ.symm)

theorem PRelab.good {σ : NodeEquiv} {γ : Th} (h : PRelab γ σ) : Good σ γ :=
  fun _ hτ => ⟨h.included_map le_rfl hτ, h.symm.included_map le_rfl hτ⟩

section Shift

variable (σ : NodeEquiv) (γ : Th) (f : Dl → Dl ≃ Dl)

/-- Parent indices of an included type `τ` go to the type `σ τ`, copies by `f`. -/
def shiftFun (ji : Dl × Dl) : Dl × Dl :=
  if h : InclCode γ ji.1 then (typeEnc ⟨(decTy ji.1).map σ, h.small_map σ⟩, f ji.1 ji.2) else ji

/-- The inverse of `shiftFun`. -/
def shiftInv (ji : Dl × Dl) : Dl × Dl :=
  if h : InclCode γ ji.1 then
    (typeEnc ⟨(decTy ji.1).map σ.symm, h.small_map σ.symm⟩,
      (f (typeEnc ⟨(decTy ji.1).map σ.symm, h.small_map σ.symm⟩)).symm ji.2)
  else ji

variable {σ γ f}

theorem shiftFun_of {j i : Dl} {τ : TypeData} (hτ : typeDec j = some τ)
    (hinc : Included spec γ τ) :
    shiftFun σ γ f (j, i) = (typeEnc ⟨τ.map σ, hinc.1.map σ⟩, f j i) := by
  have h : InclCode γ j := ⟨τ, hτ, hinc⟩
  unfold shiftFun
  rw [dif_pos h]
  refine Prod.ext (congrArg typeEnc (Subtype.ext ?_)) rfl
  show (decTy j).map σ = τ.map σ
  rw [decTy_of hτ]

theorem shiftFun_of_not {j i : Dl} (h : ¬ InclCode γ j) : shiftFun σ γ f (j, i) = (j, i) := by
  unfold shiftFun
  rw [dif_neg h]

theorem shiftInv_of {j i : Dl} {τ : TypeData} (hτ : typeDec j = some τ)
    (hinc : Included spec γ τ) :
    shiftInv σ γ f (j, i) = (typeEnc ⟨τ.map σ.symm, hinc.1.map σ.symm⟩,
      (f (typeEnc ⟨τ.map σ.symm, hinc.1.map σ.symm⟩)).symm i) := by
  have h : InclCode γ j := ⟨τ, hτ, hinc⟩
  have he : typeEnc ⟨(decTy j).map σ.symm, h.small_map σ.symm⟩ =
      typeEnc ⟨τ.map σ.symm, hinc.1.map σ.symm⟩ :=
    congrArg typeEnc (Subtype.ext (by show (decTy j).map σ.symm = τ.map σ.symm; rw [decTy_of hτ]))
  unfold shiftInv
  rw [dif_pos h]
  exact Prod.ext he (by show (f _).symm i = (f _).symm i; rw [he])

theorem shiftInv_of_not {j i : Dl} (h : ¬ InclCode γ j) : shiftInv σ γ f (j, i) = (j, i) := by
  unfold shiftInv
  rw [dif_neg h]

theorem shift_left_inv (hg : Good σ γ) (ji : Dl × Dl) :
    shiftInv σ γ f (shiftFun σ γ f ji) = ji := by
  obtain ⟨j, i⟩ := ji
  by_cases h : InclCode γ j
  · obtain ⟨τ, hτ, hinc⟩ := h
    rw [shiftFun_of hτ hinc, shiftInv_of (typeDec_typeEnc _) (hg τ hinc).1]
    have h2 : typeEnc ⟨(τ.map σ).map σ.symm, (hg τ hinc).1.1.map σ.symm⟩ = j := by
      rw [← typeEnc_eq_of_typeDec hτ hinc.1]
      exact congrArg typeEnc (Subtype.ext (TypeData.map_symm_map σ τ))
    refine Prod.ext h2 ?_
    show (f _).symm (f j i) = i
    rw [h2, Equiv.symm_apply_apply]
  · rw [shiftFun_of_not h, shiftInv_of_not h]

theorem shift_right_inv (hg : Good σ γ) (ji : Dl × Dl) :
    shiftFun σ γ f (shiftInv σ γ f ji) = ji := by
  obtain ⟨j, i⟩ := ji
  by_cases h : InclCode γ j
  · obtain ⟨τ, hτ, hinc⟩ := h
    rw [shiftInv_of hτ hinc, shiftFun_of (typeDec_typeEnc _) (hg τ hinc).2]
    have h2 : typeEnc ⟨(τ.map σ.symm).map σ, (hg τ hinc).2.1.map σ⟩ = j := by
      rw [← typeEnc_eq_of_typeDec hτ hinc.1]
      exact congrArg typeEnc (Subtype.ext (TypeData.map_map_symm σ τ))
    exact Prod.ext h2 (Equiv.apply_symm_apply _ _)
  · rw [shiftInv_of_not h, shiftFun_of_not h]

variable (σ γ f)

/-- The shift of parent indices, when `σ` is good at `γ` (otherwise the identity). -/
def shiftP : (Dl × Dl) ≃ (Dl × Dl) :=
  if hg : Good σ γ then ⟨shiftFun σ γ f, shiftInv σ γ f, shift_left_inv hg, shift_right_inv hg⟩
  else Equiv.refl _

variable {σ γ f}

theorem shiftP_apply (hg : Good σ γ) (ji : Dl × Dl) : shiftP σ γ f ji = shiftFun σ γ f ji := by
  unfold shiftP
  rw [dif_pos hg]
  rfl

theorem shiftP_symm_apply (hg : Good σ γ) (ji : Dl × Dl) :
    (shiftP σ γ f).symm ji = shiftInv σ γ f ji := by
  unfold shiftP
  rw [dif_pos hg]
  rfl

theorem shiftP_apply_of_not (hg : ¬ Good σ γ) (ji : Dl × Dl) : shiftP σ γ f ji = ji := by
  unfold shiftP
  rw [dif_neg hg]
  rfl

end Shift

/-! ## The extension -/

/-- Input of the extension: the data of the prefix, the length `α` of the prefix, and the free
choices at the later layers (Cohen indices, child indices, copy indices). -/
structure ExtInput where
  d₀ : ShapeData
  α : Th
  cohN : Dl ≃ Dl
  QN : Th → Dl × Dl → Dl ≃ Dl
  f : Th → Dl → Dl ≃ Dl

namespace ExtInput

variable (E : ExtInput)

def coh : Dl ≃ Dl := if Th.zero < E.α then E.d₀.coh else E.cohN

def Q (γ : Th) : Dl × Dl → Dl ≃ Dl := if γ.succ < E.α then E.d₀.Q γ else E.QN γ

/-- The parent bijections, by recursion on the layers. -/
def P : Th → (Dl × Dl) ≃ (Dl × Dl) :=
  WellFoundedLT.fix fun γ IH =>
    if γ < E.α then E.d₀.P γ
    else shiftP (ShapeData.toNodeEquiv
      ⟨E.coh, fun η => if h : η < γ then IH η h else Equiv.refl _, E.Q⟩) γ (E.f γ)

/-- The data below the layer `γ`. -/
def lowerData (γ : Th) : ShapeData := ⟨E.coh, fun η => if η < γ then E.P η else Equiv.refl _, E.Q⟩

/-- The permutation built below the layer `γ`. -/
def low (γ : Th) : NodeEquiv := (E.lowerData γ).toNodeEquiv

theorem P_eq (γ : Th) :
    E.P γ = if γ < E.α then E.d₀.P γ else shiftP (E.low γ) γ (E.f γ) := by
  unfold P
  exact WellFoundedLT.fix_eq _ γ

/-- The data. -/
def data : ShapeData := ⟨E.coh, E.P, E.Q⟩

/-- The extended permutation. -/
def π : NodeEquiv := E.data.toNodeEquiv

theorem isShape : IsShape E.π := E.data.isShape

theorem π_cohen (i : Dl) : E.π.toEquiv (.cohen i) = .cohen (E.coh i) := rfl

theorem π_parent (γ : Th) (j i : Dl) :
    E.π.toEquiv (.parent γ j i) = .parent γ (E.P γ (j, i)).1 (E.P γ (j, i)).2 := rfl

theorem π_rnode (γ : Th) (j i k : Dl) :
    E.π.toEquiv (.rnode γ j i k) = .rnode γ (E.P γ (j, i)).1 (E.P γ (j, i)).2 (E.Q γ (j, i) k) :=
  rfl

theorem π_symm_parent (γ : Th) (j i : Dl) :
    E.π.toEquiv.symm (.parent γ j i) =
      .parent γ ((E.P γ).symm (j, i)).1 ((E.P γ).symm (j, i)).2 := rfl

theorem low_agree (γ : Th) (n : Node) (hn : n.layer < γ) : (E.low γ).toEquiv n = E.π.toEquiv n := by
  cases n with
  | cohen i => rfl
  | parent η j i =>
    have h : η < γ := hn
    have hP : (E.lowerData γ).P η = E.P η := if_pos h
    show Node.parent η ((E.lowerData γ).P η (j, i)).1 ((E.lowerData γ).P η (j, i)).2 = _
    rw [hP]
    rfl
  | rnode η j i k =>
    have h : η < γ := lt_trans (Th.lt_succ η) hn
    have hP : (E.lowerData γ).P η = E.P η := if_pos h
    show Node.rnode η ((E.lowerData γ).P η (j, i)).1 ((E.lowerData γ).P η (j, i)).2
      ((E.lowerData γ).Q η (j, i) k) = _
    rw [hP]
    rfl

theorem π_lt (n : Node) (hn : n.layer < E.α) : E.π.toEquiv n = E.d₀.fwd n := by
  cases n with
  | cohen i =>
    have h : Th.zero < E.α := hn
    show Node.cohen ((if Th.zero < E.α then E.d₀.coh else E.cohN) i) = _
    rw [if_pos h]
    rfl
  | parent η j i =>
    have h : η < E.α := hn
    rw [π_parent, P_eq, if_pos h]
    rfl
  | rnode η j i k =>
    have h : η.succ < E.α := hn
    have h' : η < E.α := lt_trans (Th.lt_succ η) h
    rw [π_rnode, P_eq, if_pos h']
    show Node.rnode η _ _ ((if η.succ < E.α then E.d₀.Q η else E.QN η) (j, i) k) = _
    rw [if_pos h]
    rfl

theorem π_cohen_ge (h : ¬ Th.zero < E.α) (i : Dl) : E.π.toEquiv (.cohen i) = .cohen (E.cohN i) := by
  show Node.cohen ((if Th.zero < E.α then E.d₀.coh else E.cohN) i) = _
  rw [if_neg h]

theorem P_ge {γ : Th} (h : ¬ γ < E.α) : E.P γ = shiftP (E.low γ) γ (E.f γ) := by
  rw [P_eq, if_neg h]

theorem Q_ge {γ : Th} (h : ¬ γ.succ < E.α) : E.Q γ = E.QN γ := by
  show (if γ.succ < E.α then E.d₀.Q γ else E.QN γ) = _
  rw [if_neg h]

/-- The extension is admissible, if the prefix is. -/
theorem relab (h₀ : PRelab E.α E.d₀.toNodeEquiv) : Relab E.π := by
  have hag₀ : ∀ n : Node, (n.layer : WithTop Th) < E.α →
      E.d₀.toNodeEquiv.toEquiv n = E.π.toEquiv n :=
    fun n hn => (E.π_lt n (Th.coe_lt_coe.1 hn)).symm
  have claim : ∀ η : Th, ∀ t ∈ D η,
      typeOf (E.π.toEquiv t) = (typeOf t).map (TypeData.map E.π) ∧
      typeOf (E.π.toEquiv.symm t) = (typeOf t).map (TypeData.map E.π.symm) := by
    intro η
    induction η using WellFoundedLT.induction with
    | ind η ih =>
      intro t ht
      have hpre : PRelab η E.π :=
        ⟨E.isShape, fun t' ht' => (ih _ (Th.coe_lt_coe.1 (layer_lt_of_mem_Dlt ht'))
            t' (mem_Dlt_iff.1 ht').2).1,
          fun t' ht' => (ih _ (Th.coe_lt_coe.1 (layer_lt_of_mem_Dlt ht'))
            t' (mem_Dlt_iff.1 ht').2).2⟩
      have hlow : PRelab η (E.low η) :=
        hpre.congr (E.lowerData η).isShape fun n hn => (E.low_agree η n (Th.coe_lt_coe.1 hn)).symm
      have hlag : ∀ n : Node, (n.layer : WithTop Th) < η → E.π.toEquiv n = (E.low η).toEquiv n :=
        fun n hn => (E.low_agree η n (Th.coe_lt_coe.1 hn)).symm
      have hlags := symm_agree E.isShape (E.lowerData η).isShape hlag
      cases t with
      | cohen i =>
        refine ⟨?_, ?_⟩
        · rw [E.π_cohen]; rfl
        · show typeOf (Node.cohen _) = _; rfl
      | rnode γ j i k =>
        refine ⟨?_, ?_⟩
        · rw [E.π_rnode]; rfl
        · obtain ⟨_, _, _, -, h'⟩ := E.isShape.symm.rnode γ j i k
          rw [NodeEquiv.symm_toEquiv] at h'
          rw [h']; rfl
      | parent γ j i =>
        obtain ⟨hγ, τ, hτ, hinc⟩ := parent_mem_D ht
        subst hγ
        have hnodes : ∀ n ∈ τ.nodes, (n.layer : WithTop Th) < γ :=
          fun n hn => Th.coe_lt_coe.2 (layer_lt_of_included hinc hn)
        have hsmall := tab_small_of_included hinc
        by_cases hα : γ < E.α
        · have hD0 : Node.parent γ j i ∈ Dlt E.α := ⟨γ, Th.coe_lt_coe.2 hα, ht⟩
          have hlt : ∀ n : Node, (n.layer : WithTop Th) < γ → (n.layer : WithTop Th) < E.α :=
            fun n hn => lt_trans hn (Th.coe_lt_coe.2 hα)
          refine ⟨?_, ?_⟩
          · rw [← hag₀ (.parent γ j i) (Th.coe_lt_coe.2 hα), h₀.type _ hD0, typeOf_parent, hτ]
            exact congrArg some (TypeData.map_congr hsmall fun n hn =>
              hag₀ n (hlt n (hnodes n hn)))
          · have hs0 := symm_agree h₀.shape E.isShape hag₀
            rw [← hs0 (.parent γ j i) (Th.coe_lt_coe.2 hα), h₀.type_symm _ hD0, typeOf_parent,
              hτ]
            exact congrArg some (TypeData.map_congr hsmall fun n hn =>
              hs0 n (hlt n (hnodes n hn)))
        · have hg : Good (E.low γ) γ := hlow.good
          refine ⟨?_, ?_⟩
          · rw [E.π_parent, E.P_ge hα, shiftP_apply hg, shiftFun_of hτ hinc, typeOf_parent,
              typeOf_parent, typeDec_typeEnc, hτ]
            exact congrArg some (TypeData.map_congr hsmall fun n hn =>
              (hlag n (hnodes n hn)).symm)
          · rw [E.π_symm_parent, E.P_ge hα, shiftP_symm_apply hg, shiftInv_of hτ hinc,
              typeOf_parent, typeOf_parent, typeDec_typeEnc, hτ]
            exact congrArg some (TypeData.map_congr hsmall fun n hn =>
              (hlags n (hnodes n hn)).symm)
  exact ⟨E.isShape, fun t ht => (claim _ t (mem_Dlt_iff.1 ht).2).1,
    fun t ht => (claim _ t (mem_Dlt_iff.1 ht).2).2⟩

/-- The extension fixes a downward closed set pointwise, if the prefix and the free choices do. -/
theorem fix (h₀ : PRelab E.α E.d₀.toNodeEquiv) {I : Set Node} (hI : DownClosed I)
    (hfix₀ : ∀ n ∈ I, n.layer < E.α → E.d₀.fwd n = n)
    (hcoh : ¬ Th.zero < E.α → ∀ i, Node.cohen i ∈ I → E.cohN i = i)
    (hQ : ∀ γ j i k, Node.rnode γ j i k ∈ I → ¬ γ.succ < E.α → E.QN γ (j, i) k = k)
    (hf : ∀ γ j i, Node.parent γ j i ∈ I → ¬ γ < E.α → InclCode γ j → E.f γ j i = i) :
    ∀ n ∈ I, E.π.toEquiv n = n := by
  have hrel := E.relab h₀
  have key : ∀ η : Th, ∀ n ∈ I, n.layer = η → E.π.toEquiv n = n := by
    intro η
    induction η using WellFoundedLT.induction with
    | ind η ih =>
      intro n hn hnη
      by_cases hα : n.layer < E.α
      · rw [E.π_lt n hα]
        exact hfix₀ n hn hα
      cases n with
      | cohen i =>
        rw [E.π_cohen_ge hα, hcoh hα i hn]
      | parent γ j i =>
        have hγ : ¬ γ < E.α := hα
        have hγη : γ = η := hnη
        rw [E.π_parent, E.P_ge hγ]
        by_cases hg : Good (E.low γ) γ
        · rw [shiftP_apply hg]
          by_cases hc : InclCode γ j
          · obtain ⟨τ, hτ, hinc⟩ := hc
            rw [shiftFun_of hτ hinc]
            have hfixτ : τ.map (E.low γ) = τ := by
              have hsub : ∀ m ∈ τ.nodes, m ∈ I ∧ m.layer < γ := by
                intro m hm
                refine ⟨?_, layer_lt_of_included hinc hm⟩
                have hpred : typeImage j ⊆ I := hI _ hn
                rw [typeImage_of_some hτ] at hpred
                rcases hm with hm | hm
                · exact hpred hm
                · obtain ⟨x, hx, hm⟩ := Set.mem_iUnion₂.1 hm
                  obtain ⟨-, h2, h3, h4⟩ := hinc.2.2.2.2.1 x hx
                  rcases hm with (hm | hm) | hm
                  · exact hpred (h2 hm)
                  · exact hpred (h3 hm)
                  · exact hpred (h4 hm)
              refine (TypeData.map_congr (σ := NodeEquiv.refl) (tab_small_of_included hinc)
                fun m hm => ?_).trans (TypeData.map_refl τ)
              obtain ⟨hmI, hml⟩ := hsub m hm
              rw [E.low_agree γ m hml]
              exact ih m.layer (hγη ▸ hml) m hmI rfl
            have he : typeEnc ⟨τ.map (E.low γ), hinc.1.map (E.low γ)⟩ = j := by
              rw [← typeEnc_eq_of_typeDec hτ hinc.1]
              exact congrArg typeEnc (Subtype.ext hfixτ)
            rw [he, hf γ j i hn hγ ⟨τ, hτ, hinc⟩]
          · rw [shiftFun_of_not hc]
        · rw [shiftP_apply_of_not hg]
      | rnode γ j i k =>
        have hγ : ¬ γ.succ < E.α := hα
        have hpI : Node.parent γ j i ∈ I := hI _ hn (Set.mem_insert _ _)
        have hsη : γ.succ = η := hnη
        have hpfix : E.π.toEquiv (.parent γ j i) = .parent γ j i :=
          ih γ (hsη ▸ Th.lt_succ γ) _ hpI rfl
        rw [E.π_parent] at hpfix
        obtain ⟨-, h1, h2⟩ := Node.parent.inj hpfix
        have hP : E.P γ (j, i) = (j, i) := Prod.ext h1 h2
        rw [E.π_rnode, E.Q_ge hγ, hQ γ j i k hn hγ, hP]
  exact fun n hn => key n.layer n hn rfl

end ExtInput

/-! ## Fixing a downward closed set -/

/-- PROOF.md §3: an admissible permutation of the layers below `α` fixing the part of a downward
closed `I` below `α` pointwise extends to an admissible permutation fixing `I` pointwise. -/
theorem exists_relab_fixing {α : WithTop Th} {π₀ : NodeEquiv} (h₀ : PRelab α π₀) {I : Set Node}
    (hI : DownClosed I) (hfix : ∀ n ∈ I, (n.layer : WithTop Th) < α → π₀.toEquiv n = n) :
    ∃ π : NodeEquiv, Relab π ∧ (∀ n : Node, (n.layer : WithTop Th) < α →
      π.toEquiv n = π₀.toEquiv n) ∧ ∀ n ∈ I, π.toEquiv n = n := by
  cases α with
  | top => exact ⟨π₀, h₀, fun _ _ => rfl, fun n hn => hfix n hn (WithTop.coe_lt_top _)⟩
  | coe α =>
    let E : ExtInput := ⟨ShapeData.ofShape π₀ h₀.shape, α, Equiv.refl _, fun _ _ => Equiv.refl _,
      fun _ _ => Equiv.refl _⟩
    have hd : E.d₀.toNodeEquiv = π₀ := ShapeData.toNodeEquiv_ofShape h₀.shape
    have h₀' : PRelab E.α E.d₀.toNodeEquiv := by rw [hd]; exact h₀
    refine ⟨E.π, E.relab h₀', fun n hn => ?_, E.fix h₀' hI ?_ ?_ ?_ ?_⟩
    · rw [E.π_lt n (Th.coe_lt_coe.1 hn)]
      exact ShapeData.ofShape_fwd h₀.shape n
    · intro n hn hl
      rw [ShapeData.ofShape_fwd h₀.shape n]
      exact hfix n hn (Th.coe_lt_coe.2 hl)
    · intro _ _ _; rfl
    · intro _ _ _ _ _ _; rfl
    · intro _ _ _ _ _ _; rfl

/-! ## Prescribing images on one layer -/

theorem μc_lt_δ : μc < #Dl := lt_trans (Order.lt_succ μc) θc_lt_δ

instance : Infinite Dl := Cardinal.infinite_iff.2 aleph0_le_δ

/-- Extending an injection of at most `μ` indices to a permutation of `Dl` fixing a set of at most
`μ` indices. -/
theorem exists_perm_extend (A : Set Dl) (g : Dl → Dl) (F : Set Dl) (hA : #A ≤ μc)
    (hF : #F ≤ μc) (hinj : Set.InjOn g A) (hAF : ∀ a ∈ A, a ∉ F) (hgF : ∀ a ∈ A, g a ∉ F) :
    ∃ e : Dl ≃ Dl, (∀ a ∈ A, e a = g a) ∧ ∀ x ∈ F, e x = x := by
  have hFc : #(Fᶜ : Set Dl) = #Dl := mk_compl_of_infinite F (lt_of_le_of_lt hF μc_lt_δ)
  let Y := {x : Dl // ¬ x ∈ F}
  let s : Set Y := {y | y.1 ∈ A}
  let emb : s ↪ Y := ⟨fun y => ⟨g y.1.1, hgF _ y.2⟩, fun y y' h => by
    have h' := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext (hinj y.2 y'.2 h'))⟩
  have hs : #s < #Y := by
    have h1 : #s ≤ #A := by
      refine Cardinal.mk_le_of_injective (f := fun y : s => (⟨y.1.1, y.2⟩ : A)) ?_
      intro y y' h
      have h2 := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext h2)
    have h2 : #Y = #Dl := hFc
    rw [h2]
    exact lt_of_le_of_lt (h1.trans hA) μc_lt_δ
  obtain ⟨e, he⟩ := Cardinal.extend_function_of_lt emb hs ⟨Equiv.refl _⟩
  refine ⟨Equiv.Perm.subtypeCongr (Equiv.refl {x // x ∈ F}) e, fun a ha => ?_, fun x hx => ?_⟩
  · rw [Equiv.Perm.subtypeCongr.apply, dif_neg (hAF a ha)]
    have := he ⟨⟨a, hAF a ha⟩, ha⟩
    rw [this]
    rfl
  · rw [Equiv.Perm.subtypeCongr.apply, dif_pos hx]
    rfl

/-- A choice of such an extension (the identity if the hypotheses fail). -/
def permExt (A : Set Dl) (g : Dl → Dl) (F : Set Dl) : Dl ≃ Dl :=
  if h : #A ≤ μc ∧ #F ≤ μc ∧ Set.InjOn g A ∧ (∀ a ∈ A, a ∉ F) ∧ (∀ a ∈ A, g a ∉ F) then
    Classical.choose (exists_perm_extend A g F h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
  else Equiv.refl _

theorem permExt_spec {A : Set Dl} {g : Dl → Dl} {F : Set Dl} (hA : #A ≤ μc) (hF : #F ≤ μc)
    (hinj : Set.InjOn g A) (hAF : ∀ a ∈ A, a ∉ F) (hgF : ∀ a ∈ A, g a ∉ F) :
    (∀ a ∈ A, permExt A g F a = g a) ∧ ∀ x ∈ F, permExt A g F x = x := by
  have h : #A ≤ μc ∧ #F ≤ μc ∧ Set.InjOn g A ∧ (∀ a ∈ A, a ∉ F) ∧ (∀ a ∈ A, g a ∉ F) :=
    ⟨hA, hF, hinj, hAF, hgF⟩
  unfold permExt
  rw [dif_pos h]
  exact Classical.choose_spec (exists_perm_extend A g F h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)

/-- `b` lies in the fiber where the prefix `π₀` sends the fiber of `a`: Cohen nodes, parent nodes
of the same layer whose type is the `π₀`-image of the type of `a`, children of `π₀ (t a)`. -/
def FiberTarget (π₀ : NodeEquiv) : Node → Node → Prop
  | .cohen _, .cohen _ => True
  | .parent γ j _, .parent γ' j' _ => γ' = γ ∧ typeDec j' = (typeDec j).map (TypeData.map π₀)
  | .rnode γ j i _, .rnode γ' j' i' _ => γ' = γ ∧ π₀.toEquiv (.parent γ j i) = .parent γ j' i'
  | _, _ => False

theorem mk_preimage_le {f : Dl → Node} (hf : Function.Injective f) (S : Set Node) :
    #(f ⁻¹' S) ≤ #S :=
  Cardinal.mk_le_of_injective (f := fun x : f ⁻¹' S => (⟨f x.1, x.2⟩ : S))
    fun x y h => Subtype.ext (hf (congrArg Subtype.val h))

/-- PROOF.md §3: given an admissible permutation of the layers below `α` fixing the part of a
downward closed `I` (`|I| ≤ μ`) below `α`, and at most `μ` nodes of `D(α)` outside `I` with
prescribed pairwise distinct images outside `I` in the fibers where the prefix sends them, there is
an admissible permutation of all layers extending the prefix, realizing the prescribed images and
fixing `I` pointwise. -/
theorem exists_relab_prescribe {α : Th} {π₀ : NodeEquiv} (h₀ : PRelab α π₀) {I : Set Node}
    (hI : DownClosed I) (hIc : #I ≤ μc)
    (hfix : ∀ n ∈ I, n.layer < α → π₀.toEquiv n = n) {A : Set Node} (hAc : #A ≤ μc)
    (hAD : ∀ a ∈ A, a ∈ D α) (hAI : ∀ a ∈ A, a ∉ I) {g : Node → Node}
    (hg : ∀ a ∈ A, FiberTarget π₀ a (g a)) (hgI : ∀ a ∈ A, g a ∉ I) (hinj : Set.InjOn g A) :
    ∃ π : NodeEquiv, Relab π ∧ (∀ n : Node, n.layer < α → π.toEquiv n = π₀.toEquiv n) ∧
      (∀ a ∈ A, π.toEquiv a = g a) ∧ ∀ n ∈ I, π.toEquiv n = n := by
  -- the shapes of the prescribed images
  have hgc : ∀ i, Node.cohen i ∈ A → g (.cohen i) = .cohen (g (.cohen i)).jc := by
    intro i hi
    have := hg _ hi
    generalize g (.cohen i) = b at this ⊢
    cases b with
    | cohen i' => rfl
    | parent _ _ _ => exact this.elim
    | rnode _ _ _ _ => exact this.elim
  have hgp : ∀ γ j i, Node.parent γ j i ∈ A → ∃ j', g (.parent γ j i) =
      .parent γ j' (g (.parent γ j i)).ic ∧ typeDec j' = (typeDec j).map (TypeData.map π₀) := by
    intro γ j i hi
    have := hg _ hi
    generalize g (.parent γ j i) = b at this ⊢
    cases b with
    | parent γ' j' i' =>
      obtain ⟨rfl, h2⟩ := this
      exact ⟨j', rfl, h2⟩
    | cohen _ => exact this.elim
    | rnode _ _ _ _ => exact this.elim
  have hgr : ∀ γ j i k, Node.rnode γ j i k ∈ A → g (.rnode γ j i k) =
      .rnode γ (π₀.toEquiv (.parent γ j i)).jc (π₀.toEquiv (.parent γ j i)).ic
        (g (.rnode γ j i k)).kc := by
    intro γ j i k hk
    have := hg _ hk
    generalize g (.rnode γ j i k) = b at this ⊢
    cases b with
    | rnode γ' j' i' k' =>
      obtain ⟨rfl, h2⟩ := this
      rw [h2]
      rfl
    | cohen _ => exact this.elim
    | parent _ _ _ => exact this.elim
  -- a type with a copy in `I` is fixed
  have htypefix : ∀ j i0 τ, typeDec j = some τ → Included spec α τ → Node.parent α j i0 ∈ I →
      τ.map π₀ = τ := by
    intro j i0 τ hτ hinc hI0
    have hpred : typeImage j ⊆ I := hI _ hI0
    rw [typeImage_of_some hτ] at hpred
    refine (TypeData.map_congr (σ := NodeEquiv.refl) (tab_small_of_included hinc)
      fun m hm => ?_).trans (TypeData.map_refl τ)
    refine hfix m ?_ (layer_lt_of_included hinc hm)
    rcases hm with hm | hm
    · exact hpred hm
    · obtain ⟨x, hx, hm⟩ := Set.mem_iUnion₂.1 hm
      obtain ⟨-, h2, h3, h4⟩ := hinc.2.2.2.2.1 x hx
      rcases hm with (hm | hm) | hm
      · exact hpred (h2 hm)
      · exact hpred (h3 hm)
      · exact hpred (h4 hm)
  -- the index data
  let cohG : Dl → Dl := fun i => (g (.cohen i)).jc
  let parG : Th → Dl → Dl → Dl := fun γ j i => (g (.parent γ j i)).ic
  let rG : Th → Dl × Dl → Dl → Dl := fun γ ji k => (g (.rnode γ ji.1 ji.2 k)).kc
  have hcoh : #(Node.cohen ⁻¹' A) ≤ μc ∧ #(Node.cohen ⁻¹' I) ≤ μc ∧
      Set.InjOn cohG (Node.cohen ⁻¹' A) ∧ (∀ a ∈ Node.cohen ⁻¹' A, a ∉ Node.cohen ⁻¹' I) ∧
      (∀ a ∈ Node.cohen ⁻¹' A, cohG a ∉ Node.cohen ⁻¹' I) := by
    have hinjC : Function.Injective Node.cohen := fun _ _ h => Node.cohen.inj h
    refine ⟨(mk_preimage_le hinjC A).trans hAc, (mk_preimage_le hinjC I).trans hIc, ?_,
      fun a ha => hAI _ ha, fun a ha => ?_⟩
    · intro i hi i' hi' h
      have h' : g (.cohen i) = g (.cohen i') := by
        rw [hgc i hi, hgc i' hi']
        exact congrArg Node.cohen h
      exact hinjC (hinj hi hi' h')
    · show Node.cohen (g (.cohen a)).jc ∉ I
      rw [← hgc a ha]
      exact hgI _ ha
  have hpar : ∀ γ j, #(Node.parent γ j ⁻¹' A) ≤ μc ∧ #(Node.parent γ j ⁻¹' I) ≤ μc ∧
      Set.InjOn (parG γ j) (Node.parent γ j ⁻¹' A) ∧
      (∀ a ∈ Node.parent γ j ⁻¹' A, a ∉ Node.parent γ j ⁻¹' I) ∧
      (∀ a ∈ Node.parent γ j ⁻¹' A, parG γ j a ∉ Node.parent γ j ⁻¹' I) := by
    intro γ j
    have hinjP : Function.Injective (Node.parent γ j) := fun _ _ h => by cases h; rfl
    refine ⟨(mk_preimage_le hinjP A).trans hAc, (mk_preimage_le hinjP I).trans hIc, ?_,
      fun a ha => hAI _ ha, ?_⟩
    · intro i hi i' hi' h
      obtain ⟨hγ, τ, hτ, hinc⟩ := parent_mem_D (hAD _ hi)
      obtain ⟨j1, h1, e1⟩ := hgp γ j i hi
      obtain ⟨j2, h2, e2⟩ := hgp γ j i' hi'
      rw [hτ] at e1 e2
      have hjj : j1 = j2 := by
        rw [← typeEnc_eq_of_typeDec e1 (hinc.1.map π₀), ← typeEnc_eq_of_typeDec e2 (hinc.1.map π₀)]
      have h' : g (.parent γ j i) = g (.parent γ j i') := by
        rw [h1, h2, hjj]
        exact congrArg (Node.parent γ j2) h
      exact hinjP (hinj hi hi' h')
    · intro i hi hF
      obtain ⟨hγ, τ, hτ, hinc⟩ := parent_mem_D (hAD _ hi)
      subst hγ
      obtain ⟨j1, h1, e1⟩ := hgp γ j i hi
      have hfx := htypefix j _ τ hτ hinc hF
      rw [hτ] at e1
      have e1' : typeDec j1 = some τ := by rw [e1]; exact congrArg some hfx
      have hj1 : j1 = j := by
        rw [← typeEnc_eq_of_typeDec e1' hinc.1, ← typeEnc_eq_of_typeDec hτ hinc.1]
      apply hgI _ hi
      rw [h1, hj1]
      exact hF
  have hr : ∀ γ (ji : Dl × Dl), #(Node.rnode γ ji.1 ji.2 ⁻¹' A) ≤ μc ∧
      #(Node.rnode γ ji.1 ji.2 ⁻¹' I) ≤ μc ∧
      Set.InjOn (rG γ ji) (Node.rnode γ ji.1 ji.2 ⁻¹' A) ∧
      (∀ a ∈ Node.rnode γ ji.1 ji.2 ⁻¹' A, a ∉ Node.rnode γ ji.1 ji.2 ⁻¹' I) ∧
      (∀ a ∈ Node.rnode γ ji.1 ji.2 ⁻¹' A, rG γ ji a ∉ Node.rnode γ ji.1 ji.2 ⁻¹' I) := by
    rintro γ ⟨j, i⟩
    have hinjR : Function.Injective (Node.rnode γ j i) := fun _ _ h => by cases h; rfl
    refine ⟨(mk_preimage_le hinjR A).trans hAc, (mk_preimage_le hinjR I).trans hIc, ?_,
      fun a ha => hAI _ ha, ?_⟩
    · intro k hk k' hk' h
      have h' : g (.rnode γ j i k) = g (.rnode γ j i k') := by
        rw [hgr γ j i k hk, hgr γ j i k' hk']
        exact congrArg _ h
      exact hinjR (hinj hk hk' h')
    · intro k hk hF
      have hpI : Node.parent γ j i ∈ I := hI _ hF (Set.mem_insert _ _)
      obtain ⟨-, hs, -⟩ := parent_mem_D_of_rnode (hAD _ hk)
      have hlt : γ < α := hs ▸ Th.lt_succ γ
      have hpf := hfix _ hpI hlt
      apply hgI _ hk
      rw [hgr γ j i k hk, hpf]
      exact hF
  -- the extension
  let E : ExtInput := ⟨ShapeData.ofShape π₀ h₀.shape, α,
    permExt (Node.cohen ⁻¹' A) cohG (Node.cohen ⁻¹' I),
    fun γ ji => permExt (Node.rnode γ ji.1 ji.2 ⁻¹' A) (rG γ ji) (Node.rnode γ ji.1 ji.2 ⁻¹' I),
    fun γ j => permExt (Node.parent γ j ⁻¹' A) (parG γ j) (Node.parent γ j ⁻¹' I)⟩
  have hd : E.d₀.toNodeEquiv = π₀ := ShapeData.toNodeEquiv_ofShape h₀.shape
  have h₀' : PRelab E.α E.d₀.toNodeEquiv := by rw [hd]; exact h₀
  have hfwd : ∀ n, E.d₀.fwd n = π₀.toEquiv n := ShapeData.ofShape_fwd h₀.shape
  have hrel := E.relab h₀'
  have hcohS := permExt_spec hcoh.1 hcoh.2.1 hcoh.2.2.1 hcoh.2.2.2.1 hcoh.2.2.2.2
  have hparS : ∀ γ j, _ := fun γ j => permExt_spec (hpar γ j).1 (hpar γ j).2.1 (hpar γ j).2.2.1
    (hpar γ j).2.2.2.1 (hpar γ j).2.2.2.2
  have hrS : ∀ γ ji, _ := fun γ ji => permExt_spec (hr γ ji).1 (hr γ ji).2.1 (hr γ ji).2.2.1
    (hr γ ji).2.2.2.1 (hr γ ji).2.2.2.2
  have hagree : ∀ n : Node, n.layer < α → E.π.toEquiv n = π₀.toEquiv n :=
    fun n hn => (E.π_lt n hn).trans (hfwd n)
  refine ⟨E.π, hrel, hagree, fun a ha => ?_, E.fix h₀' hI (fun n hn hl => (hfwd n).trans
      (hfix n hn hl)) (fun _ i hi => (hcohS.2 i hi)) (fun γ j i k hk _ => (hrS γ (j, i)).2 k hk)
      (fun γ j i hi _ _ => (hparS γ j).2 i hi)⟩
  have hl := layer_of_mem_D (hAD a ha)
  cases a with
  | cohen i =>
    have hα : ¬ Th.zero < E.α := by
      show ¬ Th.zero < α
      rw [← hl]
      exact lt_irrefl _
    rw [E.π_cohen_ge hα, hgc i ha]
    exact congrArg Node.cohen ((hcohS.1 i ha))
  | parent γ j i =>
    obtain ⟨hγ, τ, hτ, hinc⟩ := parent_mem_D (hAD _ ha)
    subst hγ
    have hα : ¬ γ < E.α := lt_irrefl γ
    have hlow : PRelab γ (E.low γ) :=
      (hrel.mono le_top).congr (E.lowerData γ).isShape
        fun n hn => (E.low_agree γ n (Th.coe_lt_coe.1 hn)).symm
    obtain ⟨j1, h1, e1⟩ := hgp γ j i ha
    rw [hτ] at e1
    have hmap : τ.map (E.low γ) = τ.map π₀ :=
      TypeData.map_congr (tab_small_of_included hinc) fun n hn => by
        have hnl := layer_lt_of_included hinc hn
        rw [E.low_agree γ n hnl]
        exact hagree n hnl
    rw [E.π_parent, E.P_ge hα, shiftP_apply hlow.good, shiftFun_of hτ hinc, h1]
    have hj : typeEnc ⟨τ.map (E.low γ), hinc.1.map (E.low γ)⟩ = j1 := by
      rw [← typeEnc_eq_of_typeDec (e1 : typeDec j1 = some (τ.map π₀)) (hinc.1.map π₀)]
      exact congrArg typeEnc (Subtype.ext hmap)
    rw [hj]
    exact congrArg (Node.parent γ j1) ((hparS γ j).1 i ha)
  | rnode γ j i k =>
    obtain ⟨-, hs, -⟩ := parent_mem_D_of_rnode (hAD _ ha)
    have hα : ¬ γ.succ < E.α := by
      show ¬ γ.succ < α
      rw [hs]
      exact lt_irrefl _
    have hlt : γ < α := hs ▸ Th.lt_succ γ
    have hP := hagree (.parent γ j i) hlt
    rw [E.π_parent] at hP
    rw [E.π_rnode, E.Q_ge hα, hgr γ j i k ha, ← hP]
    exact congrArg _ ((hrS γ (j, i)).1 k ha)

/-! ## Gluing at limits -/

/-- The data glued from coherent shapes. -/
def glueData {ι : Type} (lam : ι → Th) (σs : ι → NodeEquiv) (hσ : ∀ k, IsShape (σs k)) :
    ShapeData where
  coh := if h : ∃ k, Th.zero < lam k then
    (ShapeData.ofShape (σs (Classical.choose h)) (hσ _)).coh else Equiv.refl _
  P η := if h : ∃ k, η < lam k then
    (ShapeData.ofShape (σs (Classical.choose h)) (hσ _)).P η else Equiv.refl _
  Q η := if h : ∃ k, η.succ < lam k then
    (ShapeData.ofShape (σs (Classical.choose h)) (hσ _)).Q η else fun _ => Equiv.refl _

/-- Coherent shapes on increasing initial segments glue to one shape. -/
theorem exists_glue {ι : Type} (lam : ι → Th) (σs : ι → NodeEquiv) (hσ : ∀ k, IsShape (σs k))
    (hcoh : ∀ k k' (n : Node), n.layer < lam k → n.layer < lam k' →
      (σs k).toEquiv n = (σs k').toEquiv n) :
    ∃ σ : NodeEquiv, IsShape σ ∧
      ∀ k (n : Node), n.layer < lam k → σ.toEquiv n = (σs k).toEquiv n := by
  refine ⟨(glueData lam σs hσ).toNodeEquiv, ShapeData.isShape _, fun k n hn => ?_⟩
  rw [ShapeData.toNodeEquiv_apply]
  cases n with
  | cohen i =>
    have h : ∃ k, Th.zero < lam k := ⟨k, hn⟩
    have hc : (glueData lam σs hσ).coh =
        (ShapeData.ofShape (σs (Classical.choose h)) (hσ _)).coh := by
      unfold glueData; exact dif_pos h
    rw [← hcoh (Classical.choose h) k (.cohen i) (Classical.choose_spec h) hn,
      ← ShapeData.ofShape_fwd (hσ (Classical.choose h))]
    show Node.cohen ((glueData lam σs hσ).coh i) = _
    rw [hc]
    rfl
  | parent η j i =>
    have h : ∃ k, η < lam k := ⟨k, hn⟩
    have hp : (glueData lam σs hσ).P η =
        (ShapeData.ofShape (σs (Classical.choose h)) (hσ _)).P η := by
      unfold glueData; exact dif_pos h
    rw [← hcoh (Classical.choose h) k (.parent η j i) (Classical.choose_spec h) hn,
      ← ShapeData.ofShape_fwd (hσ (Classical.choose h))]
    show Node.parent η ((glueData lam σs hσ).P η (j, i)).1 ((glueData lam σs hσ).P η (j, i)).2 = _
    rw [hp]
    rfl
  | rnode η j i k' =>
    have h1 : ∃ k, η.succ < lam k := ⟨k, hn⟩
    have h0 : ∃ k, η < lam k := ⟨k, lt_trans (Th.lt_succ η) hn⟩
    have hp : (glueData lam σs hσ).P η =
        (ShapeData.ofShape (σs (Classical.choose h0)) (hσ _)).P η := by
      unfold glueData; exact dif_pos h0
    have hq : (glueData lam σs hσ).Q η =
        (ShapeData.ofShape (σs (Classical.choose h1)) (hσ _)).Q η := by
      unfold glueData; exact dif_pos h1
    have hP : (ShapeData.ofShape (σs (Classical.choose h0)) (hσ _)).P η (j, i) =
        (ShapeData.ofShape (σs (Classical.choose h1)) (hσ _)).P η (j, i) := by
      rw [ShapeData.ofShape_P, ShapeData.ofShape_P,
        hcoh (Classical.choose h0) (Classical.choose h1) (.parent η j i)
          (Classical.choose_spec h0) (lt_trans (Th.lt_succ η) (Classical.choose_spec h1))]
    rw [← hcoh (Classical.choose h1) k (.rnode η j i k') (Classical.choose_spec h1) hn,
      ← ShapeData.ofShape_fwd (hσ (Classical.choose h1))]
    show Node.rnode η ((glueData lam σs hσ).P η (j, i)).1 ((glueData lam σs hσ).P η (j, i)).2
      ((glueData lam σs hσ).Q η (j, i) k') = _
    rw [hp, hq, hP]
    rfl

/-- The union of increasing initial segments of layers is an initial segment. -/
theorem exists_bound {ι : Type} (lam : ι → Th) :
    ∃ β : WithTop Th, ∀ η : Th, (η : WithTop Th) < β ↔ ∃ k, η < lam k := by
  by_cases hS : ∃ η : Th, ∀ k, ¬ η < lam k
  · let S : Set Th := {η | ∀ k, ¬ η < lam k}
    have hne : S.Nonempty := hS
    refine ⟨(wellFounded_lt.min S hne : Th), fun η => ⟨fun hη => ?_, ?_⟩⟩
    · by_contra hc
      have hηS : η ∈ S := fun k hk => hc ⟨k, hk⟩
      exact wellFounded_lt.not_lt_min S hηS (Th.coe_lt_coe.1 hη)
    · rintro ⟨k, hk⟩
      rw [Th.coe_lt_coe]
      by_contra hle
      have hle' : wellFounded_lt.min S hne ≤ η := not_lt.1 hle
      exact wellFounded_lt.min_mem S hne k (lt_of_le_of_lt hle' hk)
  · refine ⟨⊤, fun η => ⟨fun _ => ?_, fun _ => WithTop.coe_lt_top η⟩⟩
    by_contra hc
    exact hS ⟨η, fun k hk => hc ⟨k, hk⟩⟩

/-- PROOF.md §5.6: coherent admissible permutations of increasing initial segments, each fixing
the corresponding part of a downward closed `I`, glue and extend to an admissible permutation
fixing `I` pointwise. -/
theorem exists_relab_glue {ι : Type} (lam : ι → Th) (σs : ι → NodeEquiv)
    (hσ : ∀ k, PRelab (lam k) (σs k))
    (hcoh : ∀ k k' (n : Node), n.layer < lam k → n.layer < lam k' →
      (σs k).toEquiv n = (σs k').toEquiv n)
    {I : Set Node} (hI : DownClosed I)
    (hfix : ∀ k, ∀ n ∈ I, n.layer < lam k → (σs k).toEquiv n = n) :
    ∃ π : NodeEquiv, Relab π ∧ (∀ k (n : Node), n.layer < lam k → π.toEquiv n = (σs k).toEquiv n) ∧
      ∀ n ∈ I, π.toEquiv n = n := by
  obtain ⟨σ, hσS, hag⟩ := exists_glue lam σs (fun k => (hσ k).shape) hcoh
  obtain ⟨β, hβ⟩ := exists_bound lam
  have hPR : PRelab β σ := by
    have hk : ∀ k, PRelab (lam k) σ := fun k =>
      (hσ k).congr hσS fun n hn => (hag k n (Th.coe_lt_coe.1 hn)).symm
    refine ⟨hσS, fun t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨k, hkt⟩ := (hβ _).1 (layer_lt_of_mem_Dlt ht)
      exact (hk k).type t (mem_Dlt_iff.2 ⟨Th.coe_lt_coe.2 hkt, (mem_Dlt_iff.1 ht).2⟩)
    · obtain ⟨k, hkt⟩ := (hβ _).1 (layer_lt_of_mem_Dlt ht)
      exact (hk k).type_symm t (mem_Dlt_iff.2 ⟨Th.coe_lt_coe.2 hkt, (mem_Dlt_iff.1 ht).2⟩)
  obtain ⟨π, hπ, hπag, hπI⟩ := exists_relab_fixing hPR hI fun n hn hl => by
    obtain ⟨k, hk⟩ := (hβ _).1 hl
    rw [hag k n hk]
    exact hfix k n hn hk
  exact ⟨π, hπ, fun k n hn => by rw [hπag n ((hβ _).2 ⟨k, hn⟩), hag k n hn], hπI⟩

/-! ## The interfaces used in §5 and §6 -/

/-- Helpers for `FiberTarget` with the identity prefix. -/
theorem FiberTarget.cohen (π₀ : NodeEquiv) (i i' : Dl) : FiberTarget π₀ (.cohen i) (.cohen i') :=
  trivial

theorem FiberTarget.parent_refl {γ : Th} {j i j' i' : Dl} (h : typeDec j' = typeDec j) :
    FiberTarget NodeEquiv.refl (.parent γ j i) (.parent γ j' i') := by
  show γ = γ ∧ typeDec j' = (typeDec j).map (TypeData.map NodeEquiv.refl)
  refine ⟨rfl, ?_⟩
  rw [h]
  rcases Option.eq_none_or_eq_some (typeDec j) with h0 | ⟨τ, h0⟩ <;> rw [h0] <;> simp

theorem FiberTarget.rnode_refl {γ : Th} {j i k k' : Dl} :
    FiberTarget NodeEquiv.refl (.rnode γ j i k) (.rnode γ j i k') :=
  show γ = γ ∧ NodeEquiv.refl.toEquiv (.parent γ j i) = .parent γ j i from ⟨rfl, rfl⟩

/-- PROOF.md §3, last sentence, with the identity on the layers below `β`: at the layer `β`,
countably many nodes of `D(β)` outside `I` can be sent to prescribed pairwise distinct nodes outside
`I` in their fibers (Cohen nodes anywhere; parent nodes to parents of the same type; `R` nodes to
siblings), by an admissible permutation fixing `I ∪ D_{<β}` pointwise. -/
theorem exists_relab_fix_prescribe {β : Th} {I : Set Node} (hI : DownClosed I) (hIc : #I ≤ μc)
    {A : Set Node} (hA : A.Countable) (hAD : ∀ a ∈ A, a ∈ D β) (hAI : ∀ a ∈ A, a ∉ I)
    {g : Node → Node} (hg : ∀ a ∈ A, FiberTarget NodeEquiv.refl a (g a))
    (hgI : ∀ a ∈ A, g a ∉ I) (hinj : Set.InjOn g A) :
    ∃ ρ : NodeEquiv, Relab ρ ∧ (∀ n ∈ I ∪ Dlt β, ρ.toEquiv n = n) ∧
      ∀ a ∈ A, ρ.toEquiv a = g a := by
  have hAc : #A ≤ μc :=
    (Cardinal.mk_le_aleph0_iff.2 hA.to_subtype).trans aleph0_le_μc
  obtain ⟨ρ, hρ, hlt, hpre, hfix⟩ := exists_relab_prescribe (π₀ := NodeEquiv.refl) PRelab.refl hI
    hIc (fun _ _ _ => rfl) hAc hAD hAI hg hgI hinj
  refine ⟨ρ, hρ, fun n hn => ?_, hpre⟩
  rcases hn with hn | hn
  · exact hfix n hn
  · exact hlt n (Th.coe_lt_coe.1 (layer_lt_of_mem_Dlt hn))

section GlueApply

variable {ι : Type} {lam : ι → Th} {σs : ι → NodeEquiv} {hσ : ∀ k, IsShape (σs k)}

theorem glue_cohen (h : ∃ k, Th.zero < lam k) (i : Dl) :
    (glueData lam σs hσ).toNodeEquiv.toEquiv (.cohen i) =
      (σs (Classical.choose h)).toEquiv (.cohen i) := by
  have hc : (glueData lam σs hσ).coh =
      (ShapeData.ofShape (σs (Classical.choose h)) (hσ _)).coh := by
    unfold glueData; exact dif_pos h
  show Node.cohen ((glueData lam σs hσ).coh i) = _
  rw [hc]
  exact ((σs (Classical.choose h)).map_cohen i).symm

theorem glue_parent {η : Th} (h : ∃ k, η < lam k) (j i : Dl) :
    (glueData lam σs hσ).toNodeEquiv.toEquiv (.parent η j i) =
      (σs (Classical.choose h)).toEquiv (.parent η j i) := by
  have hp : (glueData lam σs hσ).P η =
      (ShapeData.ofShape (σs (Classical.choose h)) (hσ _)).P η := by
    unfold glueData; exact dif_pos h
  show Node.parent η ((glueData lam σs hσ).P η (j, i)).1 ((glueData lam σs hσ).P η (j, i)).2 = _
  rw [hp, ← ShapeData.ofShape_fwd (hσ (Classical.choose h))]
  rfl

theorem glue_rnode {η : Th} (h0 : ∃ k, η < lam k) (h1 : ∃ k, η.succ < lam k) (j i k' : Dl) :
    (glueData lam σs hσ).toNodeEquiv.toEquiv (.rnode η j i k') =
      .rnode η ((σs (Classical.choose h0)).toEquiv (.parent η j i)).jc
        ((σs (Classical.choose h0)).toEquiv (.parent η j i)).ic
        ((σs (Classical.choose h1)).toEquiv (.rnode η j i k')).kc := by
  have hp : (glueData lam σs hσ).P η =
      (ShapeData.ofShape (σs (Classical.choose h0)) (hσ _)).P η := by
    unfold glueData; exact dif_pos h0
  have hq : (glueData lam σs hσ).Q η =
      (ShapeData.ofShape (σs (Classical.choose h1)) (hσ _)).Q η := by
    unfold glueData; exact dif_pos h1
  show Node.rnode η ((glueData lam σs hσ).P η (j, i)).1 ((glueData lam σs hσ).P η (j, i)).2
    ((glueData lam σs hσ).Q η (j, i) k') = _
  rw [hp, hq]
  rfl

end GlueApply

/-- PROOF.md §5.6: an increasing sequence of cuts `ξ j` and admissible permutations `π j`, all
fixing the downward closed `I` pointwise, with `π k` agreeing with `π j` on `I ∪ D_{<ξ j}` for
`j ≤ k`, has an admissible limit fixing `I` and agreeing with every `π j` on `I ∪ D_{<ξ j}`. -/
theorem relab_glue {I : Set Node} (hI : DownClosed I) (ξ : ℕ → WithTop Th) (hξ : Monotone ξ)
    (π : ℕ → NodeEquiv) (hπ : ∀ j, Relab (π j)) (hπI : ∀ j, ∀ n ∈ I, (π j).toEquiv n = n)
    (hag : ∀ j k, j ≤ k → ∀ n ∈ I ∪ Dlt (ξ j), (π k).toEquiv n = (π j).toEquiv n) :
    ∃ π' : NodeEquiv, Relab π' ∧ (∀ n ∈ I, π'.toEquiv n = n) ∧
      ∀ j, ∀ n ∈ I ∪ Dlt (ξ j), π'.toEquiv n = (π j).toEquiv n := by
  have hcoh : ∀ j k, ∀ n ∈ Dlt (ξ j), n ∈ Dlt (ξ k) → (π j).toEquiv n = (π k).toEquiv n := by
    intro j k n hj hk
    rcases le_total j k with hjk | hkj
    · exact (hag j k hjk n (Or.inr hj)).symm
    · exact hag k j hkj n (Or.inr hk)
  by_cases htop : ∃ j, ξ j = ⊤
  · obtain ⟨j0, hj0⟩ := htop
    refine ⟨π j0, hπ j0, hπI j0, fun j n hn => ?_⟩
    rcases hn with hn | hn
    · rw [hπI j0 n hn, hπI j n hn]
    · rcases le_total j j0 with h1 | h1
      · exact hag j j0 h1 n (Or.inr hn)
      · have hn' : n ∈ Dlt (ξ j0) := by
          rw [hj0]
          exact nodesBelow_subset_of_le le_top hn
        exact (hag j0 j h1 n (Or.inr hn')).symm
  · have hne : ∀ j, ξ j ≠ ⊤ := fun j hj => htop ⟨j, hj⟩
    let lam : ℕ → Th := fun j => (ξ j).untop (hne j)
    have hlam : ∀ j, ((lam j : Th) : WithTop Th) = ξ j := fun j => WithTop.coe_untop _ _
    let σ := (glueData lam π (fun j => (hπ j).shape)).toNodeEquiv
    have hmem : ∀ k (n : Node), n.layer < lam k → n ∈ D n.layer → n ∈ Dlt (ξ k) := by
      intro k n hl hn
      rw [← hlam k]
      exact OCA.mem_Dlt_iff.2 ⟨Th.coe_lt_coe.2 hl, hn⟩
    have hD : ∀ j, ∀ n ∈ Dlt (ξ j), σ.toEquiv n = (π j).toEquiv n := by
      intro j n hn
      obtain ⟨hl, hnD⟩ := OCA.mem_Dlt_iff.1 hn
      have hlj : n.layer < lam j := Th.coe_lt_coe.1 (by rw [hlam j]; exact hl)
      cases n with
      | cohen i =>
        have h : ∃ k, Th.zero < lam k := ⟨j, hlj⟩
        rw [glue_cohen h]
        exact hcoh _ j _ (hmem _ _ (Classical.choose_spec h) hnD) hn
      | parent η j' i =>
        have h : ∃ k, η < lam k := ⟨j, hlj⟩
        rw [glue_parent h]
        exact hcoh _ j _ (hmem _ _ (Classical.choose_spec h) hnD) hn
      | rnode η j' i k' =>
        have h0 : ∃ k, η < lam k := ⟨j, lt_trans (Th.lt_succ η) hlj⟩
        have h1 : ∃ k, η.succ < lam k := ⟨j, hlj⟩
        rw [glue_rnode h0 h1]
        have hpD := (parent_mem_D_of_rnode hnD).1
        have hpar0 := hmem _ (.parent η j' i) (Classical.choose_spec h0) hpD
        have hpar1 := hmem _ (.parent η j' i) (lt_trans (Th.lt_succ η) (Classical.choose_spec h1))
          hpD
        have hn1 := hmem _ (.rnode η j' i k') (Classical.choose_spec h1) hnD
        rw [hcoh _ _ _ hpar0 hpar1, ← (hπ (Classical.choose h1)).shape.apply_rnode_eq η j' i k']
        exact hcoh _ j _ hn1 hn
    have hIσ : ∀ n ∈ I, (∃ k, n.layer < lam k) → σ.toEquiv n = n := by
      rintro n hn ⟨k, hk⟩
      cases n with
      | cohen i =>
        have h : ∃ k, Th.zero < lam k := ⟨k, hk⟩
        rw [glue_cohen h]
        exact hπI _ _ hn
      | parent η j' i =>
        have h : ∃ k, η < lam k := ⟨k, hk⟩
        rw [glue_parent h]
        exact hπI _ _ hn
      | rnode η j' i k' =>
        have hp : Node.parent η j' i ∈ I := hI _ hn (Set.mem_insert _ _)
        have h0 : ∃ k, η < lam k := ⟨k, lt_trans (Th.lt_succ η) hk⟩
        have h1 : ∃ k, η.succ < lam k := ⟨k, hk⟩
        rw [glue_rnode h0 h1, hπI _ _ hp, hπI _ _ hn]
        rfl
    obtain ⟨β, hβ⟩ := exists_bound lam
    have hPR : PRelab β σ := by
      refine ⟨ShapeData.isShape _, fun t ht => ?_, fun t ht => ?_⟩
      · obtain ⟨k, hk⟩ := (hβ _).1 (layer_lt_of_mem_Dlt ht)
        have hk' : PRelab (lam k) σ := ((hπ k).mono le_top).congr_D (ShapeData.isShape _)
          fun n hn => (hD k n (by rw [← hlam k]; exact hn)).symm
        exact hk'.type t (OCA.mem_Dlt_iff.2 ⟨Th.coe_lt_coe.2 hk, (OCA.mem_Dlt_iff.1 ht).2⟩)
      · obtain ⟨k, hk⟩ := (hβ _).1 (layer_lt_of_mem_Dlt ht)
        have hk' : PRelab (lam k) σ := ((hπ k).mono le_top).congr_D (ShapeData.isShape _)
          fun n hn => (hD k n (by rw [← hlam k]; exact hn)).symm
        exact hk'.type_symm t (OCA.mem_Dlt_iff.2 ⟨Th.coe_lt_coe.2 hk, (OCA.mem_Dlt_iff.1 ht).2⟩)
    obtain ⟨π', hπ', hag', hI'⟩ :=
      exists_relab_fixing hPR hI fun n hn hl => hIσ n hn ((hβ _).1 hl)
    refine ⟨π', hπ', hI', fun j n hn => ?_⟩
    rcases hn with hn | hn
    · rw [hI' n hn, hπI j n hn]
    · have hl : n.layer < lam j := by
        have := layer_lt_of_mem_Dlt hn
        rw [← hlam j] at this
        exact Th.coe_lt_coe.1 this
      rw [hag' n ((hβ _).2 ⟨j, hl⟩), hD j n hn]

/-- At a `T` layer, a node of `D(β)` is a parent node of that layer. -/
theorem eq_parent_of_mem_D {β : Th} (hβ : β.IsT) {t : Node} (ht : t ∈ D β) :
    t = Node.parent β t.jc t.ic := by
  have h' := mem_D_iff_layerNodes.1 ht
  unfold layerNodes at h'
  split_ifs at h' with h0 hT hR
  · exact absurd h0 (Th.ne_zero_of_isT hβ)
  · obtain ⟨j, i, τ, rfl, -⟩ := h'
    rfl
  all_goals exact absurd hβ hT

/-- PROOF.md §5.2: at a `T` layer `β`, countably many new parent nodes (outside `I`) can be sent
to copies of their types outside `I` and outside a given countable set, by an admissible
permutation fixing `I ∪ D_{<β}` pointwise. -/
theorem exists_relab_fresh {I : Set Node} (hI : DownClosed I) (hIc : #I ≤ μc) {β : Th}
    (hβ : β.IsT) {N : Set Node} (hN : N.Countable) (hND : N ⊆ D β) (hNI : ∀ t ∈ N, t ∉ I)
    {A : Set Node} (hA : A.Countable) :
    ∃ ρ : NodeEquiv, Relab ρ ∧ (∀ n ∈ I ∪ Dlt β, ρ.toEquiv n = n) ∧
      ∀ t ∈ N, ρ.toEquiv t ∈ D β ∧ ρ.toEquiv t ∉ A := by
  have hIA : #(I ∪ A : Set Node) ≤ μc :=
    (mk_union_le I A).trans (add_le_of_le aleph0_le_μc hIc
      ((Cardinal.mk_le_aleph0_iff.2 hA.to_subtype).trans aleph0_le_μc))
  have hinjP : ∀ j, Function.Injective (Node.parent β j) := fun j _ _ h => by cases h; rfl
  have hemb : ∀ j, Nonempty (Node.parent β j ⁻¹' N ↪ ((Node.parent β j ⁻¹' (I ∪ A))ᶜ : Set Dl)) := by
    intro j
    rw [← Cardinal.le_def]
    have hc : #((Node.parent β j ⁻¹' (I ∪ A))ᶜ : Set Dl) = #Dl :=
      mk_compl_of_infinite _ (lt_of_le_of_lt ((mk_preimage_le (hinjP j) _).trans hIA) μc_lt_δ)
    rw [hc]
    exact (Cardinal.mk_le_aleph0_iff.2 (hN.preimage (hinjP j)).to_subtype).trans
      aleph0_le_δ
  let e : ∀ j, Node.parent β j ⁻¹' N ↪ ((Node.parent β j ⁻¹' (I ∪ A))ᶜ : Set Dl) :=
    fun j => Classical.choice (hemb j)
  let gj : Dl → Dl → Dl := fun j i => if h : i ∈ Node.parent β j ⁻¹' N then (e j ⟨i, h⟩).1 else i
  let g : Node → Node := fun n => Node.parent β n.jc (gj n.jc n.ic)
  have hgt : ∀ t ∈ N, g t ∉ I ∧ g t ∉ A := by
    intro t ht
    have ht' : t.ic ∈ Node.parent β t.jc ⁻¹' N := by
      show Node.parent β t.jc t.ic ∈ N
      rw [← eq_parent_of_mem_D hβ (hND ht)]
      exact ht
    have hmem := (e t.jc ⟨t.ic, ht'⟩).2
    have hg : g t = Node.parent β t.jc (e t.jc ⟨t.ic, ht'⟩).1 := by
      show Node.parent β t.jc (gj t.jc t.ic) = _
      simp only [gj, dif_pos ht']
    rw [hg]
    exact ⟨fun h => hmem (Or.inl h), fun h => hmem (Or.inr h)⟩
  have hfib : ∀ t ∈ N, FiberTarget NodeEquiv.refl t (g t) := by
    intro t ht
    rw [eq_parent_of_mem_D hβ (hND ht)]
    exact FiberTarget.parent_refl rfl
  have hinj : Set.InjOn g N := by
    intro t ht t' ht' h
    have e1 := eq_parent_of_mem_D hβ (hND ht)
    have e2 := eq_parent_of_mem_D hβ (hND ht')
    obtain ⟨-, hj, hi⟩ := Node.parent.inj h
    have h1 : t.ic ∈ Node.parent β t.jc ⁻¹' N := by
      show Node.parent β t.jc t.ic ∈ N
      rw [← e1]; exact ht
    have h2 : t'.ic ∈ Node.parent β t'.jc ⁻¹' N := by
      show Node.parent β t'.jc t'.ic ∈ N
      rw [← e2]; exact ht'
    have hi' : gj t.jc t.ic = gj t.jc t'.ic := by rw [hi, hj]
    have h2' : t'.ic ∈ Node.parent β t.jc ⁻¹' N := by rw [hj]; exact h2
    simp only [gj, dif_pos h1, dif_pos h2'] at hi'
    have := (e t.jc).injective (Subtype.ext hi')
    have hic : t.ic = t'.ic := congrArg Subtype.val this
    rw [e1, e2, hj, hic]
  obtain ⟨ρ, hρ, hρfix, hρg⟩ := exists_relab_fix_prescribe hI hIc hN hND hNI hfib
    (fun t ht => (hgt t ht).1) hinj
  refine ⟨ρ, hρ, hρfix, fun t ht => ⟨?_, ?_⟩⟩
  · exact (hρ.mem_D_iff (WithTop.coe_lt_top β) t).2 (hND ht)
  · rw [hρg t ht]
    exact (hgt t ht).2

end

end OCA
