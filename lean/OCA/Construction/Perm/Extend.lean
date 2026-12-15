import OCA.Construction.Perm.Spec

/-!
# §4 (permutations): extending permutations

* `ShapeData`: a bijection of the Cohen indices and, for every stage `γ`, a bijection of the pairs
  `(j, i)` (code of the predecessors, copy number); it determines a bijection of the nodes of the
  right shape, and every such bijection arises this way (`ShapeData.ofShape`).
* `ExtInput`: the recursion on the stages.  Below `α` the permutation is a given one; at a stage
  `γ ≥ α` the copies over `A` go bijectively (by a prescribed bijection of `ω₁`) onto the copies
  over `π A`, where `π` is the permutation already defined below `γ`.
* `exists_relab_fixing`: if `I` is downward closed, an admissible permutation of an initial segment
  fixing the nodes of `I` there extends to an admissible permutation fixing `I` pointwise (each
  later `t ∈ I` has all its predecessors fixed).
* `exists_relab_prescribe`: if moreover `I` contains all copies of each of its positive-stage nodes,
  then at a positive stage `β` the images of countably many nodes outside `I` can be prescribed,
  pairwise distinct, each in the family of copies where the prefix sends it.  `exists_relab_fresh`
  is the case of the identity prefix with images outside a given countable set.
* `exists_relab_glue`: admissible permutations of increasing initial segments, agreeing on their
  common nodes and fixing the nodes of `I` there, glue and extend to an admissible permutation fixing
  `I` pointwise.
* `PRelab.pred_eq_of_fix`: a node whose predecessors are fixed goes to a copy of itself.
-/

namespace OCA

open Classical Cardinal

noncomputable section

/-! ## Shape data -/

/-- Data of a permutation of the right shape. -/
structure ShapeData where
  coh : Dl ≃ Dl
  P : Th → (Dl × Om1) ≃ (Dl × Om1)

namespace ShapeData

variable (s : ShapeData)

def fwd : Node → Node
  | .cohen i => .cohen (s.coh i)
  | .node γ j i => .node γ (s.P γ (j, i)).1 (s.P γ (j, i)).2

def bwd : Node → Node
  | .cohen i => .cohen (s.coh.symm i)
  | .node γ j i => .node γ ((s.P γ).symm (j, i)).1 ((s.P γ).symm (j, i)).2

theorem bwd_fwd (n : Node) : s.bwd (s.fwd n) = n := by
  cases n with
  | cohen i => simp [fwd, bwd]
  | node γ j i => simp [fwd, bwd]

theorem fwd_bwd (n : Node) : s.fwd (s.bwd n) = n := by
  cases n with
  | cohen i => simp [fwd, bwd]
  | node γ j i => simp [fwd, bwd]

/-- The bijection of nodes. -/
def toNodeEquiv : NodeEquiv := ⟨⟨s.fwd, s.bwd, s.bwd_fwd, s.fwd_bwd⟩, s.coh, fun _ => rfl⟩

@[simp] theorem toNodeEquiv_apply (n : Node) : s.toNodeEquiv.toEquiv n = s.fwd n := rfl

@[simp] theorem toNodeEquiv_symm_apply (n : Node) : s.toNodeEquiv.toEquiv.symm n = s.bwd n := rfl

theorem isShape : IsShape s.toNodeEquiv := ⟨fun _ _ _ => ⟨_, _, rfl⟩⟩

end ShapeData

/-- The code component of a node. -/
def Node.jc : Node → Dl
  | .cohen i => i
  | .node _ j _ => j

/-- The copy number of a node. -/
def Node.ic : Node → Om1
  | .cohen _ => Om1.zero
  | .node _ _ i => i

namespace IsShape

variable {π : NodeEquiv}

theorem apply_node_eq (h : IsShape π) (γ : Th) (j : Dl) (i : Om1) :
    π.toEquiv (.node γ j i) =
      .node γ (π.toEquiv (.node γ j i)).jc (π.toEquiv (.node γ j i)).ic := by
  obtain ⟨j', i', h'⟩ := h.node γ j i
  rw [h']
  rfl

end IsShape

namespace ShapeData

variable {π : NodeEquiv}

/-- The stage-`γ` part of a shape. -/
def ofShapeP (π : NodeEquiv) (h : IsShape π) (γ : Th) : (Dl × Om1) ≃ (Dl × Om1) where
  toFun ji := ((π.toEquiv (.node γ ji.1 ji.2)).jc, (π.toEquiv (.node γ ji.1 ji.2)).ic)
  invFun ji := ((π.toEquiv.symm (.node γ ji.1 ji.2)).jc, (π.toEquiv.symm (.node γ ji.1 ji.2)).ic)
  left_inv ji := by
    obtain ⟨j, i⟩ := ji
    dsimp only
    rw [← h.apply_node_eq γ j i, Equiv.symm_apply_apply]
    rfl
  right_inv ji := by
    obtain ⟨j, i⟩ := ji
    dsimp only
    have e := h.symm.apply_node_eq γ j i
    rw [NodeEquiv.symm_toEquiv] at e
    rw [← e, Equiv.apply_symm_apply]
    rfl

/-- The data of a shape. -/
def ofShape (π : NodeEquiv) (h : IsShape π) : ShapeData := ⟨π.coh, ofShapeP π h⟩

theorem ofShape_fwd (h : IsShape π) (n : Node) : (ofShape π h).fwd n = π.toEquiv n := by
  cases n with
  | cohen i =>
    show Node.cohen (π.coh i) = _
    rw [π.map_cohen]
  | node γ j i => exact (h.apply_node_eq γ j i).symm

theorem toNodeEquiv_ofShape (h : IsShape π) : (ofShape π h).toNodeEquiv = π :=
  NodeEquiv.ext' (fun n => ofShape_fwd h n) (fun _ => rfl)

end ShapeData

/-! ## Codes of predecessor sets -/

/-- `j` codes the predecessors of the nodes of the positive stage `γ`. -/
def GoodCode (γ : Th) (j : Dl) : Prop :=
  ¬ γ.IsZero ∧ j ∈ Set.range predEnc ∧ predDec j ⊆ Dlt γ ∧ DownClosed (predDec j)

theorem node_mem_D_iff {γ : Th} {j : Dl} {i : Om1} : Node.node γ j i ∈ D γ ↔ GoodCode γ j :=
  node_mem_spec_nodes.trans ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-- The nodes of a positive stage. -/
theorem eq_node_of_mem_D {β : Th} (hβ : ¬ β.IsZero) {n : Node} (hn : n ∈ D β) :
    ∃ j i, n = Node.node β j i ∧ GoodCode β j := by
  cases n with
  | cohen i => exact absurd (cohen_mem_spec_nodes.1 hn) hβ
  | node γ j i =>
    have h := node_mem_spec_nodes.1 hn
    obtain rfl := h.1
    exact ⟨j, i, rfl, h.2⟩

theorem mk_predDec_le (j : Dl) : #(predDec j) ≤ μc := by
  unfold predDec
  split_ifs with h
  · exact (Classical.choose h).2
  · exact (Cardinal.mk_eq_zero _).trans_le zero_le

theorem predEnc_predDec {j : Dl} (hj : j ∈ Set.range predEnc) :
    predEnc ⟨predDec j, mk_predDec_le j⟩ = j := by
  obtain ⟨A, rfl⟩ := hj
  exact congrArg predEnc (Subtype.ext (predDec_predEnc A))

theorem eq_of_predDec_eq {j j' : Dl} (hj : j ∈ Set.range predEnc) (hj' : j' ∈ Set.range predEnc)
    (h : predDec j = predDec j') : j = j' :=
  calc j = predEnc ⟨predDec j, mk_predDec_le j⟩ := (predEnc_predDec hj).symm
    _ = predEnc ⟨predDec j', mk_predDec_le j'⟩ := congrArg predEnc (Subtype.ext h)
    _ = j' := predEnc_predDec hj'

/-- The code of the image under `σ` of the predecessors coded by `j`. -/
def imgCode (σ : NodeEquiv) (j : Dl) : Dl :=
  predEnc ⟨σ.toEquiv '' predDec j, mk_image_le.trans (mk_predDec_le j)⟩

theorem predDec_imgCode (σ : NodeEquiv) (j : Dl) :
    predDec (imgCode σ j) = σ.toEquiv '' predDec j :=
  predDec_predEnc _

theorem imgCode_mem_range (σ : NodeEquiv) (j : Dl) : imgCode σ j ∈ Set.range predEnc := ⟨_, rfl⟩

theorem imgCode_congr {σ σ' : NodeEquiv} {j : Dl}
    (h : ∀ m ∈ predDec j, σ.toEquiv m = σ'.toEquiv m) : imgCode σ j = imgCode σ' j := by
  unfold imgCode
  exact congrArg predEnc (Subtype.ext (Set.image_congr h))

theorem imgCode_symm_imgCode (σ : NodeEquiv) {j : Dl} (hj : j ∈ Set.range predEnc) :
    imgCode σ.symm (imgCode σ j) = j := by
  refine eq_of_predDec_eq (imgCode_mem_range _ _) hj ?_
  rw [predDec_imgCode, predDec_imgCode, NodeEquiv.symm_toEquiv, Equiv.symm_image_image]

theorem imgCode_imgCode_symm (σ : NodeEquiv) {j : Dl} (hj : j ∈ Set.range predEnc) :
    imgCode σ (imgCode σ.symm j) = j := by
  refine eq_of_predDec_eq (imgCode_mem_range _ _) hj ?_
  rw [predDec_imgCode, predDec_imgCode, NodeEquiv.symm_toEquiv, Equiv.image_symm_image]

/-- An admissible permutation below `γ` maps the predecessor sets of the stage `γ` to predecessor
sets of the stage `γ`. -/
theorem GoodCode.imgCode {γ : Th} {σ : NodeEquiv} (h : PRelab γ σ) {j : Dl}
    (hj : GoodCode γ j) : GoodCode γ (OCA.imgCode σ j) := by
  obtain ⟨h0, -, hsub, hdc⟩ := hj
  refine ⟨h0, imgCode_mem_range σ j, ?_, ?_⟩
  · rw [predDec_imgCode]
    rintro _ ⟨n, hn, rfl⟩
    exact h.mem n (hsub hn)
  · rw [predDec_imgCode]
    rintro _ ⟨n, hn, rfl⟩
    rw [h.pred n (hsub hn)]
    exact Set.image_mono (hdc n hn)

/-! ## The bijection at one stage -/

section Shift

variable (σ : NodeEquiv) (γ : Th) (f : Dl → Om1 ≃ Om1)

/-- The copies over `A` (coded by `j`) go to the copies over `σ A`, the copy numbers by `f j`. -/
def shiftFun (ji : Dl × Om1) : Dl × Om1 :=
  if GoodCode γ ji.1 then (imgCode σ ji.1, f ji.1 ji.2) else ji

/-- The inverse of `shiftFun`. -/
def shiftInv (ji : Dl × Om1) : Dl × Om1 :=
  if GoodCode γ ji.1 then (imgCode σ.symm ji.1, (f (imgCode σ.symm ji.1)).symm ji.2) else ji

variable {σ γ f}

theorem shiftFun_of {j : Dl} {i : Om1} (h : GoodCode γ j) :
    shiftFun σ γ f (j, i) = (imgCode σ j, f j i) := ite_eq_left h

theorem shiftFun_of_not {j : Dl} {i : Om1} (h : ¬ GoodCode γ j) :
    shiftFun σ γ f (j, i) = (j, i) := ite_eq_right h

theorem shiftInv_of {j : Dl} {i : Om1} (h : GoodCode γ j) :
    shiftInv σ γ f (j, i) = (imgCode σ.symm j, (f (imgCode σ.symm j)).symm i) := ite_eq_left h

theorem shiftInv_of_not {j : Dl} {i : Om1} (h : ¬ GoodCode γ j) :
    shiftInv σ γ f (j, i) = (j, i) := ite_eq_right h

theorem shift_left_inv (hg : PRelab γ σ) (ji : Dl × Om1) :
    shiftInv σ γ f (shiftFun σ γ f ji) = ji := by
  obtain ⟨j, i⟩ := ji
  by_cases h : GoodCode γ j
  · rw [shiftFun_of h, shiftInv_of (h.imgCode hg), imgCode_symm_imgCode σ h.2.1,
      Equiv.symm_apply_apply]
  · rw [shiftFun_of_not h, shiftInv_of_not h]

theorem shift_right_inv (hg : PRelab γ σ) (ji : Dl × Om1) :
    shiftFun σ γ f (shiftInv σ γ f ji) = ji := by
  obtain ⟨j, i⟩ := ji
  by_cases h : GoodCode γ j
  · rw [shiftInv_of h, shiftFun_of (h.imgCode hg.symm), imgCode_imgCode_symm σ h.2.1,
      Equiv.apply_symm_apply]
  · rw [shiftInv_of_not h, shiftFun_of_not h]

variable (σ γ f)

/-- The bijection of the stage `γ`, when `σ` is admissible below `γ` (otherwise the identity). -/
def shiftP : (Dl × Om1) ≃ (Dl × Om1) :=
  if hg : PRelab γ σ then ⟨shiftFun σ γ f, shiftInv σ γ f, shift_left_inv hg, shift_right_inv hg⟩
  else Equiv.refl _

variable {σ γ f}

theorem shiftP_apply (hg : PRelab γ σ) (ji : Dl × Om1) : shiftP σ γ f ji = shiftFun σ γ f ji := by
  unfold shiftP
  rw [dite_eq_left hg]
  rfl

theorem shiftP_symm_apply (hg : PRelab γ σ) (ji : Dl × Om1) :
    (shiftP σ γ f).symm ji = shiftInv σ γ f ji := by
  unfold shiftP
  rw [dite_eq_left hg]
  rfl

end Shift

/-! ## The extension -/

/-- Input of the extension: the data of the prefix, the length `α` of the prefix, and the
bijections of the copy numbers at the later stages. -/
structure ExtInput where
  d₀ : ShapeData
  α : Th
  f : Th → Dl → Om1 ≃ Om1

namespace ExtInput

variable (E : ExtInput)

/-- The Cohen part (the identity if the prefix is empty). -/
def coh : Dl ≃ Dl := if Th.zero < E.α then E.d₀.coh else Equiv.refl _

/-- The bijections of the stages, by recursion on the stages. -/
def P : Th → (Dl × Om1) ≃ (Dl × Om1) :=
  WellFoundedLT.fix fun γ IH =>
    if γ < E.α then E.d₀.P γ
    else shiftP (ShapeData.toNodeEquiv
      ⟨E.coh, fun η => if h : η < γ then IH η h else Equiv.refl _⟩) γ (E.f γ)

/-- The data below the stage `γ`. -/
def lowerData (γ : Th) : ShapeData := ⟨E.coh, fun η => if η < γ then E.P η else Equiv.refl _⟩

/-- The permutation already defined below the stage `γ`. -/
def low (γ : Th) : NodeEquiv := (E.lowerData γ).toNodeEquiv

theorem P_eq (γ : Th) :
    E.P γ = if γ < E.α then E.d₀.P γ else shiftP (E.low γ) γ (E.f γ) := by
  unfold P
  exact WellFoundedLT.fix_eq _ γ

/-- The data. -/
def data : ShapeData := ⟨E.coh, E.P⟩

/-- The extended permutation. -/
def π : NodeEquiv := E.data.toNodeEquiv

theorem isShape : IsShape E.π := E.data.isShape

theorem π_cohen (i : Dl) : E.π.toEquiv (.cohen i) = .cohen (E.coh i) := rfl

theorem π_node (γ : Th) (j : Dl) (i : Om1) :
    E.π.toEquiv (.node γ j i) = .node γ (E.P γ (j, i)).1 (E.P γ (j, i)).2 := rfl

theorem π_symm_node (γ : Th) (j : Dl) (i : Om1) :
    E.π.toEquiv.symm (.node γ j i) = .node γ ((E.P γ).symm (j, i)).1 ((E.P γ).symm (j, i)).2 :=
  rfl

theorem low_agree (γ : Th) (n : Node) (hn : n.layer < γ) :
    (E.low γ).toEquiv n = E.π.toEquiv n := by
  cases n with
  | cohen i => rfl
  | node η j i =>
    have h : η < γ := hn
    have hP : (E.lowerData γ).P η = E.P η := ite_eq_left h
    show Node.node η ((E.lowerData γ).P η (j, i)).1 ((E.lowerData γ).P η (j, i)).2 = _
    rw [hP]
    rfl

theorem π_lt (n : Node) (hn : n.layer < E.α) : E.π.toEquiv n = E.d₀.fwd n := by
  cases n with
  | cohen i =>
    have h : Th.zero < E.α := hn
    show Node.cohen ((if Th.zero < E.α then E.d₀.coh else Equiv.refl _) i) = _
    rw [ite_eq_left h]
    rfl
  | node η j i =>
    have h : η < E.α := hn
    rw [π_node, P_eq, ite_eq_left h]
    rfl

theorem π_cohen_ge (h : ¬ Th.zero < E.α) (i : Dl) : E.π.toEquiv (.cohen i) = .cohen i := by
  show Node.cohen ((if Th.zero < E.α then E.d₀.coh else Equiv.refl _) i) = _
  rw [ite_eq_right h]
  rfl

theorem P_ge {γ : Th} (h : ¬ γ < E.α) : E.P γ = shiftP (E.low γ) γ (E.f γ) := by
  rw [P_eq, ite_eq_right h]

/-- The extension is admissible, if the prefix is. -/
theorem relab (h₀ : PRelab E.α E.d₀.toNodeEquiv) : Relab E.π := by
  have hag₀ : ∀ n : Node, (n.layer : WithTop Th) < E.α →
      E.d₀.toNodeEquiv.toEquiv n = E.π.toEquiv n :=
    fun n hn => (E.π_lt n (Th.coe_lt_coe.1 hn)).symm
  have hs0 := symm_agree h₀.shape E.isShape hag₀
  have claim : ∀ η : Th, ∀ t ∈ D η, E.π.toEquiv t ∈ D η ∧ E.π.toEquiv.symm t ∈ D η ∧
      (E.π.toEquiv t).pred = E.π.toEquiv '' t.pred := by
    intro η
    induction η using WellFoundedLT.induction with
    | ind η ih =>
      intro t ht
      have hpre : PRelab η E.π := by
        refine ⟨E.isShape, fun t' ht' => ?_, fun t' ht' => ?_, fun t' ht' => ?_⟩
        · have hl := layer_lt_of_mem_Dlt ht'
          exact mem_Dlt_of_mem_D (ih _ (Th.coe_lt_coe.1 hl) t' (mem_D_of_mem_Dlt ht')).1 hl
        · have hl := layer_lt_of_mem_Dlt ht'
          exact mem_Dlt_of_mem_D (ih _ (Th.coe_lt_coe.1 hl) t' (mem_D_of_mem_Dlt ht')).2.1 hl
        · have hl := layer_lt_of_mem_Dlt ht'
          exact (ih _ (Th.coe_lt_coe.1 hl) t' (mem_D_of_mem_Dlt ht')).2.2
      have hlow : PRelab η (E.low η) :=
        hpre.congr (E.lowerData η).isShape fun n hn =>
          (E.low_agree η n (Th.coe_lt_coe.1 hn)).symm
      have hlag : ∀ n : Node, (n.layer : WithTop Th) < η →
          E.π.toEquiv n = (E.low η).toEquiv n :=
        fun n hn => (E.low_agree η n (Th.coe_lt_coe.1 hn)).symm
      cases t with
      | cohen i =>
        have hz : η.IsZero := cohen_mem_spec_nodes.1 ht
        refine ⟨?_, ?_, ?_⟩
        · rw [E.π_cohen]
          exact cohen_mem_spec_nodes.2 hz
        · rw [E.π.symm_map_cohen]
          exact cohen_mem_spec_nodes.2 hz
        · rw [E.π_cohen]
          show (∅ : Set Node) = E.π.toEquiv '' ∅
          rw [Set.image_empty]
      | node γ j i =>
        have hγ : γ = η := layer_of_mem_D ht
        subst hγ
        have hg : GoodCode γ j := node_mem_D_iff.1 ht
        by_cases hα : γ < E.α
        · have hγα : ((Node.node γ j i).layer : WithTop Th) < E.α := Th.coe_lt_coe.2 hα
          have hD0 : Node.node γ j i ∈ Dlt E.α := mem_Dlt_of_mem_D ht hγα
          refine ⟨?_, ?_, ?_⟩
          · rw [← hag₀ _ hγα]
            exact (h₀.mem_D_iff hγα _).2 ht
          · rw [← hs0 _ hγα]
            exact (h₀.symm.mem_D_iff hγα _).2 ht
          · rw [← hag₀ _ hγα, h₀.pred _ hD0]
            refine Set.image_congr fun n hn => hag₀ n (lt_trans ?_ hγα)
            exact layer_lt_of_mem_Dlt (pred_subset_Dlt ht hn)
        · have hP := E.P_ge hα
          refine ⟨?_, ?_, ?_⟩
          · rw [E.π_node, hP, shiftP_apply hlow, shiftFun_of hg]
            exact node_mem_D_iff.2 (hg.imgCode hlow)
          · rw [E.π_symm_node, hP, shiftP_symm_apply hlow, shiftInv_of hg]
            exact node_mem_D_iff.2 (hg.imgCode hlow.symm)
          · rw [E.π_node, hP, shiftP_apply hlow, shiftFun_of hg]
            show predDec (imgCode (E.low γ) j) = E.π.toEquiv '' predDec j
            rw [predDec_imgCode]
            refine Set.image_congr fun n hn => (hlag n ?_).symm
            exact layer_lt_of_mem_Dlt (hg.2.2.1 hn)
  exact ⟨E.isShape,
    fun t ht => mem_Dlt_of_mem_D (claim _ t (mem_D_of_mem_Dlt ht)).1 (WithTop.coe_lt_top _),
    fun t ht => mem_Dlt_of_mem_D (claim _ t (mem_D_of_mem_Dlt ht)).2.1 (WithTop.coe_lt_top _),
    fun t ht => (claim _ t (mem_D_of_mem_Dlt ht)).2.2⟩

/-- The permutation below each stage is admissible below it. -/
theorem relab_low (h₀ : PRelab E.α E.d₀.toNodeEquiv) (γ : Th) : PRelab γ (E.low γ) :=
  ((E.relab h₀).mono le_top).congr (E.lowerData γ).isShape fun n hn =>
    (E.low_agree γ n (Th.coe_lt_coe.1 hn)).symm

/-- The extension fixes a downward closed set pointwise, if the prefix fixes its nodes below `α`
and the bijections of the copy numbers fix the copy numbers of its nodes. -/
theorem fix (h₀ : PRelab E.α E.d₀.toNodeEquiv) {I : Set Node} (hI : DownClosed I)
    (hfix₀ : ∀ n ∈ I, n.layer < E.α → E.d₀.fwd n = n)
    (hf : ∀ γ j i, Node.node γ j i ∈ I → ¬ γ < E.α → GoodCode γ j → E.f γ j i = i) :
    ∀ n ∈ I, E.π.toEquiv n = n := by
  have key : ∀ η : Th, ∀ n ∈ I, n.layer = η → E.π.toEquiv n = n := by
    intro η
    induction η using WellFoundedLT.induction with
    | ind η ih =>
      intro n hn hnη
      by_cases hα : n.layer < E.α
      · rw [E.π_lt n hα]
        exact hfix₀ n hn hα
      cases n with
      | cohen i => exact E.π_cohen_ge hα i
      | node γ j i =>
        have hγ : ¬ γ < E.α := hα
        have hγη : γ = η := hnη
        have hlow := E.relab_low h₀ γ
        rw [E.π_node, E.P_ge hγ, shiftP_apply hlow]
        by_cases hc : GoodCode γ j
        · rw [shiftFun_of hc]
          have hfixm : ∀ m ∈ predDec j, (E.low γ).toEquiv m = m := by
            intro m hm
            have hml : m.layer < γ := Th.coe_lt_coe.1 (layer_lt_of_mem_Dlt (hc.2.2.1 hm))
            rw [E.low_agree γ m hml]
            exact ih m.layer (hγη ▸ hml) m (hI _ hn hm) rfl
          have himg : (E.low γ).toEquiv '' predDec j = predDec j :=
            calc (E.low γ).toEquiv '' predDec j = id '' predDec j := Set.image_congr hfixm
              _ = predDec j := Set.image_id _
          have he : imgCode (E.low γ) j = j :=
            eq_of_predDec_eq (imgCode_mem_range _ _) hc.2.1 (by rw [predDec_imgCode, himg])
          rw [he, hf γ j i hn hγ hc]
        · rw [shiftFun_of_not hc]
  exact fun n hn => key n.layer n hn rfl

end ExtInput

/-! ## Fixing a downward closed set -/

/-- §4: if `I` is downward closed, an admissible permutation of an initial segment fixing the nodes
of `I` there extends to an admissible permutation fixing `I` pointwise. -/
theorem exists_relab_fixing {α : WithTop Th} {π₀ : NodeEquiv} (h₀ : PRelab α π₀) {I : Set Node}
    (hI : DownClosed I) (hfix : ∀ n ∈ I, (n.layer : WithTop Th) < α → π₀.toEquiv n = n) :
    ∃ π : NodeEquiv, Relab π ∧ (∀ n : Node, (n.layer : WithTop Th) < α →
      π.toEquiv n = π₀.toEquiv n) ∧ ∀ n ∈ I, π.toEquiv n = n := by
  cases α with
  | top => exact ⟨π₀, h₀, fun _ _ => rfl, fun n hn => hfix n hn (WithTop.coe_lt_top _)⟩
  | coe α =>
    let E : ExtInput := ⟨ShapeData.ofShape π₀ h₀.shape, α, fun _ _ => Equiv.refl _⟩
    have hd : E.d₀.toNodeEquiv = π₀ := ShapeData.toNodeEquiv_ofShape h₀.shape
    have h₀' : PRelab E.α E.d₀.toNodeEquiv := by rw [hd]; exact h₀
    refine ⟨E.π, E.relab h₀', fun n hn => ?_, E.fix h₀' hI ?_ ?_⟩
    · rw [E.π_lt n (Th.coe_lt_coe.1 hn)]
      exact ShapeData.ofShape_fwd h₀.shape n
    · intro n hn hl
      rw [ShapeData.ofShape_fwd h₀.shape n]
      exact hfix n hn (Th.coe_lt_coe.2 hl)
    · intro _ _ _ _ _ _
      rfl

/-! ## Prescribing images at one stage -/

/-- A countable partial injection of `ω₁` extends to a bijection. -/
theorem exists_om1_extend (S : Set Om1) (g : Om1 → Om1) (hS : S.Countable)
    (hinj : Set.InjOn g S) : ∃ e : Om1 ≃ Om1, ∀ i ∈ S, e i = g i := by
  let emb : S ↪ Om1 := ⟨fun x => g x.1, fun x y h => Subtype.ext (hinj x.2 y.2 h)⟩
  have hs : #S < #Om1 := by
    rw [Om1.mk_eq]
    exact lt_of_le_of_lt (le_aleph0_iff_set_countable.2 hS) aleph0_lt_aleph_one
  obtain ⟨e, he⟩ := Cardinal.extend_function_of_lt emb hs ⟨Equiv.refl _⟩
  exact ⟨e, fun i hi => he ⟨i, hi⟩⟩

/-- A choice of such an extension (the identity if the hypotheses fail). -/
def copyExt (S : Set Om1) (g : Om1 → Om1) : Om1 ≃ Om1 :=
  if h : S.Countable ∧ Set.InjOn g S then Classical.choose (exists_om1_extend S g h.1 h.2)
  else Equiv.refl _

theorem copyExt_spec {S : Set Om1} {g : Om1 → Om1} (hS : S.Countable) (hinj : Set.InjOn g S) :
    ∀ i ∈ S, copyExt S g i = g i := by
  unfold copyExt
  rw [dite_eq_left ⟨hS, hinj⟩]
  exact Classical.choose_spec (exists_om1_extend S g hS hinj)

/-- The bijections of the copy numbers realizing prescribed images `g` of the nodes of `N` at the
stage `β` (the identity on the other families). -/
def presF (β : Th) (N : Set Node) (g : Node → Node) (γ : Th) (j : Dl) : Om1 ≃ Om1 :=
  if γ = β ∧ ∃ i, Node.node β j i ∈ N then
    copyExt {i | Node.node β j i ∈ N} fun i => (g (Node.node β j i)).ic
  else Equiv.refl _

/-- §4: let `I` be downward closed and contain all copies of each of its positive-stage nodes, and
let `π₀` be admissible below the positive stage `β`, fixing the nodes of `I` there.  Countably many
nodes of `D(β)` outside `I` can be sent to prescribed pairwise distinct images, each a copy over
the `π₀`-image of its predecessors, by an admissible permutation extending `π₀` and fixing `I`
pointwise. -/
theorem exists_relab_prescribe {β : Th} (hβ : ¬ β.IsZero) {π₀ : NodeEquiv} (h₀ : PRelab β π₀)
    {I : Set Node} (hI : DownClosed I)
    (hcopy : ∀ γ j i i', Node.node γ j i ∈ I → Node.node γ j i' ∈ D γ → Node.node γ j i' ∈ I)
    (hfix : ∀ n ∈ I, n.layer < β → π₀.toEquiv n = n)
    {N : Set Node} (hNc : N.Countable) (hND : N ⊆ D β) (hNI : ∀ n ∈ N, n ∉ I)
    {g : Node → Node} (hgD : ∀ n ∈ N, g n ∈ D β)
    (hgpred : ∀ n ∈ N, (g n).pred = π₀.toEquiv '' n.pred) (hinj : Set.InjOn g N) :
    ∃ π : NodeEquiv, Relab π ∧ (∀ n : Node, n.layer < β → π.toEquiv n = π₀.toEquiv n) ∧
      (∀ n ∈ N, π.toEquiv n = g n) ∧ ∀ n ∈ I, π.toEquiv n = n := by
  let E : ExtInput := ⟨ShapeData.ofShape π₀ h₀.shape, β, presF β N g⟩
  have hd : E.d₀.toNodeEquiv = π₀ := ShapeData.toNodeEquiv_ofShape h₀.shape
  have h₀' : PRelab E.α E.d₀.toNodeEquiv := by rw [hd]; exact h₀
  have hag : ∀ n : Node, n.layer < β → E.π.toEquiv n = π₀.toEquiv n := fun n hn => by
    rw [E.π_lt n hn]
    exact ShapeData.ofShape_fwd h₀.shape n
  -- the prescribed images are copies over the `π₀`-images of the predecessors
  have hgform : ∀ j i, Node.node β j i ∈ N →
      g (Node.node β j i) = Node.node β (imgCode π₀ j) (g (Node.node β j i)).ic := by
    intro j i hn
    obtain ⟨j', i', he, hj'⟩ := eq_node_of_mem_D hβ (hgD _ hn)
    have hp := hgpred _ hn
    rw [he] at hp ⊢
    have : j' = imgCode π₀ j :=
      eq_of_predDec_eq hj'.2.1 (imgCode_mem_range _ _) (by rw [predDec_imgCode]; exact hp)
    rw [this]
    rfl
  have hlow := E.relab_low h₀' β
  have hlowimg : ∀ j, GoodCode β j → imgCode (E.low β) j = imgCode π₀ j := by
    intro j hj
    refine imgCode_congr fun m hm => ?_
    have hml : m.layer < β := Th.coe_lt_coe.1 (layer_lt_of_mem_Dlt (hj.2.2.1 hm))
    rw [E.low_agree β m hml, hag m hml]
  refine ⟨E.π, E.relab h₀', hag, fun n hn => ?_, E.fix h₀' hI ?_ ?_⟩
  · obtain ⟨j, i, rfl, hj⟩ := eq_node_of_mem_D hβ (hND hn)
    have hScount : {i' | Node.node β j i' ∈ N}.Countable :=
      hNc.preimage fun a b h => (Node.node.inj h).2.2
    have hSinj : Set.InjOn (fun i' => (g (Node.node β j i')).ic) {i' | Node.node β j i' ∈ N} := by
      intro a ha b hb hab
      have hgg : g (Node.node β j a) = g (Node.node β j b) := by
        rw [hgform j a ha, hgform j b hb]
        exact congrArg (Node.node β (imgCode π₀ j)) hab
      exact (Node.node.inj (hinj ha hb hgg)).2.2
    rw [E.π_node, E.P_ge (lt_irrefl β), shiftP_apply hlow, shiftFun_of hj, hlowimg j hj,
      hgform j i hn]
    show Node.node β (imgCode π₀ j) (presF β N g β j i) = _
    congr 1
    unfold presF
    rw [ite_eq_left ⟨rfl, i, hn⟩]
    exact copyExt_spec hScount hSinj i hn
  · intro n hn hl
    rw [ShapeData.ofShape_fwd h₀.shape n]
    exact hfix n hn hl
  · intro γ j i hn _ _
    show presF β N g γ j i = i
    unfold presF
    rw [ite_eq_right]
    · rfl
    · rintro ⟨rfl, i₀, hi₀⟩
      exact hNI _ hi₀ (hcopy γ j i i₀ hn (hND hi₀))

/-- Countable ordinals above a given one form an infinite set. -/
theorem Om1.infinite_Ici (b : Om1) : {x : Om1 | b ≤ x}.Infinite := by
  intro hfin
  have hU : (Set.univ : Set Om1).Countable := by
    refine ((Om1.countable_Iio b).union hfin.countable).mono fun x _ => ?_
    by_cases hx : x < b
    · exact Or.inl hx
    · exact Or.inr (not_lt.1 hx)
  have h1 : #(Set.univ : Set Om1) ≤ ℵ₀ := le_aleph0_iff_set_countable.2 hU
  rw [mk_univ, Om1.mk_eq] at h1
  exact absurd h1 (not_le.2 aleph0_lt_aleph_one)

/-- §6.4: with the identity below the positive stage `β`, countably many nodes of `D(β)` outside
`I` go to pairwise distinct copies of themselves outside a given countable set `Z`, by an
admissible permutation fixing `I` pointwise. -/
theorem exists_relab_fresh {β : Th} (hβ : ¬ β.IsZero) {I : Set Node} (hI : DownClosed I)
    (hcopy : ∀ γ j i i', Node.node γ j i ∈ I → Node.node γ j i' ∈ D γ → Node.node γ j i' ∈ I)
    {N : Set Node} (hNc : N.Countable) (hND : N ⊆ D β) (hNI : ∀ n ∈ N, n ∉ I)
    {Z : Set Node} (hZ : Z.Countable) :
    ∃ π : NodeEquiv, Relab π ∧ (∀ n : Node, n.layer < β → π.toEquiv n = n) ∧
      (∀ n ∈ N, π.toEquiv n ∈ D β ∧ (π.toEquiv n).pred = n.pred ∧ π.toEquiv n ∉ Z) ∧
      ∀ n ∈ I, π.toEquiv n = n := by
  obtain ⟨b, hb⟩ := Om1.exists_gt (hZ.image Node.ic)
  let c : ℕ ↪ {x : Om1 | b ≤ x} := Set.Infinite.natEmbedding _ (Om1.infinite_Ici b)
  have : Countable N := hNc.to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat N
  let e' : Node → ℕ := fun n => if h : n ∈ N then e ⟨n, h⟩ else 0
  let g : Node → Node := fun n => Node.node β n.jc (c (e' n)).1
  have hg : ∀ j i, Node.node β j i ∈ N → g (Node.node β j i) = Node.node β j (c (e' (Node.node β j i))).1 :=
    fun _ _ _ => rfl
  have hgD : ∀ n ∈ N, g n ∈ D β := by
    intro n hn
    obtain ⟨j, i, rfl, hj⟩ := eq_node_of_mem_D hβ (hND hn)
    rw [hg j i hn]
    exact node_mem_D_iff.2 hj
  have hgpred : ∀ n ∈ N, (g n).pred = NodeEquiv.refl.toEquiv '' n.pred := by
    intro n hn
    obtain ⟨j, i, rfl, hj⟩ := eq_node_of_mem_D hβ (hND hn)
    rw [hg j i hn, NodeEquiv.refl_toEquiv, Equiv.coe_refl, Set.image_id]
    rfl
  have hinj : Set.InjOn g N := by
    intro a ha b' hb' hab
    have h1 : (c (e' a)).1 = (c (e' b')).1 := (Node.node.inj hab).2.2
    have h2 : e' a = e' b' := c.injective (Subtype.ext h1)
    have h3 : e ⟨a, ha⟩ = e ⟨b', hb'⟩ := by
      have ea : e' a = e ⟨a, ha⟩ := dite_eq_left ha
      have eb : e' b' = e ⟨b', hb'⟩ := dite_eq_left hb'
      rw [← ea, ← eb]
      exact h2
    exact congrArg Subtype.val (he h3)
  obtain ⟨π, hπ, hπag, hπN, hπI⟩ := exists_relab_prescribe hβ PRelab.refl hI hcopy
    (fun _ _ _ => rfl) hNc hND hNI hgD hgpred hinj
  refine ⟨π, hπ, fun n hn => hπag n hn, fun n hn => ?_, hπI⟩
  rw [hπN n hn]
  refine ⟨hgD n hn, ?_, fun hZn => ?_⟩
  · rw [hgpred n hn, NodeEquiv.refl_toEquiv, Equiv.coe_refl, Set.image_id]
  · have hlt := hb _ ⟨g n, hZn, rfl⟩
    exact absurd (c (e' n)).2 (not_le.2 hlt)

/-! ## Gluing along increasing initial segments -/

/-- The union of initial segments of stages is an initial segment. -/
theorem exists_bound {ι : Type} (lam : ι → WithTop Th) :
    ∃ β : WithTop Th, ∀ η : Th, (η : WithTop Th) < β ↔ ∃ k, (η : WithTop Th) < lam k := by
  by_cases hS : ∃ η : Th, ∀ k, ¬ (η : WithTop Th) < lam k
  · let S : Set Th := {η | ∀ k, ¬ (η : WithTop Th) < lam k}
    have hne : S.Nonempty := hS
    refine ⟨(wellFounded_lt.min S hne : Th), fun η => ⟨fun hη => ?_, ?_⟩⟩
    · by_contra hc
      have hηS : η ∈ S := fun k hk => hc ⟨k, hk⟩
      exact wellFounded_lt.not_lt_min S hηS (Th.coe_lt_coe.1 hη)
    · rintro ⟨k, hk⟩
      rw [Th.coe_lt_coe]
      by_contra hle
      have hle' : wellFounded_lt.min S hne ≤ η := not_lt.1 hle
      exact wellFounded_lt.min_mem S hne k (lt_of_le_of_lt (Th.coe_le_coe.2 hle') hk)
  · refine ⟨⊤, fun η => ⟨fun _ => ?_, fun _ => WithTop.coe_lt_top η⟩⟩
    by_contra hc
    exact hS ⟨η, fun k hk => hc ⟨k, hk⟩⟩

theorem cohen_mem_Dlt_iff {α : WithTop Th} {i : Dl} :
    Node.cohen i ∈ Dlt α ↔ (Th.zero : WithTop Th) < α := by
  rw [mem_Dlt_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, cohen_mem_spec_nodes.2 Th.isZero_zero⟩⟩

/-- A node of the same stage as a node of `D_{<α}`, itself in its stage, is in `D_{<α}`. -/
theorem mem_Dlt_of_layer_eq {α : WithTop Th} {n m : Node} (hn : n ∈ Dlt α) (hl : m.layer = n.layer)
    (hm : m ∈ D m.layer) : m ∈ Dlt α :=
  mem_Dlt_iff.2 ⟨hl ▸ layer_lt_of_mem_Dlt hn, hm⟩

section Glue

variable {ι : Type} (lam : ι → WithTop Th) (σs : ι → NodeEquiv)

/-- The glued map. -/
def glueFwd (n : Node) : Node :=
  if h : ∃ k, n ∈ Dlt (lam k) then (σs (Classical.choose h)).toEquiv n else n

/-- The inverse of the glued map. -/
def glueBwd (n : Node) : Node :=
  if h : ∃ k, n ∈ Dlt (lam k) then (σs (Classical.choose h)).toEquiv.symm n else n

/-- The glued Cohen part. -/
def glueCoh : Dl ≃ Dl :=
  if h : ∃ k, (Th.zero : WithTop Th) < lam k then (σs (Classical.choose h)).coh else Equiv.refl _

variable {lam σs}

section
variable (hσ : ∀ k, PRelab (lam k) (σs k))
  (hcoh : ∀ k k', ∀ n ∈ Dlt (lam k), n ∈ Dlt (lam k') → (σs k).toEquiv n = (σs k').toEquiv n)
include hσ hcoh

theorem symm_coh {k k' : ι} {n : Node} (hn : n ∈ Dlt (lam k)) (hn' : n ∈ Dlt (lam k')) :
    (σs k).toEquiv.symm n = (σs k').toEquiv.symm n := by
  have hm : (σs k).toEquiv.symm n ∈ Dlt (lam k) := (hσ k).mem_symm n hn
  have hm' : (σs k).toEquiv.symm n ∈ Dlt (lam k') :=
    mem_Dlt_of_layer_eq hn' ((hσ k).shape.symm_layer n) (mem_D_of_mem_Dlt hm)
  rw [eq_comm, Equiv.symm_apply_eq, ← hcoh k k' _ hm hm', Equiv.apply_symm_apply]

omit hσ in
theorem glueFwd_eq {k : ι} {n : Node} (hn : n ∈ Dlt (lam k)) :
    glueFwd lam σs n = (σs k).toEquiv n := by
  have h : ∃ k, n ∈ Dlt (lam k) := ⟨k, hn⟩
  unfold glueFwd
  rw [dite_eq_left h]
  exact hcoh _ k n (Classical.choose_spec h) hn

theorem glueBwd_eq {k : ι} {n : Node} (hn : n ∈ Dlt (lam k)) :
    glueBwd lam σs n = (σs k).toEquiv.symm n := by
  have h : ∃ k, n ∈ Dlt (lam k) := ⟨k, hn⟩
  unfold glueBwd
  rw [dite_eq_left h]
  exact symm_coh hσ hcoh (Classical.choose_spec h) hn

end

theorem glueFwd_of_not {n : Node} (hn : ¬ ∃ k, n ∈ Dlt (lam k)) : glueFwd lam σs n = n := by
  unfold glueFwd
  rw [dite_eq_right hn]

theorem glueBwd_of_not {n : Node} (hn : ¬ ∃ k, n ∈ Dlt (lam k)) : glueBwd lam σs n = n := by
  unfold glueBwd
  rw [dite_eq_right hn]

/-- Admissible permutations of initial segments agreeing on their common nodes glue to a bijection
of the right shape (the identity on the other nodes). -/
theorem exists_glue (hσ : ∀ k, PRelab (lam k) (σs k))
    (hcoh : ∀ k k', ∀ n ∈ Dlt (lam k), n ∈ Dlt (lam k') → (σs k).toEquiv n = (σs k').toEquiv n) :
    ∃ σ : NodeEquiv, IsShape σ ∧ (∀ k, ∀ n ∈ Dlt (lam k), σ.toEquiv n = (σs k).toEquiv n) ∧
      (∀ k, ∀ n ∈ Dlt (lam k), σ.toEquiv.symm n = (σs k).toEquiv.symm n) ∧
      ∀ n : Node, (¬ ∃ k, n ∈ Dlt (lam k)) → σ.toEquiv n = n := by
  have bf : ∀ n, glueBwd lam σs (glueFwd lam σs n) = n := by
    intro n
    by_cases h : ∃ k, n ∈ Dlt (lam k)
    · obtain ⟨k, hk⟩ := h
      rw [glueFwd_eq hcoh hk, glueBwd_eq hσ hcoh ((hσ k).mem n hk), Equiv.symm_apply_apply]
    · rw [glueFwd_of_not h, glueBwd_of_not h]
  have fb : ∀ n, glueFwd lam σs (glueBwd lam σs n) = n := by
    intro n
    by_cases h : ∃ k, n ∈ Dlt (lam k)
    · obtain ⟨k, hk⟩ := h
      rw [glueBwd_eq hσ hcoh hk, glueFwd_eq hcoh ((hσ k).mem_symm n hk),
        Equiv.apply_symm_apply]
    · rw [glueBwd_of_not h, glueFwd_of_not h]
  have hcohen : ∀ i, glueFwd lam σs (.cohen i) = .cohen (glueCoh lam σs i) := by
    intro i
    by_cases h : ∃ k, (Th.zero : WithTop Th) < lam k
    · have hk := Classical.choose_spec h
      rw [glueFwd_eq hcoh (cohen_mem_Dlt_iff.2 hk), (σs _).map_cohen]
      unfold glueCoh
      rw [dite_eq_left h]
    · have h' : ¬ ∃ k, Node.cohen i ∈ Dlt (lam k) := fun ⟨k, hk⟩ =>
        h ⟨k, cohen_mem_Dlt_iff.1 hk⟩
      rw [glueFwd_of_not h']
      unfold glueCoh
      rw [dite_eq_right h]
      rfl
  let σ : NodeEquiv := ⟨⟨glueFwd lam σs, glueBwd lam σs, bf, fb⟩, glueCoh lam σs, hcohen⟩
  refine ⟨σ, ⟨fun γ j i => ?_⟩, fun k n hn => glueFwd_eq hcoh hn,
    fun k n hn => glueBwd_eq hσ hcoh hn, fun n hn => glueFwd_of_not hn⟩
  show ∃ j' i', glueFwd lam σs (.node γ j i) = .node γ j' i'
  by_cases h : ∃ k, Node.node γ j i ∈ Dlt (lam k)
  · obtain ⟨k, hk⟩ := h
    rw [glueFwd_eq hcoh hk]
    exact (hσ k).shape.node γ j i
  · rw [glueFwd_of_not h]
    exact ⟨j, i, rfl⟩

/-- §6 (limit cuts): admissible permutations of increasing initial segments, agreeing on their
common nodes and fixing the nodes of a downward closed `I` there, glue and extend to an admissible
permutation fixing `I` pointwise. -/
theorem exists_relab_glue (hσ : ∀ k, PRelab (lam k) (σs k))
    (hcoh : ∀ k k', ∀ n ∈ Dlt (lam k), n ∈ Dlt (lam k') → (σs k).toEquiv n = (σs k').toEquiv n)
    {I : Set Node} (hI : DownClosed I)
    (hfix : ∀ k, ∀ n ∈ I, n ∈ Dlt (lam k) → (σs k).toEquiv n = n) :
    ∃ π : NodeEquiv, Relab π ∧ (∀ k, ∀ n ∈ Dlt (lam k), π.toEquiv n = (σs k).toEquiv n) ∧
      ∀ n ∈ I, π.toEquiv n = n := by
  obtain ⟨σ, hσS, hag, hags, hid⟩ := exists_glue hσ hcoh
  obtain ⟨β, hβ⟩ := exists_bound lam
  have hsub : ∀ {t : Node}, t ∈ Dlt β → ∃ k, t ∈ Dlt (lam k) := by
    intro t ht
    obtain ⟨k, hk⟩ := (hβ _).1 (layer_lt_of_mem_Dlt ht)
    exact ⟨k, mem_Dlt_iff.2 ⟨hk, mem_D_of_mem_Dlt ht⟩⟩
  have hsup : ∀ {k : ι} {t : Node}, t ∈ Dlt (lam k) → t ∈ Dlt β := by
    intro k t ht
    exact mem_Dlt_iff.2 ⟨(hβ _).2 ⟨k, layer_lt_of_mem_Dlt ht⟩, mem_D_of_mem_Dlt ht⟩
  have hPR : PRelab β σ := by
    refine ⟨hσS, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨k, hk⟩ := hsub ht
      rw [hag k t hk]
      exact hsup ((hσ k).mem t hk)
    · obtain ⟨k, hk⟩ := hsub ht
      rw [hags k t hk]
      exact hsup ((hσ k).mem_symm t hk)
    · obtain ⟨k, hk⟩ := hsub ht
      rw [hag k t hk, (hσ k).pred t hk]
      refine Set.image_congr fun m hm => (hag k m ?_).symm
      exact downClosed_nodesBelow_spec (lam k) t hk hm
  obtain ⟨π, hπ, hπag, hπI⟩ := exists_relab_fixing hPR hI fun n hn hl => by
    by_cases h : ∃ k, n ∈ Dlt (lam k)
    · obtain ⟨k, hk⟩ := h
      rw [hag k n hk]
      exact hfix k n hn hk
    · exact hid n h
  refine ⟨π, hπ, fun k n hn => ?_, hπI⟩
  rw [hπag n (layer_lt_of_mem_Dlt (hsup hn)), hag k n hn]

end Glue

/-! ## Nodes with fixed predecessors -/

namespace PRelab

variable {α : WithTop Th} {π : NodeEquiv}

/-- A node of `D_{<α}` whose predecessors are fixed goes to a copy of itself. -/
theorem pred_eq_of_fix (h : PRelab α π) {t : Node} (ht : t ∈ Dlt α)
    (hfix : ∀ m ∈ t.pred, π.toEquiv m = m) :
    (π.toEquiv t).layer = t.layer ∧ (π.toEquiv t).pred = t.pred := by
  refine ⟨h.shape.layer t, ?_⟩
  rw [h.pred t ht]
  calc π.toEquiv '' t.pred = id '' t.pred := Set.image_congr hfix
    _ = t.pred := Set.image_id _

end PRelab

/-- The inverse of a permutation fixing a set pointwise fixes it pointwise. -/
theorem NodeEquiv.symm_fix {π : NodeEquiv} {J : Set Node} (h : ∀ n ∈ J, π.toEquiv n = n) :
    ∀ n ∈ J, π.toEquiv.symm n = n := fun n hn => by
  rw [Equiv.symm_apply_eq, h n hn]

end

end OCA
