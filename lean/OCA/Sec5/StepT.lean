import OCA.Sec5.Cut

/-!
# PROOF.md §5.2, `T` layers: adding parent nodes

The new parent nodes of the `T` layer `β` (those of `M`, outside `I`) are sent to fresh copies of
their types, not listed by the given condition, by a permutation fixing `J_β`.  Their stems below
`η` are copied, the slots from `η` on are left empty; the moved side items and the needed formal
sections are added.  At the layer `β` a moved side item with a slot tuple from `η` on only uses old
parents on its coordinates, so its normalized version is already in `h^β`; at a later layer a moved
item only differs from its cleaned version (which is in `h^β`) by words that are never in the
generic.
-/

namespace OCA

open Classical Cardinal

noncomputable section

namespace Sec5

/-- (oca-g) New parent nodes of a `T` layer can be sent to fresh copies of their types (outside a
given countable set) by an admissible permutation fixing `I ∪ D_{<β}`. -/
theorem relab_fresh {I : Set Node} (hI : DownClosed I) (hIc : #I ≤ μc) {β : Th} (hβ : β.IsT)
    {N : Set Node} (hN : N.Countable) (hND : N ⊆ D β) (hNI : ∀ t ∈ N, t ∉ I) {A : Set Node}
    (hA : A.Countable) :
    ∃ ρ : NodeEquiv, Relab ρ ∧ Fixes ρ (I ∪ Dlt β) ∧
      ∀ t ∈ N, ρ.toEquiv t ∈ D β ∧ ρ.toEquiv t ∉ A :=
  exists_relab_fresh hI hIc hβ hN hND hNI hA

theorem Fixes.symm_apply {π : NodeEquiv} {J : Set Node} (h : Fixes π J) {n : Node} (hn : n ∈ J) :
    π.toEquiv.symm n = n := by
  rw [Equiv.symm_apply_eq, h n hn]

theorem Fixes.mem_of_symm {π : NodeEquiv} {J : Set Node} (h : Fixes π J) {n : Node}
    (hn : π.toEquiv.symm n ∈ J) : n = π.toEquiv.symm n := by
  have := h _ hn
  rw [Equiv.apply_symm_apply] at this
  exact this

/-- A `T` datum whose parents and stem codes are fixed by `π` keeps its parents and stems. -/
theorem TData.map_fixed {x : TData} (hx : x.Small) {π : NodeEquiv} {K : Set Node}
    (hπ : Fixes π K) (hpar : x.parents ⊆ K)
    (hstem : ∀ t ζ y, x.stem t ζ = some y → y.nodes ⊆ K) :
    (x.map π).parents = x.parents ∧ ∀ t ζ, (x.map π).stem t ζ = x.stem t ζ := by
  refine ⟨?_, fun t ζ => ?_⟩
  · rw [TData.map_parents]
    ext n
    constructor
    · rintro ⟨m, hm, rfl⟩
      rw [hπ m (hpar hm)]
      exact hm
    · intro hn
      exact ⟨n, hn, hπ n (hpar hn)⟩
  · rw [TData.map_stem]
    by_cases hs : x.stem (π.toEquiv.symm t) ζ = none
    · rw [hs]
      by_cases ht : x.stem t ζ = none
      · rw [ht]; rfl
      · exfalso
        have htp := (hx.2.2.1 t ζ ht).1
        rw [hπ.symm_apply (hpar htp)] at hs
        exact ht hs
    · have htp := (hx.2.2.1 _ ζ hs).1
      have heq := hπ.mem_of_symm (hpar htp)
      rw [← heq] at hs ⊢
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hs
      rw [hy]
      simp only [Option.map_some, Option.some.injEq]
      rw [PCode.map_congr π NodeEquiv.refl (fun n hn => hπ n (hstem t ζ y hy hn)), PCode.map_refl]

/-- An `R` datum whose nodes are fixed by `π` is fixed. -/
theorem RData.map_fixed {x : RData} (hx : x.Small) {π : NodeEquiv} {K : Set Node}
    (hπ : Fixes π K) (hnodes : x.nodes ⊆ K) : x.map π = x := by
  refine RData.ext' ?_ rfl fun r ζ => ?_
  · ext n
    constructor
    · rintro ⟨m, hm, rfl⟩
      rw [hπ m (hnodes hm)]
      exact hm
    · intro hn
      exact ⟨n, hn, hπ n (hnodes hn)⟩
  · show x.str (π.toEquiv.symm r) ζ = x.str r ζ
    by_cases hr : x.str r ζ = true
    · rw [hπ.symm_apply (hnodes (hx.2 r ζ hr).1)]
    · by_cases hr' : x.str (π.toEquiv.symm r) ζ = true
      · have hm := (hx.2 _ ζ hr').1
        have heq := hπ.mem_of_symm (hnodes hm)
        rw [← heq] at hr'
        exact absurd hr' hr
      · simp only [Bool.not_eq_true] at hr hr'
        rw [hr, hr']

namespace Setting

variable {𝒬 : Set QFam} (S : Setting 𝒬)

theorem hc_restrict_of_le {β : Th} {ℓ : WithTop Th} (hβℓ : (β : WithTop Th) ≤ ℓ)
    (hβα : (β : WithTop Th) ≤ S.α) : (S.hc ℓ).restrict β = S.h.restrict β := by
  rw [← Cond.res_coe, ← Cond.res_coe]
  show Cond.res (Cond.cut S.h (S.J ℓ)) β = _
  rw [← cut_res_comm]
  exact cut_eq_self (Cs_res S.h_mem hβα) ((Dlt_mono hβℓ).trans Set.subset_union_right)

/-- The `T` datum of `h^{β+1}` at a layer `ξ ≠ β` agrees with that of `h^β` on parents and stems,
and is fixed by a permutation fixing `J_β`. -/
theorem hc_succ_t_fixed {β ξ : Th} (hξβ : ξ ≠ β) (hξα : (ξ : WithTop Th) < S.α)
    {ρ : NodeEquiv} (hρ : Fixes ρ (S.J β)) :
    (((S.hc (β.succ : WithTop Th) ξ).t).map ρ).parents = (S.hc β ξ).t.parents ∧
    (∀ t ζ, (((S.hc (β.succ : WithTop Th) ξ).t).map ρ).stem t ζ = (S.hc β ξ).t.stem t ζ) ∧
    ((S.hc (β.succ : WithTop Th) ξ).t.map ρ).height = (S.hc β ξ).t.height := by
  have hsm : (S.hc (β.succ : WithTop Th) ξ).t.Small := (cut_small S.h_mem.1 _).2 ξ |>.1
  rw [S.hc_t, S.hc_t] at *
  have hfacts := datum_facts S.h_mem hξα
  have hpar : ((S.h ξ).t.cut (S.J (β.succ : WithTop Th))).parents ⊆ S.J β := fun n hn =>
    (S.J_succ_iff hξβ (hfacts.1.1 hn.1)).1 hn.2
  have hstemK : ∀ t ζ y, ((S.h ξ).t.cut (S.J (β.succ : WithTop Th))).stem t ζ = some y →
      y.nodes ⊆ S.J β := by
    intro t ζ y hy
    have hy' : (if t ∈ S.J (β.succ : WithTop Th) then (S.h ξ).t.stem t ζ else none) = some y := hy
    split_ifs at hy' with ht
    have htp := hfacts.1.2.1 t ζ (by rw [hy']; simp)
    have htJ : t ∈ S.J β := (S.J_succ_iff hξβ (hfacts.1.1 htp)).1 ht
    have hT : ξ.IsT := by
      by_contra hT
      have hl := S.h_mem.2.2 ξ hξα
      by_cases hR : ξ.IsR
      · rw [Layers.spec_legal_R hR] at hl
        rw [hl.2.1] at hy'
        simp [TData.empty] at hy'
      · rw [Layers.spec_legal, if_neg hT, if_neg hR] at hl
        rw [hl.2] at hy'
        simp [LDatum.empty, TData.empty] at hy'
    have hf := Layers.tLegalFacts hT (S.h_mem.2.2 ξ hξα)
    exact fun n hn => S.J_down β t htJ (imageOf_subset_pred t (hf.stemNodes t ζ y hy' hn))
  have hfix := TData.map_fixed hsm hρ hpar hstemK
  refine ⟨?_, fun t ζ => ?_, rfl⟩
  · rw [hfix.1]
    ext n
    simp only [TData.cut, Set.mem_inter_iff]
    exact ⟨fun h => ⟨h.1, (S.J_succ_iff hξβ (hfacts.1.1 h.1)).1 h.2⟩,
      fun h => ⟨h.1, (S.J_succ_iff hξβ (hfacts.1.1 h.1)).2 h.2⟩⟩
  · rw [hfix.2]
    show (if t ∈ S.J (β.succ : WithTop Th) then (S.h ξ).t.stem t ζ else none) =
      (if t ∈ S.J β then (S.h ξ).t.stem t ζ else none)
    by_cases hs : (S.h ξ).t.stem t ζ = none
    · simp [hs]
    · have htp := hfacts.1.2.1 t ζ hs
      have := S.J_succ_iff hξβ (hfacts.1.1 htp) (n := t)
      by_cases ht : t ∈ S.J β
      · rw [if_pos ht, if_pos (this.2 ht)]
      · rw [if_neg ht, if_neg (fun h => ht (this.1 h))]

/-- The `R` datum of `h^{β+1}` at a layer `ξ ≠ β` is that of `h^β`, fixed by `ρ`. -/
theorem hc_succ_r_fixed {β ξ : Th} (hξβ : ξ ≠ β) (hξα : (ξ : WithTop Th) < S.α)
    {ρ : NodeEquiv} (hρ : Fixes ρ (S.J β)) :
    ((S.hc (β.succ : WithTop Th) ξ).r).map ρ = (S.hc β ξ).r := by
  have hsm : (S.hc (β.succ : WithTop Th) ξ).r.Small := (cut_small S.h_mem.1 _).2 ξ |>.2
  have hfacts := datum_facts S.h_mem hξα
  rw [S.hc_r] at hsm ⊢
  rw [S.hc_r]
  have hnodes : ((S.h ξ).r.cut (S.J (β.succ : WithTop Th))).nodes ⊆ S.J β := fun n hn =>
    (S.J_succ_iff hξβ (hfacts.2.1 hn.1)).1 hn.2
  rw [RData.map_fixed hsm hρ hnodes]
  refine RData.ext' ?_ rfl fun r ζ => ?_
  · ext n
    simp only [RData.cut, Set.mem_inter_iff]
    exact ⟨fun h => ⟨h.1, (S.J_succ_iff hξβ (hfacts.2.1 h.1)).1 h.2⟩,
      fun h => ⟨h.1, (S.J_succ_iff hξβ (hfacts.2.1 h.1)).2 h.2⟩⟩
  · show (if r ∈ S.J (β.succ : WithTop Th) then (S.h ξ).r.str r ζ else false) =
      (if r ∈ S.J β then (S.h ξ).r.str r ζ else false)
    by_cases hs : (S.h ξ).r.str r ζ = true
    · have := S.J_succ_iff hξβ (hfacts.2.1 (hfacts.2.2 r ζ hs)) (n := r)
      by_cases hr : r ∈ S.J β
      · rw [if_pos hr, if_pos (this.2 hr)]
      · rw [if_neg hr, if_neg (fun h => hr (this.1 h))]
    · simp only [Bool.not_eq_true] at hs
      split_ifs <;> simp [hs]

theorem newSlots_height_congr {x' x y : TData} {e : Finset ℕ} {par : ℕ → Node} {ξs : ℕ → Om1}
    (h : x.height = y.height) : NewSlots x' x e par ξs ↔ NewSlots x' y e par ξs := by
  unfold NewSlots
  rw [h]

/-- The added datum at the layer `β`: the new parents with the stems of `u`. -/
def addParents (x : TData) (NN : Set Node) (y : TData) : TData :=
  ⟨x.parents ∪ NN, x.height, fun t ζ => if t ∈ NN then y.stem t ζ else x.stem t ζ, x.side⟩

/-- §5.2, `T` layers: new parent nodes are sent to fresh copies of their types. -/
theorem step_T (hS : S.Shorter) {β : Th} (hβT : β.IsT) (hβ : S.IsCut β)
    (hβα : (β : WithTop Th) < S.α) : S.StepAt β := by
  intro q hq
  have hqm : q ∈ Cs S.α := hq.1
  have hβ1 := S.succ_cut hβ hβα
  have hcβ1 := S.hc_mem hS hβ1
  obtain ⟨hP, hη, hSide, -⟩ := S.h_T hβT hβα hβ.2
  let N : Set Node := {t | t ∈ S.M.nod ∧ t ∈ D β ∧ t ∉ S.I}
  have hNc : N.Countable :=
    (S.M.countable.preimage fun _ _ h => Obj.node.inj h).mono fun t ht => ht.1
  have hqβs := (hqm.1.2 β).1
  obtain ⟨ρ, hρ, hρJ, hρN⟩ := relab_fresh S.I_down S.I_card hβT hNc (fun t ht => ht.2.1)
    (fun t ht => ht.2.2) hqβs.1
  have hρJβ : Fixes ρ (S.J β) := hρJ
  obtain ⟨u, hu_def⟩ : ∃ u, u = (S.hc (β.succ : WithTop Th)).map ρ := ⟨_, rfl⟩
  have hu : u ∈ Cs S.α := by rw [hu_def]; exact (relab_mem hρ).2 hcβ1
  have hhβs : (S.h β).t.Small := (S.h_mem.1.2 β).1
  -- the datum of `u` at `β`
  have hcut : (S.h β).t.cut (S.J (β.succ : WithTop Th)) = (S.h β).t := by
    have := (datum_cut_congr S.h_mem hβα (J := S.J (β.succ : WithTop Th)) (J' := Set.univ)
      fun n hn => ⟨fun _ => trivial, fun _ => Or.inr hn⟩).1
    rw [this, TData.cut_univ]
  have huβ : (u β).t = (S.h β).t.map ρ := by
    rw [hu_def]
    show ((S.hc (β.succ : WithTop Th) β).t).map ρ = _
    rw [S.hc_t, hcut]
  -- `q` extends `h^β`
  have hTq : Layers.TExt (q β).t ((S.h β).t.cut (S.J β)) := by
    have := Layers.T.ext_of_cle hβT hβα hq
    rwa [S.hc_t] at this
  have hηq : S.η ≤ (q β).t.height := by
    rw [← hη]
    exact hTq.height
  have hres : u.restrict β = (S.hc β).restrict β := by
    rw [hu_def, ← Cond.restrict_map,
      S.hc_restrict_of_le (Th.coe_le_coe.2 (Th.lt_succ β).le) hβα.le,
      S.hc_restrict_of_le le_rfl hβα.le]
    exact map_eq_self_of_mem (restrict_mem_Cs S.h_mem hβα.le) Set.subset_union_right hρJβ
  have hqu : Cle β (q.restrict β) (u.restrict β) := by
    rw [hres]
    exact cle_restrict hβα.le hq
  -- the new parents
  let NN : Set Node := ρ.toEquiv '' N
  have hNN : ∀ t ∈ NN, t ∈ D β ∧ t ∉ (q β).t.parents ∧ t ∉ S.I := by
    rintro _ ⟨t₀, ht₀, rfl⟩
    refine ⟨(hρN t₀ ht₀).1, (hρN t₀ ht₀).2, fun hI => ht₀.2.2 ?_⟩
    have h2 := ρ.toEquiv.injective (hρJ _ (Or.inl hI))
    rw [← h2]
    exact hI
  have hNNstem : ∀ t ∈ NN, ∀ ζ, S.η ≤ ζ → (u β).t.stem t ζ = none := by
    intro t _ ζ hζ
    rw [huβ, TData.map_stem, Layers.stem_none_of_le hhβs (by rw [hη]; exact hζ)]
    rfl
  -- the condition `q'`: `q` with the new parents listed at `β`
  let x' : TData := addParents (q β).t NN (u β).t
  have hlq := hqm.2.2 β hβα
  rw [Layers.spec_legal_T hβT] at hlq
  obtain ⟨hcq, hrE, hsm, hparq, hstemq, hsideq⟩ := hlq
  have hlu := hu.2.2 β hβα
  rw [Layers.spec_legal_T hβT] at hlu
  obtain ⟨-, -, hsmu, hparu, hstemu, -⟩ := hlu
  have huη : (u β).t.height = S.η := by rw [huβ]; exact hη
  have hXs : x'.Small := by
    refine ⟨hsm.1.union (hNc.image _), hsm.2.1, fun t ζ h => ?_, fun t ζ y h => ?_, hsm.2.2.2.2⟩
    · by_cases ht : t ∈ NN
      · have h' : (u β).t.stem t ζ ≠ none := by
          simpa [x', addParents, ht] using h
        refine ⟨Or.inr ht, ?_⟩
        have := (hsmu.2.2.1 t ζ h').2
        rw [huη] at this
        exact lt_of_lt_of_le this hηq
      · have h' : (q β).t.stem t ζ ≠ none := by
          simpa [x', addParents, ht] using h
        exact ⟨Or.inl (hsm.2.2.1 t ζ h').1, (hsm.2.2.1 t ζ h').2⟩
    · by_cases ht : t ∈ NN
      · have h' : (u β).t.stem t ζ = some y := by
          simpa [x', addParents, ht] using h
        exact hsmu.2.2.2.1 t ζ y h'
      · have h' : (q β).t.stem t ζ = some y := by
          simpa [x', addParents, ht] using h
        exact hsm.2.2.2.1 t ζ y h'
  have hxl : q.restrict β ∈ (spec β).legal ⟨x', (q β).r⟩ := by
    rw [Layers.spec_legal_T hβT]
    refine ⟨hcq, hrE, hXs, ?_, fun t ζ y hy => ?_, fun s hs => ?_⟩
    · rintro t (ht | ht)
      · exact hparq ht
      · exact (hNN t ht).1
    · by_cases ht : t ∈ NN
      · have h' : (u β).t.stem t ζ = some y := by
          simpa [x', addParents, ht] using hy
        obtain ⟨h1, h2⟩ := hstemu t ζ y h'
        exact ⟨h1, forcedOne_of_cle hqu h2⟩
      · have h' : (q β).t.stem t ζ = some y := by
          simpa [x', addParents, ht] using hy
        exact hstemq t ζ y h'
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hsideq s hs
      exact ⟨h1, fun i => Or.inl (h2 i), h3, h4, h5⟩
  have hxle : q.restrict β ∈ (spec β).le ⟨x', (q β).r⟩ (q β) := by
    rw [Layers.spec_le_T hβT]
    refine ⟨hcq, Set.subset_union_left, le_rfl, fun t ht ζ _ => ?_, subset_rfl,
      Layers.tRules_of_noNew (x' := x') (x := (q β).t) (Layers.side_nonempty (hqm.2.2 β hβα))
        (fun _ _ h1 h2 => absurd h2 (not_lt.2 h1)) _⟩
    have hnt : t ∉ NN := fun h => (hNN t h).2.1 ht
    simp [x', addParents, hnt]
  obtain ⟨hq'm, hq'q⟩ := Layers.put_self_mem_le (x := ⟨x', (q β).r⟩) hβα hqm
    ⟨hXs, (hqm.1.2 β).2⟩ hxl hxle
  obtain ⟨q', hq'_def⟩ : ∃ q', q' = Layers.put (q.restrict β) q β ⟨x', (q β).r⟩ := ⟨_, rfl⟩
  rw [← hq'_def] at hq'm hq'q
  have hq'β : q' β = ⟨x', (q β).r⟩ := by rw [hq'_def, Layers.put_self]
  have hq'o : ∀ ξ, ξ ≠ β → q' ξ = q ξ := fun ξ hξ => by rw [hq'_def, Layers.put_restrict_eq hξ]
  have hq'res : ∀ γ : Th, γ ≤ β → q'.restrict γ = q.restrict γ := fun γ hγ => by
    rw [hq'_def, Layers.put_restrict_of_le hγ, Layers.restrict_restrict hγ]
  -- the merge
  have huγ : ∀ γ : Th, (u γ).t = ((S.hc (β.succ : WithTop Th) γ).t).map ρ := fun γ => by
    rw [hu_def]; rfl
  have hfixI : ∀ t ∈ S.I, ρ.toEquiv t = t := fun t ht => hρJ t (Or.inl ht)
  -- the stems of `h` at old parents are fixed by `ρ`
  have hstemfix : ∀ t ∈ S.I, ∀ ζ, ((S.h β).t.stem t ζ).map (PCode.map ρ) = (S.h β).t.stem t ζ := by
    intro t htI ζ
    cases hy : (S.h β).t.stem t ζ with
    | none => rfl
    | some y =>
      have hf := Layers.tLegalFacts hβT (S.h_mem.2.2 β hβα)
      simp only [Option.map_some, Option.some.injEq]
      rw [PCode.map_congr ρ NodeEquiv.refl (fun n hn => hρJβ n
        (Or.inl (S.I_down t htI (imageOf_subset_pred t (hf.stemNodes t ζ y hy hn))))),
        PCode.map_refl]
  have hmerge := merge hq'm hu ?_ ?_ ?_
  · refine ⟨ρ, hρ, hρJβ, mergeC S.α q' u, cle_trans hmerge.1 hq'q, ?_⟩
    rw [← hu_def]
    exact hmerge.2
  -- parents, heights, stems
  · intro γ hγT hγα
    by_cases hγβ : γ = β
    · subst hγβ
      rw [hq'β, huβ]
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨t, ht, rfl⟩
        by_cases htI : t ∈ S.I
        · left
          rw [hfixI t htI]
          exact hTq.parents ⟨ht, Or.inl htI⟩
        · right
          rw [hP] at ht
          exact ⟨t, ⟨ht.1, ht.2, htI⟩, rfl⟩
      · show (S.h γ).t.height ≤ (q γ).t.height
        rw [hη]
        exact hηq
      · rintro _ ⟨t, ht, rfl⟩ ζ hζ
        by_cases htI : t ∈ S.I
        · have hnt : ρ.toEquiv t ∉ NN := by
            rw [hfixI t htI]
            exact fun h => (hNN t h).2.2 htI
          show (if ρ.toEquiv t ∈ NN then (u γ).t.stem (ρ.toEquiv t) ζ
            else (q γ).t.stem (ρ.toEquiv t) ζ) = ((S.h γ).t.map ρ).stem (ρ.toEquiv t) ζ
          rw [if_neg hnt, TData.map_stem_apply, hstemfix t htI ζ, hfixI t htI,
            hTq.stem t ⟨ht, Or.inl htI⟩ ζ hζ]
          show (if t ∈ S.J γ then (S.h γ).t.stem t ζ else none) = _
          rw [if_pos (S.I_subset_J _ htI)]
        · have hmem : ρ.toEquiv t ∈ NN := by
            rw [hP] at ht
            exact ⟨t, ⟨ht.1, ht.2, htI⟩, rfl⟩
          show (if ρ.toEquiv t ∈ NN then (u γ).t.stem (ρ.toEquiv t) ζ
            else (q γ).t.stem (ρ.toEquiv t) ζ) = ((S.h γ).t.map ρ).stem (ρ.toEquiv t) ζ
          rw [if_pos hmem, huβ]
    · rw [hq'o γ hγβ, huγ]
      have hfx := S.hc_succ_t_fixed hγβ hγα hρJβ
      have hTqγ := Layers.T.ext_of_cle hγT hγα hq
      rw [hfx.1, hfx.2.2]
      refine ⟨hTqγ.parents, hTqγ.height, fun t ht ζ hζ => ?_⟩
      rw [hfx.2.1]
      exact hTqγ.stem t ht ζ hζ
  -- `R` layers
  · intro ρ' hρ'R hρ'α
    have hρ'β : ρ' ≠ β := fun h => Th.not_isT_of_isR hρ'R (h ▸ hβT)
    rw [hq'o ρ' hρ'β]
    have hur : (u ρ').r = (S.hc β ρ').r := by
      rw [hu_def]
      exact S.hc_succ_r_fixed hρ'β hρ'α hρJβ
    rw [hur]
    exact Layers.R.ext_of_cle hρ'R hρ'α hq
  -- rule 1
  · intro γ hγT hγα c hcq' _ s hs ξs hN
    refine forcedOne_of_cle hcq' ?_
    rcases lt_trichotomy γ β with hlt | heq | hgt
    · -- earlier layers: nothing new
      rw [hq'res γ hlt.le]
      have hq'γ : q' γ = q γ := hq'o γ hlt.ne
      rw [huγ γ] at hs hN
      obtain ⟨s₀, hs₀, rfl⟩ := hs
      have hfacts := datum_facts S.h_mem hγα
      rw [S.hc_t] at hs₀
      have hs₀' : s₀ ∈ (S.h γ).t.side := hs₀.1
      have hfixs : SideItem.map ρ s₀ = s₀ := by
        refine SideItem.ext' rfl (funext fun i => ?_) ?_
        · exact hρJβ _ (Or.inr ⟨γ, Th.coe_lt_coe.2 hlt,
            hfacts.1.1 ((hfacts.1.2.2 s₀ hs₀').1 i)⟩)
        · show s₀.F.map ρ = s₀.F
          rw [CCode.map_congr ρ NodeEquiv.refl (fun n hn => hρJβ n (Or.inr (Dlt_mono
            (Th.coe_le_coe.2 hlt.le) ((hfacts.1.2.2 s₀ hs₀').2 hn)))), CCode.map_refl]
      rw [hfixs] at hN ⊢
      have hs₁ : s₀ ∈ (S.hc β γ).t.side := by
        rw [S.hc_t]
        refine ⟨hs₀', fun i => ?_, fun n hn => ?_⟩
        · exact (S.J_succ_iff hlt.ne (hfacts.1.1 ((hfacts.1.2.2 s₀ hs₀').1 i))).1 (hs₀.2.1 i)
        · exact Or.inr (Dlt_mono (Th.coe_le_coe.2 hlt.le) ((hfacts.1.2.2 s₀ hs₀').2 hn))
      have hN' : NewSlots (q γ).t (S.hc β γ).t s₀.d s₀.par ξs := by
        have h1 := (newSlots_height_congr (S.hc_succ_t_fixed hlt.ne hγα hρJβ).2.2).1 hN
        rw [hq'γ] at h1
        exact h1
      rw [hq'γ]
      exact rule1_of_cle hq hγT hγα hs₁ hN'
    · -- the layer `β`
      subst heq
      rw [hq'res γ le_rfl]
      rw [huβ] at hs hN
      obtain ⟨s₀, hs₀, rfl⟩ := hs
      have hAll : s₀ ∈ S.M.items ∧ Allowed γ s₀ := by
        rw [hSide] at hs₀
        exact hs₀
      have hFfix : s₀.F.map ρ = s₀.F :=
        by rw [CCode.map_congr ρ NodeEquiv.refl (fun n hn => hρJβ n (Or.inr (hAll.2.2.2.2.1 hn))),
          CCode.map_refl]
      -- the coordinates use old parents only
      have hold : ∀ i ∈ s₀.d, s₀.par i ∈ S.I := by
        intro i hi
        by_contra hI
        have hpp : s₀.par i ∈ (S.h γ).t.parents :=
          ((Layers.tLegalFacts hγT (S.h_mem.2.2 γ hγα)).side s₀ hs₀).2.1 i
        rw [hP] at hpp
        have hmem : ρ.toEquiv (s₀.par i) ∈ NN := ⟨s₀.par i, ⟨hpp.1, hpp.2, hI⟩, rfl⟩
        obtain ⟨h1, -, h3⟩ := hN.1 i hi
        apply h3
        rw [hq'β]
        show (if ρ.toEquiv (s₀.par i) ∈ NN then (u γ).t.stem (ρ.toEquiv (s₀.par i)) (ξs i)
          else (q γ).t.stem (ρ.toEquiv (s₀.par i)) (ξs i)) = none
        rw [if_pos hmem]
        exact hNNstem _ hmem _ (by rw [← huη, huβ]; exact h1)
      -- the normalized item is in `h^β`
      have hne : s₀.d.Nonempty := hAll.2.1
      have hs₁ : normItem s₀ ∈ (S.hc γ γ).t.side := by
        rw [S.hc_t]
        refine ⟨?_, fun i => Or.inl (normItem_par_mem hold hne i), fun n hn =>
          Or.inr (hAll.2.2.2.2.1 hn)⟩
        rw [hSide]
        refine ⟨S.normItem_mem hAll.1, hAll.2.1, fun i => ?_, hAll.2.2.2⟩
        obtain ⟨j, hj⟩ := normItem_par_subset s₀ i
        rw [hj]
        exact hAll.2.2.1 j
      have hq'stem : ∀ i ∈ s₀.d, ∀ ζ, x'.stem (ρ.toEquiv (s₀.par i)) ζ = (q γ).t.stem (s₀.par i) ζ := by
        intro i hi ζ
        rw [hfixI _ (hold i hi)]
        show (if s₀.par i ∈ NN then (u γ).t.stem (s₀.par i) ζ else (q γ).t.stem (s₀.par i) ζ) = _
        rw [if_neg (fun h => (hNN _ h).2.2 (hold i hi))]
      have hnp : ∀ i ∈ s₀.d, (normItem s₀).par i = s₀.par i := fun i hi => by
        simp only [normItem, if_pos hi]
      have hN₁ : NewSlots (q γ).t (S.hc γ γ).t (normItem s₀).d (normItem s₀).par ξs := by
        refine ⟨fun i hi => ?_, fun i hi i' hi' hii' => ?_⟩
        · have hi0 : i ∈ s₀.d := hi
          obtain ⟨h1, h2, h3⟩ := hN.1 i hi
          rw [hq'β] at h2 h3
          refine ⟨?_, h2, ?_⟩
          · rw [S.hc_t]
            show (S.h γ).t.height ≤ ξs i
            rw [hη, ← huη, huβ]
            exact h1
          · rw [hnp i hi0, ← hq'stem i hi0]
            exact h3
        · have hi0 : i ∈ s₀.d := hi
          have hi0' : i' ∈ s₀.d := hi'
          rw [hnp i hi0, hnp i' hi0']
          have := hN.2 i hi i' hi' hii'
          simp only [SideItem.map_par] at this
          rw [hfixI _ (hold i hi0), hfixI _ (hold i' hi0')] at this
          exact this
      have hr1 := rule1_of_cle hq hγT hγα hs₁ hN₁
      have hmemF : memF wordAtom (SideItem.map ρ s₀).F
          (fun i => codeBits (tupleCodes (q' γ).t (SideItem.map ρ s₀).par ξs i)) =
          memF (wordAtom : Word → Set (PG (Layers.Hs γ) γ)) (normItem s₀).F
            (fun i => codeBits (tupleCodes (q γ).t (normItem s₀).par ξs i)) := by
        show memF wordAtom (s₀.F.map ρ) _ = memF wordAtom s₀.F _
        rw [hFfix]
        refine Layers.memF_congr _ _ fun i hi => ?_
        have hi' : i ∈ s₀.d := by rw [← hAll.2.2.2.1]; exact hi
        show codeBits ((((q' γ).t.stem (ρ.toEquiv (s₀.par i)) (ξs i))).getD ⟨∅⟩) =
          codeBits ((((q γ).t.stem ((normItem s₀).par i) (ξs i))).getD ⟨∅⟩)
        rw [hnp i hi', hq'β]
        show codeBits (((x'.stem (ρ.toEquiv (s₀.par i)) (ξs i))).getD ⟨∅⟩) = _
        rw [hq'stem i hi' (ξs i)]
      rw [hmemF]
      exact hr1
    · -- later layers: cleaned items
      have hq'γ : q' γ = q γ := hq'o γ hgt.ne'
      have hc1 : Cle γ (q'.restrict γ) (q.restrict γ) := cle_restrict hγα.le hq'q
      refine forcedOne_of_cle hc1 ?_
      rw [huγ γ] at hs hN
      obtain ⟨s₀, hs₀, rfl⟩ := hs
      have hfacts := datum_facts S.h_mem hγα
      rw [S.hc_t] at hs₀
      have hs₀' : s₀ ∈ (S.h γ).t.side := hs₀.1
      have hparJ : ∀ i, s₀.par i ∈ S.J β := fun i =>
        (S.J_succ_iff hgt.ne' (hfacts.1.1 ((hfacts.1.2.2 s₀ hs₀').1 i))).1 (hs₀.2.1 i)
      have hparfix : ρ.toEquiv ∘ s₀.par = s₀.par := funext fun i => hρJβ _ (hparJ i)
      obtain ⟨hγM, -⟩ := S.h_supp (fun he => by rw [he] at hs₀'; exact hs₀')
      have hSγ := (S.h_T hγT hγα hγM).2.2.1
      have hAll : s₀ ∈ S.M.items ∧ Allowed γ s₀ := by
        rw [hSγ] at hs₀'
        exact hs₀'
      -- the cleaned item
      have hcleanJ : (cleanC s₀.F).nodes ⊆ S.J β := by
        intro n hn
        have hnJ := hs₀.2.2 (nodes_cleanC_subset _ hn)
        rcases hnJ with hI | ⟨η, hη', hnη⟩
        · exact Or.inl hI
        · right
          have hle := Th.lt_succ_iff.1 (Th.coe_lt_coe.1 hη')
          rcases eq_or_lt_of_le hle with rfl | hlt'
          · exfalso
            have hpar := isParent_of_mem_D_T hβT hnη
            rcases nodes_cleanC_kind _ hn with hc | hr
            · exact not_isCohen_of_isParent hpar hc
            · exact not_isR_of_isParent hpar hr
          · exact ⟨η, Th.coe_lt_coe.2 hlt', hnη⟩
      have hs₁ : cleanItem s₀ ∈ (S.hc β γ).t.side := by
        rw [S.hc_t]
        refine ⟨?_, hparJ, hcleanJ⟩
        rw [hSγ]
        refine ⟨S.cleanItem_mem hAll.1, hAll.2.1, hAll.2.2.1, ?_, ?_, ?_, ?_⟩
        · show (cleanC s₀.F).dim = s₀.d
          rw [dim_cleanC]
          exact hAll.2.2.2.1
        · exact (nodes_cleanC_subset _).trans hAll.2.2.2.2.1
        · exact ctbl_cleanC hAll.2.2.2.2.2.1
        · intro w hw
          exact hAll.2.2.2.2.2.2 w (words_cleanC _ hw).1
      have hN₁ : NewSlots (q γ).t (S.hc β γ).t (cleanItem s₀).d (cleanItem s₀).par ξs := by
        have h1 := (newSlots_height_congr (S.hc_succ_t_fixed hgt.ne' hγα hρJβ).2.2).1 hN
        have : (SideItem.map ρ s₀).par = s₀.par := hparfix
        rw [this, hq'γ] at h1
        exact h1
      have hr1 := rule1_of_cle hq hγT hγα hs₁ hN₁
      have hmemF : memF wordAtom (SideItem.map ρ s₀).F
          (fun i => codeBits (tupleCodes (q' γ).t (SideItem.map ρ s₀).par ξs i)) =
          memF (wordAtom : Word → Set (PG (Layers.Hs γ) γ)) (cleanItem s₀).F
            (fun i => codeBits (tupleCodes (q γ).t (cleanItem s₀).par ξs i)) := by
        show memF wordAtom (s₀.F.map ρ) (fun i => codeBits (tupleCodes (q' γ).t
          (ρ.toEquiv ∘ s₀.par) ξs i)) = memF wordAtom (cleanC s₀.F) _
        rw [hparfix, hq'γ, ← memF_cleanC (s₀.F.map ρ), ← cleanC_map hρ.shape,
          CCode.map_congr ρ NodeEquiv.refl (fun n hn => hρJβ n (hcleanJ hn)), CCode.map_refl]
        rfl
      rw [hmemF]
      exact hr1

end Setting

end Sec5

end

end OCA
