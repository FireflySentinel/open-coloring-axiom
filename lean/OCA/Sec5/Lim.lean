import OCA.Sec5.StepC

/-!
# PROOF.md §5.6: limit cuts

Below a limit cut `ℓ` all data of `h^ℓ` are already in earlier cuts.  At a later `T` layer only the
side items on old parents remain to be checked: if `M ∩ ℓ` is not cofinal in `ℓ`, every such item
was already in an earlier cut; otherwise the colors of the quotient maximal conditions over the cuts
`ξ_j` cofinal in `M ∩ ℓ` are in `M`, hence in the side sets of the `h^{ξ_j}`, and the slot tuples
avoid them.
-/

namespace OCA

open Classical Cardinal

noncomputable section

namespace Sec5

namespace Setting

variable {𝒬 : Set QFam} (S : Setting 𝒬)

theorem Word.merge_empty' (w : Word) : w.merge Word.empty = w := by
  refine Word.ext' (fun i => ?_) (fun r n => ?_)
  · simp [Word.merge, Word.empty]
  · simp [Word.merge, Word.empty]

theorem Word.supp_finite {w : Word} (hw : w.Fin) : w.supp.Finite := by
  refine ((hw.1.image Node.cohen).union (hw.2.image Prod.fst)).subset ?_
  rintro n (⟨i, rfl, hi⟩ | ⟨k, hk⟩)
  · exact Or.inl ⟨i, hi, rfl⟩
  · exact Or.inr ⟨(n, k), hk, rfl⟩

/-- The data of two cuts at a layer agree when the cuts agree on its nodes. -/
theorem cut_layer_congr {γ : Th} (hγα : (γ : WithTop Th) < S.α) {J J' : Set Node}
    (hJ : ∀ n ∈ D γ, n ∈ J ↔ n ∈ J') :
    ((S.h γ).t.cut J).parents = ((S.h γ).t.cut J').parents ∧
    (∀ t ζ, ((S.h γ).t.cut J).stem t ζ = ((S.h γ).t.cut J').stem t ζ) ∧
    (S.h γ).r.cut J = (S.h γ).r.cut J' := by
  obtain ⟨⟨hpar, hstem, -⟩, hnodes, hstr⟩ := datum_facts S.h_mem hγα
  refine ⟨?_, fun t ζ => ?_, RData.ext' ?_ rfl fun r ζ => ?_⟩
  · ext n
    simp only [TData.cut, Set.mem_inter_iff]
    exact ⟨fun h => ⟨h.1, (hJ n (hpar h.1)).1 h.2⟩, fun h => ⟨h.1, (hJ n (hpar h.1)).2 h.2⟩⟩
  · show (if t ∈ J then _ else none) = (if t ∈ J' then _ else none)
    by_cases hs : (S.h γ).t.stem t ζ = none
    · simp [hs]
    · have := hJ t (hpar (hstem t ζ hs))
      by_cases ht : t ∈ J
      · rw [if_pos ht, if_pos (this.1 ht)]
      · rw [if_neg ht, if_neg (fun h => ht (this.2 h))]
  · ext n
    simp only [RData.cut, Set.mem_inter_iff]
    exact ⟨fun h => ⟨h.1, (hJ n (hnodes h.1)).1 h.2⟩, fun h => ⟨h.1, (hJ n (hnodes h.1)).2 h.2⟩⟩
  · show (if r ∈ J then _ else false) = (if r ∈ J' then _ else false)
    by_cases hs : (S.h γ).r.str r ζ = true
    · have := hJ r (hnodes (hstr r ζ hs))
      by_cases hr : r ∈ J
      · rw [if_pos hr, if_pos (this.1 hr)]
      · rw [if_neg hr, if_neg (fun h => hr (this.2 h))]
    · simp only [Bool.not_eq_true] at hs
      split_ifs <;> simp [hs]

theorem cut_layer_congr' {γ : Th} (hγα : (γ : WithTop Th) < S.α) {J J' : Set Node}
    (hJ : S.h γ ≠ LDatum.empty → ∀ n ∈ D γ, n ∈ J ↔ n ∈ J') :
    ((S.h γ).t.cut J).parents = ((S.h γ).t.cut J').parents ∧
    (∀ t ζ, ((S.h γ).t.cut J).stem t ζ = ((S.h γ).t.cut J').stem t ζ) ∧
    (S.h γ).r.cut J = (S.h γ).r.cut J' := by
  by_cases he : S.h γ = LDatum.empty
  · rw [he]
    refine ⟨by simp [TData.cut, LDatum.empty, TData.empty], fun t ζ => by
      simp [TData.cut, LDatum.empty, TData.empty], RData.ext' (by
        simp [RData.cut, LDatum.empty, RData.empty]) rfl fun r ζ => by
        simp [RData.cut, LDatum.empty, RData.empty]⟩
  · exact S.cut_layer_congr hγα (hJ he)

/-- Finitely many layers below a limit cut lie below one earlier cut. -/
theorem exists_cut_above {ℓ : WithTop Th} (hℓ : S.IsCut ℓ) (hlim : S.IsLimCut ℓ) (hne : ∃ ξ, S.IsCut ξ ∧ ξ < ℓ)
    (hcof : ∀ ζ : Th, (ζ : WithTop Th) < ℓ → ∃ ξ : Th, ξ ∈ S.M.lay ∧ ζ ≤ ξ ∧ (ξ : WithTop Th) < ℓ)
    {A : Set Th} (hA : A.Finite) (hAℓ : ∀ a ∈ A, (a : WithTop Th) < ℓ) :
    ∃ ξ, S.IsCut ξ ∧ ξ < ℓ ∧ ∀ a ∈ A, (a : WithTop Th) < ξ := by
  induction A, hA using Set.Finite.induction_on with
  | empty =>
    obtain ⟨ν, hν, hνℓ⟩ := hne
    exact ⟨ν, hν, hνℓ, fun a ha => ha.elim⟩
  | @insert a A _ _ ih =>
    obtain ⟨ξ₁, hξ₁, hξ₁ℓ, h₁⟩ := ih fun b hb => hAℓ b (Or.inr hb)
    obtain ⟨ξ₂, hξ₂M, haξ₂, hξ₂ℓ⟩ := hcof a (hAℓ a (Or.inl rfl))
    have hξ₂ : S.IsCut ξ₂ := ⟨le_of_lt (lt_of_lt_of_le hξ₂ℓ hℓ.1), hξ₂M⟩
    rcases le_total ξ₁ (ξ₂ : WithTop Th) with h | h
    · obtain ⟨ξ₃, hξ₃, h23, hξ₃ℓ⟩ := hlim _ hξ₂ hξ₂ℓ
      refine ⟨ξ₃, hξ₃, hξ₃ℓ, fun b hb => ?_⟩
      rcases hb with rfl | hb
      · exact lt_of_le_of_lt (Th.coe_le_coe.2 haξ₂) h23
      · exact lt_of_lt_of_le (h₁ b hb) (h.trans h23.le)
    · obtain ⟨ξ₃, hξ₃, h13, hξ₃ℓ⟩ := hlim _ hξ₁ hξ₁ℓ
      refine ⟨ξ₃, hξ₃, hξ₃ℓ, fun b hb => ?_⟩
      rcases hb with rfl | hb
      · exact lt_of_le_of_lt (Th.coe_le_coe.2 haξ₂) (lt_of_le_of_lt h h13)
      · exact lt_trans (h₁ b hb) h13

/-- §5.6, limit cuts. -/
theorem step_lim (hS : S.Shorter) {ℓ : WithTop Th} (hℓ : S.IsCut ℓ) (hlim : S.IsLimCut ℓ)
    (hne : ∃ ξ, S.IsCut ξ ∧ ξ < ℓ) : S.LimAt ℓ := by
  intro q hqall q' hq'
  obtain ⟨ν, hν, hνℓ⟩ := hne
  have hq'all : ∀ ξ, S.IsCut ξ → ξ < ℓ → Cle S.α q' (S.hc ξ) :=
    fun ξ h1 h2 => cle_trans hq' (hqall ξ h1 h2)
  have hq'm : q' ∈ Cs S.α := hq'.1
  have hcℓ := S.hc_mem hS hℓ
  -- an earlier cut agreeing with `ℓ` at a layer
  have hagree : ∀ γ : Th, (γ : WithTop Th) < S.α → ∃ ξ, S.IsCut ξ ∧ ξ < ℓ ∧
      (S.h γ ≠ LDatum.empty → ∀ n ∈ D γ, n ∈ S.J ξ ↔ n ∈ S.J ℓ) := by
    intro γ hγα
    by_cases he : S.h γ = LDatum.empty
    · exact ⟨ν, hν, hνℓ, fun h => absurd he h⟩
    by_cases hγℓ : (γ : WithTop Th) < ℓ
    · obtain ⟨ξ', hξ', hγξ', hξ'ℓ⟩ := hlim γ ⟨hγα.le, (S.h_supp he).1⟩ hγℓ
      exact ⟨ξ', hξ', hξ'ℓ, fun _ n hn =>
        ⟨fun _ => Or.inr ⟨γ, hγℓ, hn⟩, fun _ => Or.inr ⟨γ, hγξ', hn⟩⟩⟩
    · refine ⟨ν, hν, hνℓ, fun _ n hn => ?_⟩
      have hl := layer_of_mem_D hn
      constructor
      · rintro (h | ⟨η, hη, hnη⟩)
        · exact Or.inl h
        · exfalso
          have : η = γ := (layer_of_mem_D hnη).symm.trans hl
          subst this
          exact hγℓ (lt_trans hη hνℓ)
      · rintro (h | ⟨η, hη, hnη⟩)
        · exact Or.inl h
        · exfalso
          have : η = γ := (layer_of_mem_D hnη).symm.trans hl
          subst this
          exact hγℓ hη
  have hmerge := merge hq'm hcℓ ?_ ?_ ?_
  · exact ⟨mergeC S.α q' (S.hc ℓ), hmerge.1, hmerge.2⟩
  · intro γ hγT hγα
    obtain ⟨ξ, hξ, hξℓ, hag⟩ := hagree γ hγα
    have hTq := Layers.T.ext_of_cle hγT hγα (hq'all ξ hξ hξℓ)
    have hc := S.cut_layer_congr' hγα hag
    rw [S.hc_t] at hTq ⊢
    refine ⟨?_, hTq.height, fun t ht ζ hζ => ?_⟩
    · show ((S.h γ).t.cut (S.J ℓ)).parents ⊆ _
      rw [← hc.1]
      exact hTq.parents
    · have ht' : t ∈ ((S.h γ).t.cut (S.J ξ)).parents := by rw [hc.1]; exact ht
      rw [hTq.stem t ht' ζ hζ, hc.2.1]
  · intro ρ' hρ'R hρ'α
    obtain ⟨ξ, hξ, hξℓ, hag⟩ := hagree ρ' hρ'α
    have hc := S.cut_layer_congr' hρ'α hag
    have hR := Layers.R.ext_of_cle hρ'R hρ'α (hq'all ξ hξ hξℓ)
    rw [S.hc_r] at hR ⊢
    rw [← hc.2.2]
    exact hR
  · intro γ hγT hγα c hcq' hcu s hs ξs hN
    have hheight : ∀ ξ : WithTop Th, (S.hc ℓ γ).t.height = (S.hc ξ γ).t.height := fun ξ => by
      rw [S.hc_t, S.hc_t]; rfl
    rw [S.hc_t] at hs
    obtain ⟨hs₀, hsJ⟩ := hs
    by_cases hold : ∃ ξ, S.IsCut ξ ∧ ξ < ℓ ∧ s.In (S.J ξ)
    · obtain ⟨ξ, hξ, hξℓ, hsξ⟩ := hold
      have hsξ' : s ∈ (S.hc ξ γ).t.side := by rw [S.hc_t]; exact ⟨hs₀, hsξ⟩
      exact forcedOne_of_cle hcq' (rule1_of_cle (hq'all ξ hξ hξℓ) hγT hγα hsξ'
        ((newSlots_height_congr (hheight ξ)).1 hN))
    push Not at hold
    have hne' : S.h γ ≠ LDatum.empty := fun he => by rw [he] at hs₀; exact hs₀
    have hγM : γ ∈ S.M.lay := (S.h_supp hne').1
    have hγcut : S.IsCut γ := ⟨hγα.le, hγM⟩
    have hfacts := datum_facts S.h_mem hγα
    obtain ⟨-, hside, -⟩ := S.h_T hγT hγα hγM |>.2
    have hAll : s ∈ S.M.items ∧ Allowed γ s := by
      have := hs₀
      rw [hside] at this
      exact this
    have hFn : s.F.nodes ⊆ Dlt γ := hAll.2.2.2.2.1
    -- the layer is not below `ℓ`
    have hℓγ : ℓ ≤ (γ : WithTop Th) := by
      by_contra hγℓ
      push Not at hγℓ
      obtain ⟨ξ', hξ', hγξ', hξ'ℓ⟩ := hlim γ hγcut hγℓ
      exact hold ξ' hξ' hξ'ℓ ⟨fun i => Or.inr ⟨γ, hγξ', hfacts.1.1 ((hfacts.1.2.2 s hs₀).1 i)⟩,
        fun n hn => Or.inr (Dlt_mono hγξ'.le (hFn hn))⟩
    have hparI : ∀ i, s.par i ∈ S.I := fun i => by
      rcases hsJ.1 i with h | ⟨η, hη, hnη⟩
      · exact h
      · exfalso
        have h1 := layer_of_mem_D hnη
        have h2 := layer_of_mem_D (hfacts.1.1 ((hfacts.1.2.2 s hs₀).1 i))
        have : η = γ := h1.symm.trans h2
        subst this
        exact absurd hη (not_lt.2 hℓγ)
    -- A new side item on old parents at a layer `γ ≥ ℓ` (PROOF.md §5.6).  If `M ∩ ℓ` is not
    -- cofinal in `ℓ`, `skBound` gives an earlier cut of `M` containing the item (contradiction with
    -- `hold`).  Otherwise the witnesses `qQuot [γ, J_ξ ∩ D_{<γ}, F]` (`ξ` the cuts below `ℓ`) are
    -- realized below the completion of `h^ℓ|γ` given by `hS`, their items lie in the `h^ξ`, the
    -- slot tuples avoid them, and a word forcing a tuple into `F` is (after restriction to
    -- `J_ℓ ∩ D_{<γ}`, `forcesP_restrict`) supported by some `J_ξ` (`exists_cut_above`), where
    -- `QuotValid` with the extra word `∅` (`Word.merge_empty'`) gives a contradiction, exactly as in
    -- `step_C`.
    let F := s.F
    have hFM : Obj.ccode F ∈ S.M.carrier :=
      S.item_objs_mem hAll.1 (Or.inl (Or.inl (Or.inr rfl)))
    have hFc : F.Ctbl := hAll.2.2.2.2.2.1
    have hFw : ∀ w ∈ F.words, w.Fin := hAll.2.2.2.2.2.2
    -- the layers of the nodes of `F` lie in `M`
    have hlayM : ∀ n ∈ F.nodes, Obj.lay (n.layer : WithTop Th) ∈ S.M.carrier := by
      intro n hn
      obtain ⟨w, hw, hnw⟩ := Set.mem_iUnion₂.1 hn
      have hwords : ∀ G : CCode, G.Ctbl → G.words.Countable := by
        intro G
        induction G with
        | tree d T =>
          intro h
          exact (Set.Countable.image (show T.Countable from h) Prod.snd).mono
            (by rintro v ⟨σ, hσ⟩; exact ⟨(σ, v), hσ, rfl⟩)
        | dop G e σ τ ih => exact fun h => ih h
        | sec G e y ih =>
          intro h
          exact (ih h.1).union (Set.countable_iUnion fun i =>
            (Set.Countable.image (show (y i).entries.Countable from h.2 i) fun e => e.2.2).mono
              (by rintro v ⟨k, b, hv⟩; exact ⟨(k, b, v), hv, rfl⟩))
      have hsub : ∀ G : CCode, (subObjs G).Countable := by
        intro G
        cases G with
        | tree => exact Set.countable_empty
        | dop => exact Set.countable_singleton _
        | sec G' e y => exact (Set.countable_range _).insert _
      have hco : (ccodeObjs F).Countable := ((hwords F hFc).image _).union (hsub F)
      have hwM : Obj.word w ∈ S.M.carrier :=
        S.M.mem_of_sk (f := skSyntax) (mem_allSk_basic (by simp [basicSk])) (xs := [Obj.ccode F])
          (S.M.mem1 hFM) (by simp only [skSyntax]; exact ctblPart_countable _)
          (by simp only [skSyntax, ctblPart_eq hco]; exact Or.inl ⟨w, hw, rfl⟩)
      have hwc : (wordObjs w).Countable := by
        refine ((Word.supp_finite (hFw w hw)).countable.image _).union ?_
        refine ((hFw w hw).2.countable.biUnion fun rn _ =>
          ((w.fin rn.1 rn.2 : Set Om1).toFinite.countable.image Obj.om)).mono ?_
        rintro o ⟨r, k, ζ, hζ, rfl⟩
        refine Set.mem_iUnion₂.2 ⟨(r, k), ?_, ζ, hζ, rfl⟩
        exact Finset.ne_empty_of_mem hζ
      have hnM : Obj.node n ∈ S.M.carrier :=
        S.M.mem_of_sk (f := skSyntax) (mem_allSk_basic (by simp [basicSk])) (xs := [Obj.word w])
          (S.M.mem1 hwM) (by simp only [skSyntax]; exact ctblPart_countable _)
          (by simp only [skSyntax, ctblPart_eq hwc]; exact Or.inl ⟨n, hnw, rfl⟩)
      exact S.M.mem_of_sk (f := skNode) (mem_allSk_basic (by simp [basicSk])) (xs := [Obj.node n])
        (S.M.mem1 hnM) (by simp only [skNode]; exact (Set.toFinite _).countable)
        (by simp [skNode])
    -- `M ∩ ℓ` is cofinal in `ℓ` (otherwise `skBound` gives an earlier cut containing the item)
    have hcof : ∀ ζ : Th, (ζ : WithTop Th) < ℓ →
        ∃ ξ : Th, ξ ∈ S.M.lay ∧ ζ ≤ ξ ∧ (ξ : WithTop Th) < ℓ := by
      intro ζ hζ
      by_contra hc
      push Not at hc
      have hbd : ∃ ξ : Th, (ξ : WithTop Th) < ℓ ∧
          ∀ n ∈ F.nodes, (n.layer : WithTop Th) < ℓ → n.layer < ξ := by
        refine ⟨ζ, hζ, fun n hn hnℓ => ?_⟩
        by_contra hle
        exact absurd (hc n.layer (hlayM n hn) (not_lt.1 hle)) (not_le.2 hnℓ)
      have hmem : Obj.lay ((Classical.choose hbd : Th) : WithTop Th) ∈ S.M.carrier :=
        S.M.mem_of_sk (f := skBound) (mem_allSk_basic (by simp [basicSk]))
          (xs := [Obj.lay ℓ, Obj.ccode F]) (S.M.mem2 hℓ.2 hFM)
          (by simp only [skBound, dif_pos hbd]; exact Set.countable_singleton _)
          (by simp only [skBound, dif_pos hbd]; exact Set.mem_singleton _)
      obtain ⟨hξℓ, hξF⟩ := Classical.choose_spec hbd
      refine hold _ ⟨hξℓ.le.trans hℓ.1, hmem⟩ hξℓ ⟨fun i => Or.inl (hparI i), fun n hn => ?_⟩
      rcases hsJ.2 hn with hnI | ⟨η, hη, hnη⟩
      · exact Or.inl hnI
      · right
        have hl := layer_of_mem_D hnη
        refine ⟨η, ?_, hnη⟩
        have h1 := hξF n hn (by rw [hl]; exact hη)
        rw [hl] at h1
        exact Th.coe_lt_coe.2 h1
    -- the point codes of the slots
    let x : ℕ → PCode := fun i => tupleCodes (q' γ).t s.par ξs i
    have hxI : ∀ i, (x i).nodes ⊆ S.I ∩ Dlt (γ : WithTop Th) := by
      intro i n hn
      have hf := Layers.tupleCodes_facts hγT (Layers.tLegalFacts hγT (hq'm.2.2 γ hγα)) s.par ξs i
      refine ⟨?_, hf.2.2 hn⟩
      simp only [x, tupleCodes] at hn
      cases hy : (q' γ).t.stem (s.par i) (ξs i) with
      | none =>
        rw [hy] at hn
        simp [PCode.nodes, Layers.PtCode.empty_words] at hn
      | some y =>
        rw [hy] at hn
        have hfq := Layers.tLegalFacts hγT (hq'm.2.2 γ hγα)
        exact S.I_down _ (hparI i) (imageOf_subset_pred _ (hfq.stemNodes _ _ y hy hn))
    have hFJ : F.nodes ⊆ S.J ℓ ∩ Dlt (γ : WithTop Th) := fun n hn => ⟨hsJ.2 hn, hFn hn⟩
    -- density
    refine forcedOne_of_dense ((CLe_congr (agree_Hs γ) _ _).2 hcq').1 fun c₁ hc₁ => ?_
    have hc₁' : Cle γ c₁ c := (CLe_congr (agree_Hs γ) _ _).1 hc₁
    obtain ⟨-, hfwd⟩ := hS γ hγcut hγα
    have hℓres : (S.restrict γ hγcut).hc ℓ = (S.hc ℓ).restrict γ := by
      have := S.restrict_hc γ hγcut ℓ
      rwa [min_eq_left hℓγ, Cond.res_coe] at this
    have hq₁ : Cle γ c₁ (((S.restrict γ hγcut).hc ℓ).map NodeEquiv.refl) := by
      rw [Cond.map_refl, hℓres]
      exact cle_trans hc₁' hcu
    obtain ⟨π, hπ, -, hag, c₂, hc₂, hc₂π⟩ := hfwd ℓ ⟨hℓγ, hℓ.2⟩ hℓγ NodeEquiv.refl PRelab.refl
      (fun _ _ => rfl) c₁ hq₁
    have hctop : (S.restrict γ hγcut).hc γ = S.h.restrict γ := by
      have := (S.restrict γ hγcut).hc_top
      rw [S.restrict_h, Cond.res_coe] at this
      exact this
    rw [hctop] at hc₂π
    -- `π` fixes `J_ℓ ∩ D_{<γ}`
    have hπfix : Fixes π (S.J ℓ ∩ Dlt (γ : WithTop Th)) := by
      rintro n ⟨hn | hn, hnγ⟩
      · exact hag n (Or.inl ⟨hn, hnγ⟩)
      · exact hag n (Or.inr hn)
    have hgle : ∀ i, Cle γ (S.h.restrict γ) (Cond.res (S.g i) γ) := fun i => by
      rw [Cond.res_coe]
      exact cle_restrict hγα.le (S.h_le i)
    have hc₂q : Cle γ c₂ (q'.restrict γ) := cle_trans (cle_trans hc₂ hc₁') hcq'
    -- the witnesses at the cuts below `ℓ`: valid below `c₂`, avoided by the slot tuples
    have hwit : ∀ ξ : WithTop Th, S.IsCut ξ → ξ < ℓ → ∃ W : CCode,
        QuotValid γ (S.J ξ ∩ Dlt (γ : WithTop Th)) F Word.empty W c₂ ∧
          c₂ ∈ forcedOne (Layers.Hs γ) γ (memC γ W x)ᶜ := by
      intro ξ hξ hξℓ
      let J₀ : Set Node := S.J ξ ∩ Dlt (γ : WithTop Th)
      have hJ₀d : DownClosed J₀ := DownClosed.inter (S.J_down ξ) (Dlt_downClosed _)
      have hJmem : Obj.nset (S.J ξ) ∈ S.M.carrier :=
        S.M.mem_of_sk (f := skNSet) (mem_allSk_basic (by simp [basicSk]))
          (xs := [Obj.nset S.I, Obj.lay ξ]) (S.M.mem2 S.I_mem hξ.2) (by simp [skNSet])
          (by simp only [skNSet]; exact Set.mem_insert_of_mem _ rfl)
      have hJ₀M : Obj.nset J₀ ∈ S.M.carrier :=
        S.M.mem_of_sk (f := skNSet) (mem_allSk_basic (by simp [basicSk]))
          (xs := [Obj.nset (S.J ξ), Obj.lay (γ : WithTop Th)]) (S.M.mem2 hJmem hγcut.2)
          (by simp [skNSet]) (by simp only [skNSet]; exact Set.mem_insert _ _)
      have hd : (qQuot [Obj.lay (γ : WithTop Th), Obj.nset J₀, Obj.ccode F]).Dense :=
        quotQ_dense hγT hJ₀d Set.inter_subset_right hFc hFw hFn
      obtain ⟨i, W, hWM, hgood⟩ := S.good.meets qQuot (S.kinds (Or.inr rfl)) _
        (S.M.mem3 hγM hJ₀M hFM) hγα.le hd
      have hgood' : Cond.res (S.g i) γ ∈ Cs γ ∧ ∀ a ∈ extraWords F J₀,
          CodeOK (W a) J₀ F.dim ∧ QuotValid γ J₀ F a (W a) (Cond.res (S.g i) γ) := hgood
      have hemp : Word.empty ∈ extraWords F J₀ :=
        ⟨Layers.Word.empty_fin, by rw [Layers.Word.empty_supp]; exact Set.empty_subset _,
          fun _ _ => rfl⟩
      obtain ⟨hok, hval⟩ := hgood'.2 _ hemp
      refine ⟨W Word.empty, ?_, ?_⟩
      · have hJ₀ℓ : J₀ ⊆ S.J ℓ ∩ Dlt (γ : WithTop Th) :=
          Set.inter_subset_inter_left _ (S.J_mono hξℓ.le)
        exact (hval.relab hπ (hπfix.mono (Set.union_subset hJ₀ℓ hFJ))
          (by rw [Layers.Word.empty_supp]; exact Set.empty_subset _)
          (fun n hn => Or.inl (hok.1 hn))).mono (cle_trans hc₂π ((relab_cle hπ).2 (hgle i)))
      · have hWaM : Obj.ccode (W Word.empty) ∈ S.M.carrier := hWM ⟨Word.empty, hemp, rfl⟩
        have hitM : (⟨s.d, s.par, W Word.empty⟩ : SideItem) ∈ S.M.items :=
          S.M.mem_of_sk (f := skItemMk) (mem_allSk_basic (by simp [basicSk]))
            (xs := [Obj.item s, Obj.ccode (W Word.empty)]) (S.M.mem2 hAll.1 hWaM)
            (by simp [skItemMk]) (by simp [skItemMk])
        have hit : (⟨s.d, s.par, W Word.empty⟩ : SideItem) ∈ (S.hc ξ γ).t.side := by
          rw [S.hc_t]
          refine ⟨?_, fun j => Or.inl (hparI j), fun n hn => (hok.1 hn).1⟩
          rw [hside]
          refine ⟨hitM, hAll.2.1, hAll.2.2.1, ?_, (hok.1).trans Set.inter_subset_right, hok.2.2.1,
            hok.2.2.2⟩
          show (W Word.empty).dim = s.d
          rw [hok.2.1]
          exact hAll.2.2.2.1
        have hNξ : NewSlots (q' γ).t (S.hc ξ γ).t s.d s.par ξs :=
          (newSlots_height_congr (hheight ξ)).1 hN
        exact forcedOne_of_cle hc₂q (rule1_of_cle (hq'all ξ hξ hξℓ) hγT hγα hit hNξ)
    refine ⟨c₂, (CLe_congr (agree_Hs γ) _ _).2 hc₂, ?_⟩
    -- no extension forces the tuple into `F`
    have hc₂H : c₂ ∈ Cset (Layers.Hs γ) γ := (mem_Cset_congr (agree_Hs γ)).2 hc₂.1
    refine ⟨Layers.mem_PSet_empty hc₂H, ?_⟩
    rw [forces_compl]
    intro y hy hyF
    have hJℓd : DownClosed (S.J ℓ ∩ Dlt (γ : WithTop Th)) :=
      DownClosed.inter (S.J_down ℓ) (Dlt_downClosed _)
    have hres := forcesP_restrict (F := F) (x := x) hJℓd Set.inter_subset_right hFJ
      (fun i => (hxI i).trans (Set.inter_subset_inter_left _ (S.I_subset_J ℓ))) ⟨y.mem, hyF⟩
    let w := y.val.2
    let c₃ := y.val.1
    let b := w.restrict (S.J ℓ ∩ Dlt (γ : WithTop Th))
    have hc₃ : Cle γ c₃ c₂ := (CLe_congr (agree_Hs γ) _ _).1 ⟨y.mem.1, hc₂H, hy.1⟩
    have hbfin : b.Fin := Layers.Word.restrict_fin y.mem.2.1 _
    have hbJ : b.supp ⊆ S.J ℓ ∩ Dlt (γ : WithTop Th) :=
      (Layers.Word.supp_restrict w _).trans Set.inter_subset_right
    -- a cut below `ℓ` above the layers of `b` outside `I`
    obtain ⟨ξ, hξ, hξℓ, hbξ⟩ : ∃ ξ, S.IsCut ξ ∧ ξ < ℓ ∧
        ∀ a ∈ (fun n : Node => n.layer) '' (b.supp \ S.I), (a : WithTop Th) < ξ := by
      refine S.exists_cut_above (A := (fun n : Node => n.layer) '' (b.supp \ S.I)) hℓ hlim
        ⟨ν, hν, hνℓ⟩ hcof (((Word.supp_finite hbfin).subset
          (fun n (hn : n ∈ b.supp \ S.I) => hn.1)).image _) ?_
      rintro a ⟨n, ⟨hn, hnI⟩, rfl⟩
      show (n.layer : WithTop Th) < ℓ
      rcases (hbJ hn).1 with h | ⟨η, hη, hnη⟩
      · exact absurd h hnI
      · rw [layer_of_mem_D hnη]
        exact hη
    have hbJξ : b.supp ⊆ S.J ξ ∩ Dlt (γ : WithTop Th) := by
      intro n hn
      refine ⟨?_, (hbJ hn).2⟩
      by_cases hnI : n ∈ S.I
      · exact Or.inl hnI
      · rcases (hbJ hn).1 with h | ⟨η, -, hnη⟩
        · exact absurd h hnI
        · right
          have hl := layer_of_mem_D hnη
          refine ⟨η, ?_, hnη⟩
          have := hbξ n.layer ⟨n, ⟨hn, hnI⟩, rfl⟩
          rwa [hl] at this
    obtain ⟨W, hvalid, havoid⟩ := hwit ξ hξ hξℓ
    obtain ⟨hb, hbF⟩ := hres
    have hv := hvalid c₃ hc₃ b hbJξ x
      (fun i => (hxI i).trans (Set.inter_subset_inter_left _ (S.I_subset_J ξ))) hb
      (by rw [Word.merge_empty']; exact ⟨hb, hbF⟩)
    obtain ⟨hb', hbW⟩ := hv
    obtain ⟨h0, h0f⟩ := havoid
    have hle : (⟨(c₃, b), hb'⟩ : PG (Layers.Hs γ) γ) ≤ ⟨(c₂, Word.empty), h0⟩ :=
      ⟨hy.1, Word.le_empty _⟩
    exact (h0f _ hle) hbW

end Setting

end Sec5

end

end OCA
