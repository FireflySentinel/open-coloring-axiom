import OCA.Sec6.Assemble
import OCA.Sec5.Lemma6

/-!
# PROOF.md §6, the step of (15) at the `R` layers

「在 `R` 层 `β`，使用引理 6 已证明的全长补全，从 `h^β` 得到一份固定 `J_β` 的参照 `u h ∈ H_α`。对每个 `M` 中由
`J_{β+1}` 支持的一元颜色码 `F`，取 `B = S[J_β]`，令 `L` 为该码所用的新节点，按 `u(L)` 取参照团积。引理 4 的每个
自由低槽根所给的配对颜色码都在 `M` 中且由 `J_β` 支持，因而 `x` 被 `1_B` 迫使避开它们。现在只需要这个 `x`，直接用
(8) 并在 `B` 之前取可数界，得到可数个自由禁位，均在 `η` 以上或等于 `η`。对这些 `F` 取并。在引理 6 加强断言给出
的各 `U_t` 上，再与本次参照的相应尾部取交，并除去这些禁位。……两次全长补全所给的命中反链相同，正如 §5.5，故 (10)
与禁位的选择说明新切口迫使 `x` 避开全部相应颜色。」

After pulling back, `h` itself is realized, so the reference is the identity (the new nodes listed by
`h` at the height `η` copy their old brothers from `η` on, by the order of the `R` layers).

* `succ15_R`: Lemma 4 for every relevant code (`OCA.Sec6.RK.lemma4R`), Lemma 6 at the layer `β`
  with the identity as reference and these forbidden positions (`OCA.Sec5.Setting.lemma6_R`), the
  completion (`lemma6_keep`) and the transfer (`OCA.Sec6.transferR`);
* `stepR_of`: the step of (15).
-/

namespace OCA

open Classical Transport

noncomputable section

namespace Sec6

open Sec5

attribute [local instance] wordOrderTop

variable {𝒬 : Set QFam}

theorem h_le_hc (S : Setting 𝒬) {β : WithTop Th} (hβ : S.IsCut β) : Cle S.α S.h (S.hc β) := by
  have := S.lemma6_mono hβ ⟨le_rfl, S.α_mem⟩ hβ.1
  rwa [S.hc_top] at this

theorem New_sub_J_succ (S : Setting 𝒬) (β : Th) : S.New β ⊆ S.J (β.succ : WithTop Th) :=
  fun _ hr => Or.inr (D_subset_Dlt_succ β hr.2.1)

theorem forcesC_cast {α' : WithTop Th} {γ : Th} (h : α' = (γ : WithTop Th)) {p : Cond}
    (Φ : ∀ α : WithTop Th, RO (C α)) (hp : p ∈ Cs γ) (hf : ForcesC α' p (Φ α')) :
    (⟨p, hp⟩ : C γ) ⊩ Φ γ := by
  subst h
  obtain ⟨_, hf⟩ := hf
  exact hf

theorem cle_cast {α' : WithTop Th} {γ : Th} (h : α' = (γ : WithTop Th)) {p q : Cond}
    (hpq : Cle α' p q) : Cle (γ : WithTop Th) p q := by
  subst h
  exact hpq

theorem isRNode_of_D {β : Th} (hβR : β.IsR) {r : Node} (hr : r ∈ D β) : r.IsRNode := by
  obtain ⟨_, _, _, _, rfl, -⟩ := Layers.mem_D_R hβR hr
  trivial

section Setting

variable (S : Setting 𝒬) {γ : Th}

theorem goodF (hα : S.α = γ) {β : Th} (hβR : β.IsR) (hβ : S.IsCut β)
    (hβα : (β : WithTop Th) < S.α) {F : CCode} (hu : Unary F)
    (hJ : (cleanR F).nodes ⊆ S.J (β.succ : WithTop Th)) :
    RK.Good γ β (S.J β) S.I (cleanR F) where
  hβR := hβR
  hβγ := Th.coe_lt_coe.1 (hα ▸ hβα)
  hDJ := Set.subset_union_right
  hJγ := Setting.J_sub_Dlt S hα hβ
  hJd := S.J_down β
  hIJ := S.I_subset_J β
  hG := fun n hn => by
    rcases hJ hn with hI | hD
    · exact Or.inl (Or.inl hI)
    · rcases mem_Dlt_succ hD with h1 | h1
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h1
  hGc := cleanR_ctbl hu.2.1
  hGw := cleanR_words_fin hu.2.2

theorem good2_of {β : Th} {J I : Set Node} {G : CCode} (hg : RK.Good γ β J I G) : Good2 γ J G := by
  have h1 := RK.hJL hg
  have h2 := RK.hJLd hg
  rw [Set.image_id] at h1 h2
  exact ⟨h1, h2⟩

theorem nw_new {β : Th} (hβR : β.IsR) {F : CCode} (hF : F ∈ S.M.codes) (hu : Unary F)
    (hJ : (cleanR F).nodes ⊆ S.J (β.succ : WithTop Th)) {r : Node}
    (hr : r ∈ RK.nw (S.J β) (cleanR F)) : r ∈ S.New β := by
  have hrM : r ∈ S.M.nod := node_mem_of_code' S.M hF hu.2.1 hu.2.2 (cleanR_nodes F hr.1)
  have hrJ : r ∉ S.J β := hr.2
  refine ⟨hrM, ?_, fun hI => hrJ (S.I_subset_J β hI)⟩
  rcases hJ hr.1 with hI | hD
  · exact (hrJ (S.I_subset_J β hI)).elim
  · rcases mem_Dlt_succ hD with h1 | h1
    · exact (hrJ (Or.inr h1)).elim
    · exact h1

theorem free_of_freeN {β : Th} (hβR : β.IsR) {r : Node} (hr : r ∈ S.New β)
    (hfree : ¬ RK.HasBro S.I r) : r ∈ S.Free β := by
  refine ⟨hr, fun ⟨r', _, hr'I, hr'D, hpar⟩ => hfree ⟨r', hr'I, isRNode_of_D hβR hr'D, hpar, ?_⟩⟩
  rw [layer_of_mem_D hr'D, layer_of_mem_D hr.2.1]

/-- The point avoids the colors (9) of Lemma 4 with roots below `η`: their codes lie in `M` and are
supported by `J_β`. -/
theorem hav_gamma (hQG : qGamS ∈ 𝒬) (hα : S.α = γ) (h2 : CCCin (γ : WithTop Th) (γ : WithTop Th))
    {x : PCode} (hxI : x.nodes ⊆ S.I) {β : Th} (hβ : S.IsCut β) {F : CCode}
    (hFM : F ∈ S.M.codes) (hu : Unary F) (hg : RK.Good γ β (S.J β) S.I (cleanR F)) {c : C γ}
    (hch : Cle S.α c.val S.h) (hav : Setting.Avoid S γ x β NodeEquiv.refl c.val) :
    ∀ p, Sec4.LowRoot (RK.freeN S.I (S.J β) (cleanR F)) S.η p → ∀ j,
      ∀ y : Sec4.PB γ (S.J β), (Sec4.repB γ (S.J β)).c y ≤ c →
        ¬ y ⊩ Sec4.memB (cleanR F).dim (RK.Gam hg p j) (RK.xB γ (S.J β) (fun _ => x)) := by
  intro p hp j y hyc hy
  have hfin : ((fun τ : Node × ℕ × Om1 => τ.2.2) '' p.trip).Finite :=
    (Sec4.KC.Fin.trip_finite hp.1).image _
  obtain ⟨ζ, hζT, hζmax⟩ := Set.exists_max_image
    (insert Om1.zero ((fun τ : Node × ℕ × Om1 => τ.2.2) '' p.trip)) id (hfin.insert _)
    ⟨_, Set.mem_insert _ _⟩
  have hζM : ζ ∈ S.M.om := by
    rcases hζT with rfl | ⟨τ, hτ, rfl⟩
    · exact S.zero_mem_om
    · rw [S.om_eq']
      exact hp.2.2 τ hτ
  have hlow : LowLe (RK.freeN S.I (S.J β) (cleanR F)) ζ p :=
    ⟨hp.1, hp.2.1, fun τ hτ => hζmax _ (Set.mem_insert_of_mem _ ⟨τ, hτ, rfl⟩)⟩
  obtain ⟨W, hW⟩ := gam_witness S hQG hα h2 hβ.2 (Setting.J_mem' S hβ) S.I_mem hFM hζM hg
  obtain ⟨hWM, hWp⟩ := hW p hlow j
  obtain ⟨hWd, hWc, hWw, hWJ, hWmem⟩ := hWp c.val hch
  have hxJ : x.nodes ⊆ S.J β := hxI.trans (S.I_subset_J β)
  have hmem := hWmem y (cle_of_le' hyc) (fun _ => x) (fun _ => hxJ) hy
  have hun : Unary (W p j) := ⟨by rw [hWd, cleanR_dim]; exact hu.1, hWc, hWw⟩
  have hA := hav (W p j) hWM hun ((cleanR_nodes (W p j)).trans hWJ)
  rw [CCode.map_refl] at hA
  obtain ⟨hps, hforce⟩ := avoidC_cleanR.1 hA
  have hle : y.val ≤ (⟨(c.val, Word.empty), hps⟩ : PG spec γ) := ⟨hyc, Setting.word_le_empty _⟩
  exact hmem.not_compl (hforce.mono hle)

end Setting

/-- **The step of (15) at an `R` layer** (PROOF.md §6).
* 「使用引理 6 已证明的全长补全，从 `h^β` 得到一份固定 `J_β` 的参照 `u h ∈ H_α`」: after pulling back,
  `q ≤ h`, so the reference is the identity (its new nodes copy `h` below `η` and the old brothers
  from `η` on, since `h` lists them at the height `η`).
* 「引理 4 的每个自由低槽根所给的配对颜色码都在 `M` 中且由 `J_β` 支持，因而 `x` 被 `1_B` 迫使避开它们。……直接用
  (8) 并在 `B` 之前取可数界，得到可数个自由禁位……对这些 `F` 取并」: `hav_gamma` and `RK.lemma4R`, for the
  countably many relevant codes one after the other.
* 「在引理 6 加强断言给出的各 `U_t` 上，再与本次参照的相应尾部取交，并除去这些禁位。……选相应的新节点像，由加强
  断言实现新切口」: `OCA.Sec5.Setting.lemma6_R` with the identity as reference and these forbidden
  positions.
* 「再由引理 6 保持新切口补全一次。两次全长补全所给的命中反链相同，正如 §5.5，故 (10) 与禁位的选择说明新切口
  迫使 `x` 避开全部相应颜色」: `lemma6_keep` and `transferR` (Lemma 5 with the hitting antichains
  given by the same concrete pairs). -/
theorem succ15_R (S : Setting 𝒬) {γ : Th} (hα : S.α = γ)
    (h2 : CCCin (γ : WithTop Th) (γ : WithTop Th)) {x : PCode} (hxI : x.nodes ⊆ S.I) {β : Th}
    (hβR : β.IsR) (hβ : S.IsCut β) (hβα : (β : WithTop Th) < S.α) :
    Setting.Succ15At S γ x β := by
  intro q hq hav
  have hQA : qAntiS ∈ 𝒬 := S.kinds qAntiS_mem_kinds5
  have hQG : qGamS ∈ 𝒬 := S.kinds qGamS_mem_kinds5
  have hS : (Sec4.LS γ).ICCC := h2
  have hβM : β ∈ S.M.lay := hβ.2
  have hxJ : x.nodes ⊆ S.J β := hxI.trans (S.I_subset_J β)
  -- the relevant codes
  let 𝓕 : Set CCode :=
    {F | F ∈ S.M.codes ∧ Unary F ∧ (cleanR F).nodes ⊆ S.J (β.succ : WithTop Th)}
  have h𝓕c : 𝓕.Countable :=
    (S.M.countable.preimage fun _ _ h => Obj.ccode.inj h).mono fun F hF => hF.1
  haveI : Nonempty CCode := ⟨ColorCode.tree ∅ ∅⟩
  obtain ⟨e, he⟩ := Set.countable_iff_exists_subset_range.1 h𝓕c
  have hgood : ∀ F ∈ 𝓕, RK.Good γ β (S.J β) S.I (cleanR F) :=
    fun F hF => goodF S hα hβR hβ hβα hF.2.1 hF.2.2
  have hqγ : q ∈ Cs γ := by rw [← hα]; exact hq.fst
  have hcl : ∀ c : C γ, c ≤ ⟨q, hqγ⟩ → Cle S.α c.val q := fun c hc => by
    rw [hα]; exact cle_of_le' hc
  -- Lemma 4 for every relevant code, in turn
  let PE : ℕ → C γ → Set (Node × Om1) → Prop := fun n c E =>
    ∀ hF : e n ∈ 𝓕, E.Countable ∧ (∀ z ∈ E, S.η ≤ z.2) ∧ ∀ a : Sec4.KC,
      (∀ τ ∈ (a.restrict (RK.freeN S.I (S.J β) (cleanR (e n)))).trip, (τ.1.par, τ.2.2) ∉ E) →
      ∀ y : Sec4.PB γ (S.J β), (Sec4.repB γ (S.J β)).c y ≤ c →
        y ⊩ ((RK.K (hgood _ hF)).inK a ⊓ Sec4.inPa (RK.K (hgood _ hF)) (cleanR (e n)).dim
          (RK.Mbox (hgood _ hF)) a (RK.xB γ (S.J β) (fun _ => x)))ᶜ
  obtain ⟨qE, hqE, hallE⟩ := countably_closed_meet (countablyClosed_C γ) ⟨q, hqγ⟩
    (fun n => {c : C γ | ∃ E, PE n c E})
    (fun n c hc => by
      by_cases hF : e n ∈ 𝓕
      · obtain ⟨c', hc', E, hEc, hEη, hE⟩ := RK.lemma4R (hgood _ hF) hS S.η (fun _ => x) c
          (hav_gamma S hQG hα h2 hxI hβ hF.1 hF.2.1 (hgood _ hF) (CLe.trans (hcl c hc) hq)
            (hav.mono hα (hcl c hc)))
        exact ⟨c', hc', E, fun _ => ⟨hEc, hEη, hE⟩⟩
      · exact ⟨c, le_rfl, ∅, fun h => (hF h).elim⟩)
    (fun n c c' hc' hD => by
      obtain ⟨E, hE⟩ := hD
      refine ⟨E, fun hF => ?_⟩
      obtain ⟨h1, h2', h3⟩ := hE hF
      exact ⟨h1, h2', fun a ha y hy => h3 a ha y (hy.trans hc')⟩)
  choose En hEn using hallE
  let Etot : Set (Node × Om1) := ⋃ n, {z | e n ∈ 𝓕 ∧ z ∈ En n}
  have hEtc : Etot.Countable := Set.countable_iUnion fun n => by
    by_cases hF : e n ∈ 𝓕
    · exact ((hEn n hF).1).mono fun z hz => hz.2
    · exact Set.countable_empty.mono fun z hz => (hF hz.1).elim
  have hEtη : ∀ z ∈ Etot, S.η ≤ z.2 := by
    intro z hz
    obtain ⟨n, hn, hz⟩ := Set.mem_iUnion.1 hz
    exact (hEn n hn).2.1 z hz
  -- Lemma 6 at the layer `β`, the identity as reference
  have hqE : Cle S.α qE.val q := hcl qE hqE
  have hqEh : Cle S.α qE.val S.h := CLe.trans hqE hq
  obtain ⟨ρ, hρ, hρJ, r, hrq, hru, hρn, hsubV, hEr⟩ := S.lemma6_R hβR hβ hβα
    (CLe.trans hqEh (h_le_hc S hβ)) (fun n => {n})
    (fun n _ => ⟨Set.countable_singleton n, fun v hv => ⟨NodeEquiv.refl, PRelab.refl,
      fun _ _ => rfl, by rw [hv]; rfl,
      by rw [RData.map_refl]; exact Layers.R.ext_of_cle hβR hβα hqEh⟩⟩) Etot hEtc hEtη
  -- the completion
  obtain ⟨π, hπR, -, hag, rf, hrf, hrfh⟩ := S.lemma6_keep (S.succ_cut hβ hβα) hρ
    (fun n hn => hρJ n (S.I_subset_J β hn)) hru
  have hπJ : Fixes π (S.J β) := fun n hn => by
    rw [hag n (S.J_mono (Th.coe_le_coe.2 (Th.lt_succ β).le) hn)]
    exact hρJ n hn
  have hrfr : Cle S.α rf r := hrf
  have hrfq : Cle S.α rf q := CLe.trans hrfr (CLe.trans hrq hqE)
  have hrfh' : Cle S.α rf S.h := CLe.trans hrfq hq
  have hrfm : rf ∈ Cs S.α := hrfr.fst
  have hrγ : rf ∈ Cs γ := by rw [← hα]; exact hrfm
  have hrqE' : (⟨rf, hrγ⟩ : C γ) ≤ qE := by
    obtain ⟨_, _, hle⟩ := cle_cast hα (CLe.trans hrfr hrq)
    exact hle
  refine ⟨π, hπR, hπJ, rf, hrfq, hrfh, ?_⟩
  intro F hF hu hJF
  have hF𝓕 : F ∈ 𝓕 := ⟨hF, hu, hJF⟩
  obtain ⟨n, rfl⟩ := he hF𝓕
  have hg := hgood _ hF𝓕
  obtain ⟨𝒜, g, hhg, hV⟩ := anti_witness S hQA hα h2 (Setting.J_mem' S hβ) hF (good2_of hg)
  have hrgγ : Cle (γ : WithTop Th) rf g := cle_cast hα (CLe.trans hrfh' hhg)
  have hrgπ : Cle (γ : WithTop Th) rf (g.map π) :=
    cle_cast hα (CLe.trans hrfh ((relab_cle hπR).2 hhg))
  have hρpar : ∀ r' ∈ S.New β, (ρ.toEquiv r').par = r'.par := fun r' hr' => by
    have h1 : r'.par ∈ Dlt (β : WithTop Th) :=
      ⟨Th.pred β, Th.coe_lt_coe.2 (Layers.ThL.pred_lt hβR), Layers.par_mem_D hβR hr'.2.1⟩
    rw [hρ.shape.par, hρJ _ (Or.inr h1)]
  have hρD : ∀ r' ∈ S.New β, ρ.toEquiv r' ∈ D β := fun r' hr' =>
    (hρ.mem_D_iff (WithTop.coe_lt_top β) r').2 hr'.2.1
  -- `A_{π r} ⊆ A_r` for the new nodes of the code
  have hsub : ∀ r' ∈ RK.nw (S.J β) (cleanR (e n)), ∀ ξ, (⟨rf, hrγ⟩ : C γ) ⊩
      (AName (γ : WithTop Th) (π.toEquiv r') ξ ⇨ AName (γ : WithTop Th) r' ξ) := by
    intro r' hr' ξ
    have hnew := nw_new S hβR hF hu hJF hr'
    have hπρ : π.toEquiv r' = ρ.toEquiv r' := hag r' (New_sub_J_succ S β hnew)
    refine forcesC_cast hα (fun α => AName α (π.toEquiv r') ξ ⇨ AName α r' ξ) hrγ ⟨hrfm, ?_⟩
    show (⟨rf, hrfm⟩ : C S.α) ⊩ (AName S.α (π.toEquiv r') ξ ⇨ AName S.α r' ξ)
    rw [hπρ]
    exact forces_AName_imp_of_str hβR hβα hrfr hrfm (layer_of_mem_D (hρD r' hnew))
      (layer_of_mem_D hnew.2.1) (hρn r' hnew) (hsubV r' hnew r' rfl).1 (hρpar r' hnew)
      (hsubV r' hnew r' rfl).2 ξ
  -- the free retention sets avoid the forbidden positions
  have hfreeE : ∀ r' ∈ RK.freeN S.I (S.J β) (cleanR (e n)), ∀ ξ, (r'.par, ξ) ∈ Etot →
      (⟨rf, hrγ⟩ : C γ) ⊩ (AName (γ : WithTop Th) (π.toEquiv r') ξ)ᶜ := by
    intro r' hr' ξ hE
    have hnew := nw_new S hβR hF hu hJF hr'.1
    have hfree := free_of_freeN S hβR hnew hr'.2
    have hπρ : π.toEquiv r' = ρ.toEquiv r' := hag r' (New_sub_J_succ S β hnew)
    refine forcesC_cast hα (fun α => (AName α (π.toEquiv r') ξ)ᶜ) hrγ ⟨hrfm, ?_⟩
    show (⟨rf, hrfm⟩ : C S.α) ⊩ (AName S.α (π.toEquiv r') ξ)ᶜ
    rw [hπρ]
    obtain ⟨hξH, hfalse⟩ := hEr r' hnew hfree.2 ξ hE
    exact forces_AName_compl_of_str hβR hβα hrfr hrfm (layer_of_mem_D (hρD r' hnew))
      (hρn r' hnew) hξH hfalse
  -- Lemma 4 for this code
  have hE4 : ∀ a : Sec4.KC,
      (∀ τ ∈ (a.restrict (RK.freeN S.I (S.J β) (cleanR (e n)))).trip, (τ.1.par, τ.2.2) ∉ Etot) →
      ∀ y : Sec4.PB γ (S.J β), (Sec4.repB γ (S.J β)).c y ≤ ⟨rf, hrγ⟩ →
        y ⊩ ((RK.K hg).inK a ⊓ Sec4.inPa (RK.K hg) (cleanR (e n)).dim (RK.Mbox hg) a
          (RK.xB γ (S.J β) (fun _ => x)))ᶜ := by
    intro a ha y hy
    exact (hEn n hF𝓕).2.2 a (fun τ hτ hτE => ha τ hτ (Set.mem_iUnion.2 ⟨n, hF𝓕, hτE⟩)) y
      (hy.trans hrqE')
  exact transferR hg (fun _ => hxJ) hπR hπJ hrγ (fun σ => (hV σ).mono hrgγ)
    (fun σ => ((hV σ).map hπR).mono hrgπ) hE4 hsub hfreeE

/-- The step of (15) at the `R` layers. -/
theorem stepR_of {γ : Th} {I : Set Node} (h2 : CCCin (γ : WithTop Th) (γ : WithTop Th)) :
    StepRAt 𝒬 γ I := by
  intro S hα hI x hx β hβR hβ hβα
  exact succ15_R S hα h2 (by rw [hI]; exact hx) hβR hβ hβα

end Sec6

end

end OCA
