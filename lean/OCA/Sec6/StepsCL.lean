import OCA.Sec6.Quest
import OCA.Sec6.Main
import OCA.Sec6.StepsEasy

/-!
# PROOF.md §6, the steps of (15) at the Cohen layer and at the limit cuts

「Cohen 层与极限切口分别按 §5.2 和 §5.6 对点 `x` 应用 (2)。具体说，……每个 Cohen 条件或前面各共尾切口的
商最大条件给出的颜色码，都由证明准备选在 `M` 中，并只用先前节点。由先前的 (15) 即得回避。不可数共尾性时
码已经出现在较早切口。」

Both steps are done for the identity realization (`h ∈ H_α`, after pulling back).

* Cohen layer: if `c` forces `x ∈ F` (`F` supported by `I ∪ D(0)`), cut the word of `c` to
  `I` and its finite Cohen part `a` outside `I`; the `I`-code of `P_a(F)` (in `M`, `qQuotS`) is
  forced to contain `x` by the cut condition, but `x` avoids it by (15) at the cut `0`.
* Limit cuts: if `F` is supported by an earlier `J_ξ`, (15) at `ξ` applies.  Otherwise the
  layers of `F` are cofinal in `ℓ` (else `skBound` puts a bound into `M`), so the word of a
  condition forcing `x ∈ F` (cut to `J_ℓ`) is supported by some `J_ξ'`, `ξ' < ℓ` a cut; the
  `J_ξ'`-code of `P_1(F)` (in `M`) is forced to contain `x`, but `x` avoids it by (15) at `ξ'`.
-/

namespace OCA

open Classical

noncomputable section

namespace Sec6

open Sec5

namespace Setting

variable {𝒬 : Set QFam} {S : Sec5.Setting 𝒬} {γ : Th} {x : PCode}

theorem J_mem' (S : Sec5.Setting 𝒬) {ξ : WithTop Th} (hξ : S.IsCut ξ) :
    Obj.nset (S.J ξ) ∈ S.M.carrier :=
  S.M.mem_of_sk (f := skNSet) (mem_allSk_basic (by simp [basicSk]))
    (xs := [Obj.nset S.I, Obj.lay ξ]) (S.M.mem2 S.I_mem hξ.2) (by simp [skNSet])
    (by simp [skNSet, Sec5.Setting.J])

theorem J_sub_Dlt (S : Sec5.Setting 𝒬) (hα : S.α = γ) {ξ : WithTop Th} (hξ : S.IsCut ξ) :
    S.J ξ ⊆ Dlt γ := by
  rw [← hα]
  exact Set.union_subset S.I_sub (Dlt_mono hξ.1)

theorem I_sub_Dlt (S : Sec5.Setting 𝒬) (hα : S.α = γ) : S.I ⊆ Dlt γ := by
  rw [← hα]
  exact S.I_sub

theorem word_le_empty (w : Word) : w ≤ Word.empty :=
  Word.le_def.2 ⟨fun _ => List.nil_prefix, fun _ _ => Finset.empty_subset _⟩

/-- The limit step of (15). -/
theorem lim15 (hQ : qQuotS ∈ 𝒬) (hα : S.α = γ) (h2 : CCCin (γ : WithTop Th) (γ : WithTop Th))
    (hxI : x.nodes ⊆ S.I) {ℓ : WithTop Th} (hℓ : S.IsCut ℓ) (hlim : S.IsLimCut ℓ) :
    Lim15At S γ x ℓ := by
  rintro ⟨ξ₀, hξ₀, hξ₀ℓ⟩ q hq hav F hF hu hJ
  rw [CCode.map_refl]
  obtain ⟨⟨i₀, hdim⟩, hFc, hFw⟩ := hu
  have hγ : Th.zero < γ := by
    have h1 : ξ₀ < (γ : WithTop Th) := by rw [← hα]; exact hξ₀ℓ.trans_le hℓ.1
    obtain ⟨z, rfl⟩ : ∃ z : Th, (z : WithTop Th) = ξ₀ := WithTop.ne_top_iff_exists.1 h1.ne_top
    exact lt_of_le_of_lt (Th.zero_le z) (WithTop.coe_lt_coe.1 h1)
  by_cases hA : ∃ ξ, S.IsCut ξ ∧ ξ < ℓ ∧ (cleanR F).nodes ⊆ S.J ξ
  · obtain ⟨ξ, hξ, hξℓ, hFξ⟩ := hA
    have := hav ξ hξ hξℓ F hF ⟨⟨i₀, hdim⟩, hFc, hFw⟩ hFξ
    rwa [CCode.map_refl] at this
  -- the layers of `F` are cofinal in `ℓ`
  have hcof : ∀ θ : Th, (θ : WithTop Th) < ℓ →
      ∃ lm, S.IsCut lm ∧ (θ : WithTop Th) ≤ lm ∧ lm < ℓ := by
    intro θ hθ
    by_contra hc
    push Not at hc
    have hbd : ∃ ξ : Th, (ξ : WithTop Th) < ℓ ∧
        ∀ n ∈ F.nodes, (n.layer : WithTop Th) < ℓ → n.layer < ξ := by
      refine ⟨θ, hθ, fun n hn hnℓ => ?_⟩
      have hcut : S.IsCut (n.layer : WithTop Th) :=
        ⟨hnℓ.le.trans hℓ.1, layer_mem_of_code S.M hF hFc hFw hn⟩
      by_contra hle
      exact absurd (hc _ hcut (WithTop.coe_le_coe.2 (not_lt.1 hle))) (not_le.2 hnℓ)
    have hmem : Obj.lay ((Classical.choose hbd : Th) : WithTop Th) ∈ S.M.carrier :=
      S.M.mem_of_sk (f := skBound) (mem_allSk_basic (by simp [basicSk]))
        (xs := [Obj.lay ℓ, Obj.ccode F]) (S.M.mem2 hℓ.2 hF)
        (by simp only [skBound, dif_pos hbd]; exact Set.countable_singleton _)
        (by simp only [skBound, dif_pos hbd]; exact Set.mem_singleton _)
    obtain ⟨hξℓ, hξF⟩ := Classical.choose_spec hbd
    refine hA ⟨_, ⟨hξℓ.le.trans hℓ.1, hmem⟩, hξℓ, fun n hn => ?_⟩
    rcases hJ hn with hnI | hnD
    · exact Or.inl hnI
    · obtain ⟨hl, hD⟩ := mem_Dlt_iff.1 hnD
      exact Or.inr (mem_Dlt_iff.2 ⟨WithTop.coe_lt_coe.2 (hξF n (cleanR_nodes F hn) hl), hD⟩)
  have hqmem : q ∈ Cs γ := by rw [← hα]; exact hq.1
  have h0 := Layers.mem_PSet_empty (H := spec) hqmem
  refine ⟨h0, forces_compl.2 fun c hc hcF => ?_⟩
  have hKd := S.J_down ℓ
  have hxJ : ∀ _ : ℕ, x.nodes ⊆ S.J ℓ := fun _ => hxI.trans (S.I_subset_J ℓ)
  have hc1 : (piB hKd c).val ⊩ (memF wordAtom (cleanR F) (fun _ => codeBits x)).val := by
    refine (forces_memF_iff_B (x := fun _ => x) hKd hJ hxJ _).2 ?_
    rw [piB_of_mem]
    exact (forces_memF_iff_B (x := fun _ => x) hKd hJ hxJ c).1 hcF
  set c₁ := (piB hKd c).val with hc₁
  have hb : c₁.val.2.supp ⊆ S.J ℓ := (piB hKd c).prop
  -- a cut above the layers of the word of `c₁`
  have hfin : (c₁.val.2.supp \ S.I).Finite := (word_supp_finite c₁.mem.2.1).diff
  obtain ⟨ξ', hξ', hξ'ℓ, hbξ'⟩ : ∃ ξ', S.IsCut ξ' ∧ ξ' < ℓ ∧
      ∀ n ∈ c₁.val.2.supp \ S.I, (n.layer : WithTop Th) < ξ' := by
    by_cases hne : (c₁.val.2.supp \ S.I).Nonempty
    · obtain ⟨n₀, hn₀, hmax⟩ := Finset.exists_max_image hfin.toFinset (fun n => n.layer)
        (by simpa using hne)
      rw [Set.Finite.mem_toFinset] at hn₀
      have hn₀ℓ : (n₀.layer : WithTop Th) < ℓ :=
        (mem_Dlt_iff.1 ((hb hn₀.1).resolve_left hn₀.2)).1
      obtain ⟨lm, hlm, hθlm, hlmℓ⟩ := hcof n₀.layer hn₀ℓ
      obtain ⟨ξ', hξ', hlmξ, hξℓ⟩ := hlim lm hlm hlmℓ
      refine ⟨ξ', hξ', hξℓ, fun n hn => ?_⟩
      have := hmax n (by rw [Set.Finite.mem_toFinset]; exact hn)
      exact lt_of_le_of_lt (WithTop.coe_le_coe.2 this) (lt_of_le_of_lt hθlm hlmξ)
    · exact ⟨ξ₀, hξ₀, hξ₀ℓ, fun n hn => absurd ⟨n, hn⟩ hne⟩
  have hbJ : c₁.val.2.supp ⊆ S.J ξ' := by
    intro n hn
    by_cases hnI : n ∈ S.I
    · exact Or.inl hnI
    · have hD := (mem_Dlt_iff.1 ((hb hn).resolve_left hnI)).2
      exact Or.inr (mem_Dlt_iff.2 ⟨hbξ' n ⟨hn, hnI⟩, hD⟩)
  -- the witness at `ξ'`
  obtain ⟨W, hW⟩ := quot_witness S hQ hα hγ h2 (J_mem' S hξ') (J_sub_Dlt S hα hξ')
    (S.J_down ξ') hF hFc hFw
  obtain ⟨hWM, hWP⟩ := hW Word.empty (empty_mem_CohW _)
  obtain ⟨hWd, hWc, hWw, hWK, hWprop⟩ := hWP q hq
  have hcq : Cle γ c₁.val.1 q := ⟨c.mem.1, hqmem, hc.1⟩
  have hmemW := hWprop c₁ hcq hbJ (fun _ => x) (fun _ => hxI.trans (S.I_subset_J ξ'))
    (forces_himp.2 fun e he _ => by
      have := hc1.mono he
      rwa [val_memF_cleanR] at this)
  have hav' := hav ξ' hξ' hξ'ℓ (W Word.empty) hWM ⟨⟨i₀, hWd.trans hdim⟩, hWc, hWw⟩
    ((cleanR_nodes _).trans hWK)
  rw [CCode.map_refl] at hav'
  obtain ⟨_, hf⟩ := avoidC_cleanR.1 hav'
  exact forces_compl.1 hf c₁ ⟨hc.1, word_le_empty _⟩ hmemW

/-- The step of (15) at the Cohen layer. -/
theorem succ15_C (hQ : qQuotS ∈ 𝒬) (hα : S.α = γ) (h2 : CCCin (γ : WithTop Th) (γ : WithTop Th))
    (hxI : x.nodes ⊆ S.I) (hβα : (Th.zero : WithTop Th) < S.α) : Succ15At S γ x Th.zero := by
  intro q hq hav
  have hγ : Th.zero < γ := by rw [hα] at hβα; exact WithTop.coe_lt_coe.1 hβα
  refine ⟨NodeEquiv.refl, PRelab.refl, fun _ _ => rfl, q, CLe.refl hq.1,
    by rw [Cond.map_refl]; exact hq, ?_⟩
  intro F hF hu hJ
  rw [CCode.map_refl]
  obtain ⟨⟨i₀, hdim⟩, hFc, hFw⟩ := hu
  have hqmem : q ∈ Cs γ := by rw [← hα]; exact hq.1
  set L := cohOut F S.I with hL
  have hLI : Disjoint S.I L := Set.disjoint_right.2 fun _ h => h.2.2
  have hK1d : DownClosed (S.I ∪ L) := by
    intro n hn m hm
    rcases hn with hn | hn
    · exact Or.inl (S.I_down n hn hm)
    · obtain ⟨i, rfl⟩ : ∃ i, n = Node.cohen i := by
        have := hn.2.1
        cases n with
        | cohen i => exact ⟨i, rfl⟩
        | parent => exact this.elim
        | rnode => exact this.elim
      exact absurd hm (Set.notMem_empty m)
  have hFK1 : (cleanR F).nodes ⊆ S.I ∪ L := by
    intro n hn
    by_cases hnI : n ∈ S.I
    · exact Or.inl hnI
    · rcases hJ hn with h | h
      · exact absurd h hnI
      · rcases mem_Dlt_succ h with h' | h'
        · rw [Dlt_zero] at h'
          exact absurd h' (Set.notMem_empty n)
        · have hD : n ∈ (spec Th.zero).nodes := h'
          rw [spec_nodes_zero] at hD
          obtain ⟨i, rfl⟩ := hD
          exact Or.inr ⟨hn, trivial, hnI⟩
  have h0 := Layers.mem_PSet_empty (H := spec) hqmem
  refine ⟨h0, forces_compl.2 fun c hc hcF => ?_⟩
  have hxK1 : ∀ _ : ℕ, x.nodes ⊆ S.I ∪ L := fun _ => hxI.trans Set.subset_union_left
  have hc2 : (piB hK1d c).val ⊩ (memF wordAtom (cleanR F) (fun _ => codeBits x)).val := by
    refine (forces_memF_iff_B (x := fun _ => x) hK1d hFK1 hxK1 _).2 ?_
    rw [piB_of_mem]
    exact (forces_memF_iff_B (x := fun _ => x) hK1d hFK1 hxK1 c).1 hcF
  set c₂ := (piB hK1d c).val with hc₂
  have hb' : c₂.val.2.supp ⊆ S.I ∪ L := (piB hK1d c).prop
  set a := c₂.val.2.restrict L with ha
  set b₀ := c₂.val.2.restrict S.I with hb₀
  have haC : a ∈ CohW L := by
    refine ⟨L1.fin_restrict c₂.mem.2.1 L, L1.supp_restrict_subset _ _, fun r n => ?_⟩
    rw [ha, L1.restrict_fin]
    split_ifs with hr
    · by_contra hne
      have hR := c₂.mem.2.2.2.1 r n hne
      have hC := hr.2.1
      cases r with
      | cohen => exact hR
      | parent => exact hC
      | rnode => exact hC
    · rfl
  have hIγ := I_sub_Dlt S hα
  have hb₀leg : c.val.1 ∈ Sok (γ : WithTop Th) b₀ :=
    lemma1_restrict hIγ S.I_down c₂.mem.1 c₂.mem.2
  let c₃ : PG spec γ := ⟨(c.val.1, b₀), c.mem.1, hb₀leg⟩
  obtain ⟨W, hW⟩ := quot_witness S hQ hα hγ h2 S.I_mem hIγ S.I_down hF hFc hFw
  obtain ⟨hWM, hWP⟩ := hW a haC
  obtain ⟨hWd, hWc, hWw, hWK, hWprop⟩ := hWP q hq
  have hcq : Cle γ c₃.val.1 q := ⟨c.mem.1, hqmem, hc.1⟩
  have hmemW := hWprop c₃ hcq (L1.supp_restrict_subset _ _) (fun _ => x) (fun _ => hxI) ?_
  · have hav' := hav (W a) hWM ⟨⟨i₀, hWd.trans hdim⟩, hWc, hWw⟩
      (by rw [J_zero S]; exact (cleanR_nodes _).trans hWK)
    rw [CCode.map_refl] at hav'
    obtain ⟨_, hf⟩ := avoidC_cleanR.1 hav'
    exact forces_compl.1 hf c₃ ⟨hc.1, word_le_empty _⟩ hmemW
  · refine forces_himp.2 fun e he hea => forces_of_dense fun e' he' => ?_
    rw [BForm.val_meets, forces_iSup_ι] at hea
    obtain ⟨e'', he'', d, hd, he''d⟩ := hea e' he'
    have hle3 : e'' ≤ c₃ := (he''.trans he').trans he
    have h1 : e''.val.2 ≤ a := he''d.2.trans hd
    have h2' : e''.val.2 ≤ b₀ := hle3.2
    have hmerge : b₀.merge a = c₂.val.2 := L1.restrict_merge_self hb' hLI
    have h3 : e''.val.2 ≤ c₂.val.2 := by
      rw [← hmerge]
      exact (Word.le_merge_iff (Word.comparable_of_le h2' h1)).2 ⟨h2', h1⟩
    refine ⟨e'', he'', ?_⟩
    have := hc2.mono (show e'' ≤ c₂ from ⟨hle3.1, h3⟩)
    rwa [val_memF_cleanR] at this

end Setting

end Sec6

end

end OCA
