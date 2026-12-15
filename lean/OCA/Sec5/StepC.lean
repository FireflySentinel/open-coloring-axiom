import OCA.Sec5.StepT
import OCA.Sec5.Witness
import OCA.Lemma1

/-!
# PROOF.md §5.2, the Cohen layer

No permutation is needed.  A new side item `((t_i), F)` at a later `T` layer `γ` uses countably many
Cohen nodes outside `I`; for each finite Cohen condition `a` the `B`-code of the color (2) is in `M`
and hence (with the parents) in the side set of `h^0`; the slot tuples from `η` on avoid these
colors, so no `a` forces them into `F`.
-/

namespace OCA

open Classical Cardinal

noncomputable section

namespace Sec5

namespace Setting

variable {𝒬 : Set QFam} (S : Setting 𝒬)

theorem Dlt_zero : Dlt (Th.zero : WithTop Th) = ∅ := by
  ext n
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨η, hη, -⟩
  exact absurd (Th.coe_lt_coe.1 hη) (not_lt.2 (Th.zero_le η))

/-- A word restricted to `J ∪ A` (disjoint) is the merge of its restrictions. -/
theorem restrict_union_eq_merge (w : Word) {J A : Set Node} (hJA : Disjoint J A) :
    w.restrict (J ∪ A) = (w.restrict J).merge (w.restrict A) := by
  refine Word.ext' (fun i => ?_) (fun r n => ?_)
  · simp only [Word.restrict, Word.merge, Set.mem_union]
    by_cases hJ : Node.cohen i ∈ J
    · have hA : Node.cohen i ∉ A := fun h => Set.disjoint_left.1 hJA hJ h
      simp [hJ, hA]
    · by_cases hA : Node.cohen i ∈ A
      · simp only [hJ, hA, false_or, if_true, if_false]
        split_ifs with h
        · exact List.prefix_nil.1 h
        · rfl
      · simp [hJ, hA]
  · simp only [Word.restrict, Word.merge, Set.mem_union]
    by_cases hJ : r ∈ J <;> by_cases hA : r ∈ A <;> simp [hJ, hA]

/-- §5.2, the Cohen layer: no permutation is needed. -/
theorem step_C (hS : S.Shorter) (hβ : S.IsCut (Th.zero : WithTop Th))
    (hβα : (Th.zero : WithTop Th) < S.α) : S.StepAt Th.zero := by
  intro q hq
  have hqm : q ∈ Cs S.α := hq.1
  have h1 := S.succ_cut hβ hβα
  have hc1 := S.hc_mem hS h1
  have hrefl : Fixes NodeEquiv.refl (S.J Th.zero) := fun _ _ => rfl
  have hmerge := merge hqm hc1 ?_ ?_ ?_
  · refine ⟨NodeEquiv.refl, PRelab.refl, hrefl, mergeC S.α q (S.hc (Th.zero.succ : WithTop Th)),
      hmerge.1, ?_⟩
    rw [Cond.map_refl]
    exact hmerge.2
  · intro γ hγT hγα
    have hfx := S.hc_succ_t_fixed (Th.ne_zero_of_isT hγT) hγα hrefl
    simp only [TData.map_refl] at hfx
    have hTq := Layers.T.ext_of_cle hγT hγα hq
    rw [hfx.1, hfx.2.2]
    exact ⟨hTq.parents, hTq.height, fun t ht ζ hζ => by rw [hfx.2.1]; exact hTq.stem t ht ζ hζ⟩
  · intro ρ' hρ'R hρ'α
    have := S.hc_succ_r_fixed (Th.ne_zero_of_isR hρ'R) hρ'α hrefl
    rw [RData.map_refl] at this
    rw [this]
    exact Layers.R.ext_of_cle hρ'R hρ'α hq
  · intro γ hγT hγα c hcq hcu s hs ξs hN
    have hγ0 : γ ≠ Th.zero := Th.ne_zero_of_isT hγT
    have hheight : (S.hc (Th.zero.succ : WithTop Th) γ).t.height = (S.hc Th.zero γ).t.height := by
      rw [S.hc_t, S.hc_t]; rfl
    have hN0 := (newSlots_height_congr hheight).1 hN
    rw [S.hc_t] at hs
    obtain ⟨hs₀, hsJ⟩ := hs
    have hfacts := datum_facts S.h_mem hγα
    have hparI : ∀ i, s.par i ∈ S.I := fun i => by
      have hp := hfacts.1.1 ((hfacts.1.2.2 s hs₀).1 i)
      rcases (S.J_succ_iff hγ0 hp).1 (hsJ.1 i) with h | h
      · exact h
      · rw [Dlt_zero] at h
        exact h.elim
    by_cases hsJ0 : s.In (S.J Th.zero)
    · have hs0 : s ∈ (S.hc Th.zero γ).t.side := by
        rw [S.hc_t]
        exact ⟨hs₀, hsJ0⟩
      exact forcedOne_of_cle hcq (rule1_of_cle hq hγT hγα hs0 hN0)
    -- a new item: the colors (2) over `B = S[I ∩ D_{<γ}]`
    have hne : S.h γ ≠ LDatum.empty := fun he => by rw [he] at hs₀; exact hs₀
    have hγM : γ ∈ S.M.lay := (S.h_supp hne).1
    have hγcut : S.IsCut γ := ⟨hγα.le, hγM⟩
    obtain ⟨-, hside, -⟩ := S.h_T hγT hγα hγM |>.2
    have hAll : s ∈ S.M.items ∧ Allowed γ s := by
      have := hs₀
      rw [hside] at this
      exact this
    let F := s.F
    let J₀ : Set Node := S.I ∩ Dlt (γ : WithTop Th)
    have hJ₀d : DownClosed J₀ := DownClosed.inter S.I_down (Dlt_downClosed _)
    have hFn : F.nodes ⊆ Dlt γ := hAll.2.2.2.2.1
    have hFM : Obj.ccode F ∈ S.M.carrier :=
      S.item_objs_mem hAll.1 (Or.inl (Or.inl (Or.inr rfl)))
    have hd : (qQuot [Obj.lay (γ : WithTop Th), Obj.nset J₀, Obj.ccode F]).Dense :=
      quotQ_dense hγT hJ₀d Set.inter_subset_right hAll.2.2.2.2.2.1 hAll.2.2.2.2.2.2 hFn
    obtain ⟨i, W, hWM, hgood⟩ := S.good.meets qQuot (S.kinds (Or.inr rfl)) _
      (S.M.mem3 hγM (S.I_inter_mem γ hγcut) hFM) hγα.le hd
    have hgood' : Cond.res (S.g i) γ ∈ Cs γ ∧ ∀ a ∈ extraWords F J₀,
        CodeOK (W a) J₀ F.dim ∧ QuotValid γ J₀ F a (W a) (Cond.res (S.g i) γ) := hgood
    -- the nodes of `F`
    have hFJ : ∀ n ∈ F.nodes, n ∈ J₀ ∨ n.IsCohen := by
      intro n hn
      rcases hsJ.2 hn with hI | ⟨η, hη, hnη⟩
      · exact Or.inl ⟨hI, hFn hn⟩
      · right
        have hη0 : η = Th.zero := le_antisymm (Th.lt_succ_iff.1 (Th.coe_lt_coe.1 hη)) (Th.zero_le η)
        subst hη0
        have hn' : n ∈ layerNodes (Layers.Hs Th.zero) Th.zero := by
          rw [← Layers.spec_nodes]; exact hnη
        unfold layerNodes at hn'
        rw [if_pos (show Th.zero.IsZero from rfl)] at hn'
        obtain ⟨i, rfl⟩ := hn'
        trivial
    -- the point codes of the slots
    let x : ℕ → PCode := fun i => tupleCodes (q γ).t s.par ξs i
    have hx : ∀ i, (x i).nodes ⊆ J₀ := by
      intro i n hn
      have hf := Layers.tupleCodes_facts hγT (Layers.tLegalFacts hγT (hqm.2.2 γ hγα)) s.par ξs i
      refine ⟨?_, hf.2.2 hn⟩
      simp only [x, tupleCodes] at hn
      cases hy : (q γ).t.stem (s.par i) (ξs i) with
      | none =>
        rw [hy] at hn
        simp [PCode.nodes, Layers.PtCode.empty_words] at hn
      | some y =>
        rw [hy] at hn
        have hfq := Layers.tLegalFacts hγT (hqm.2.2 γ hγα)
        exact S.I_down _ (hparI i) (imageOf_subset_pred _ (hfq.stemNodes _ _ y hy hn))
    -- density
    refine forcedOne_of_dense ((CLe_congr (agree_Hs γ) _ _).2 hcq).1 fun c₁ hc₁ => ?_
    have hc₁' : Cle γ c₁ c := (CLe_congr (agree_Hs γ) _ _).1 hc₁
    obtain ⟨-, hfwd⟩ := hS γ hγcut hγα
    have hνγ : (Th.zero.succ : WithTop Th) ≤ γ :=
      Th.coe_le_coe.2 (Th.succ_le_of_lt (lt_of_le_of_ne (Th.zero_le γ) hγ0.symm))
    have hq₁ : Cle γ c₁ (((S.restrict γ hγcut).hc (Th.zero.succ : WithTop Th)).map NodeEquiv.refl) := by
      rw [Cond.map_refl, show (Th.zero.succ : WithTop Th) = min (Th.zero.succ : WithTop Th) γ from
        (min_eq_left hνγ).symm, S.restrict_hc, Cond.res_coe]
      exact cle_trans hc₁' hcu
    obtain ⟨π, hπ, hπI, hag, c₂, hc₂, hc₂π⟩ := hfwd _ ⟨hνγ, h1.2⟩ hνγ NodeEquiv.refl PRelab.refl
      (fun _ _ => rfl) c₁ hq₁
    have hctop : (S.restrict γ hγcut).hc γ = S.h.restrict γ := by
      have := (S.restrict γ hγcut).hc_top
      rw [S.restrict_h, Cond.res_coe] at this
      exact this
    rw [hctop] at hc₂π
    -- `π` fixes `J₀` and the Cohen nodes
    have hπfix : Fixes π (J₀ ∪ F.nodes) := by
      rintro n (hn | hn)
      · exact hag n (Or.inl hn)
      · rcases hFJ n hn with h | h
        · exact hag n (Or.inl h)
        · refine hag n (Or.inr ⟨Th.zero, Th.coe_lt_coe.2 (Th.lt_succ _), ?_⟩)
          cases n with
          | cohen j =>
            show Node.cohen j ∈ (spec Th.zero).nodes
            rw [Layers.spec_nodes]
            unfold layerNodes
            rw [if_pos (show Th.zero.IsZero from rfl)]
            exact ⟨j, rfl⟩
          | parent _ _ _ => exact h.elim
          | rnode _ _ _ _ => exact h.elim
    have hgle : Cle γ (S.h.restrict γ) (Cond.res (S.g i) γ) := by
      rw [Cond.res_coe]
      exact cle_restrict hγα.le (S.h_le i)
    have hc₂g : Cle γ c₂ ((Cond.res (S.g i) γ).map π) :=
      cle_trans hc₂π ((relab_cle hπ).2 hgle)
    have hvalid : ∀ a ∈ extraWords F J₀, QuotValid γ J₀ F a (W a) c₂ := fun a ha =>
      ((hgood'.2 a ha).2.relab hπ hπfix
        (fun n hn => Or.inr (ha.2.1 hn).1) (fun n hn => Or.inl ((hgood'.2 a ha).1.1 hn))).mono hc₂g
    -- the witness items are in `h^0`, so the slot tuples avoid them
    have havoid : ∀ a ∈ extraWords F J₀,
        c₂ ∈ forcedOne (Layers.Hs γ) γ (memC γ (W a) x)ᶜ := by
      intro a ha
      obtain ⟨hok, -⟩ := hgood'.2 a ha
      have hWaM : Obj.ccode (W a) ∈ S.M.carrier := hWM ⟨a, ha, rfl⟩
      have hitM : (⟨s.d, s.par, W a⟩ : SideItem) ∈ S.M.items :=
        S.M.mem_of_sk (f := skItemMk) (mem_allSk_basic (by simp [basicSk]))
          (xs := [Obj.item s, Obj.ccode (W a)]) (S.M.mem2 hAll.1 hWaM) (by simp [skItemMk])
          (by simp [skItemMk])
      have hit : (⟨s.d, s.par, W a⟩ : SideItem) ∈ (S.hc Th.zero γ).t.side := by
        rw [S.hc_t]
        refine ⟨?_, fun j => Or.inl (hparI j), fun n hn => Or.inl (hok.1 hn).1⟩
        rw [hside]
        refine ⟨hitM, hAll.2.1, hAll.2.2.1, ?_, (hok.1).trans Set.inter_subset_right, hok.2.2.1,
          hok.2.2.2⟩
        show (W a).dim = s.d
        rw [hok.2.1]
        exact hAll.2.2.2.1
      have hr := rule1_of_cle hq hγT hγα hit hN0
      exact forcedOne_of_cle (cle_trans (cle_trans hc₂ hc₁') hcq) hr
    refine ⟨c₂, (CLe_congr (agree_Hs γ) _ _).2 hc₂, ?_⟩
    -- no extension forces the tuple into `F`
    have hc₂H : c₂ ∈ Cset (Layers.Hs γ) γ := (mem_Cset_congr (agree_Hs γ)).2 hc₂.1
    refine ⟨Layers.mem_PSet_empty hc₂H, ?_⟩
    rw [forces_compl]
    intro y hy hyF
    let J' : Set Node := J₀ ∪ {n | n ∈ F.nodes ∧ n.IsCohen}
    have hJ'd : DownClosed J' := by
      rintro n (hn | ⟨-, hc⟩)
      · exact (hJ₀d n hn).trans Set.subset_union_left
      · cases n with
        | cohen j => intro m hm; simp [Node.pred] at hm
        | parent _ _ _ => exact hc.elim
        | rnode _ _ _ _ => exact hc.elim
    have hJ'γ : J' ⊆ Dlt γ := Set.union_subset Set.inter_subset_right fun n hn => hFn hn.1
    have hFJ' : F.nodes ⊆ J' := fun n hn => by
      rcases hFJ n hn with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hn, h⟩
    have hres := forcesP_restrict hJ'd hJ'γ hFJ' (fun i => (hx i).trans Set.subset_union_left)
      ⟨y.mem, hyF⟩
    let w := y.val.2
    let c₃ := y.val.1
    have hsplit : w.restrict J' = (w.restrict J₀).merge (w.restrict (J' \ J₀)) := by
      rw [← restrict_union_eq_merge w Set.disjoint_sdiff_right, Set.union_diff_self,
        Set.union_eq_self_of_subset_left Set.subset_union_left]
    have hwleg := y.mem.2
    have ha : w.restrict (J' \ J₀) ∈ extraWords F J₀ := by
      refine ⟨Layers.Word.restrict_fin hwleg.1 _, fun n hn => ?_, fun r k => ?_⟩
      · obtain ⟨-, hnA⟩ := Layers.Word.supp_restrict w _ hn
        rcases hnA.1 with h | h
        · exact absurd h hnA.2
        · exact ⟨h.1, hnA.2⟩
      · simp only [Word.restrict]
        split_ifs with hr
        · by_contra hne
          have hR := hwleg.2.2.1 r k hne
          rcases hr.1 with h | h
          · exact hr.2 h
          · cases r with
            | cohen _ => exact hR
            | parent _ _ _ => exact h.2
            | rnode _ _ _ _ => exact h.2
        · rfl
    have hc₃ : Cle γ c₃ c₂ :=
      (CLe_congr (agree_Hs γ) _ _).1 ⟨y.mem.1, hc₂H, hy.1⟩
    have hbleg : (c₃, w.restrict J₀) ∈ PSet (Layers.Hs γ) (cliqueVal (Layers.Hs γ)) γ γ := by
      refine ⟨y.mem.1, ?_⟩
      have h1 : c₃ ∈ inS spec (γ : WithTop Th) w := by
        rw [← inS_congr (agree_Hs γ)]
        exact hwleg
      have h2 := lemma1_restrict Set.inter_subset_right hJ₀d hc₃.1 h1
      show c₃ ∈ inS (Layers.Hs γ) (γ : WithTop Th) (w.restrict J₀)
      rw [inS_congr (agree_Hs γ)]
      exact h2
    have hv := hvalid _ ha c₃ hc₃ (w.restrict J₀)
      ((Layers.Word.supp_restrict w J₀).trans Set.inter_subset_right) x hx hbleg
      (by rw [← hsplit]; exact hres)
    obtain ⟨hb, hbW⟩ := hv
    obtain ⟨h0, h0f⟩ := havoid _ ha
    have hle : (⟨(c₃, w.restrict J₀), hb⟩ : PG (Layers.Hs γ) γ) ≤ ⟨(c₂, Word.empty), h0⟩ :=
      ⟨hy.1, Word.le_empty _⟩
    exact (h0f _ hle) hbW

end Setting

end Sec5

end

end OCA
