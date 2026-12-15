import OCA.Sec7.Main
import OCA.Construction.Order
import OCA.Construction.Perm.Spec
import OCA.Lemma1
import OCA.Sec5.Lemma6

/-!
# PROOF.md §7: the inputs, from the files where they are proved

The admissible permutations are oca-g's `Relab` (`PRelab ⊤`); Lemma 6 is taken from
`OCA.Sec5` for the cut `0` (where `J_0 = I`).
-/

namespace OCA

open Cardinal

noncomputable section

namespace Sec7

/-- The nodes written in a condition are nodes of the construction. -/
theorem nodes_actual' {p : Cond} (hp : p ∈ Cs ⊤) : p.nodes ⊆ Dlt ⊤ := by
  intro n hn
  obtain ⟨ξ, hξ⟩ := Set.mem_iUnion.1 hn
  have hleg : p.restrict ξ ∈ (spec ξ).legal (p ξ) := hp.2.2 ξ (WithTop.coe_lt_top ξ)
  have hD : ∀ m ∈ D ξ, m ∈ Dlt ⊤ := fun m hm => ⟨ξ, WithTop.coe_lt_top ξ, hm⟩
  rw [spec_legal] at hleg
  split_ifs at hleg with hT hR
  · obtain ⟨-, hr, hsm, hpar, hstem, hside⟩ := hleg
    rcases hξ with hξ | hξ
    · rcases hξ with (hξ | hξ) | hξ
      · exact hD n (hpar hξ)
      · obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hξ
        obtain ⟨ζ, hζ⟩ := Set.mem_iUnion.1 ht
        obtain ⟨y, hy, hny⟩ := Set.mem_iUnion₂.1 hζ
        have hy' : (p ξ).t.stem t ζ = some y := hy
        have htpar : t ∈ (p ξ).t.parents :=
          (hsm.2.2.1 t ζ (by rw [hy']; exact Option.some_ne_none y)).1
        have htD : t ∈ D ξ := hpar htpar
        have hnI : n ∈ imageOf t := (hstem t ζ y hy').1 hny
        have htD' := htD
        rw [show D ξ = (spec ξ).nodes from rfl, spec_nodes_T hT] at htD'
        obtain ⟨j, i, τ, rfl, -, -⟩ := htD'
        exact Dlt_mono' le_top (Sec5.pred_subset_Dlt htD (L1.imageOf_par_subset _ hnI))
      · obtain ⟨s, hs, hns⟩ := Set.mem_iUnion₂.1 hξ
        obtain ⟨-, hpar', -, hF, -⟩ := hside s hs
        rcases hns with ⟨i, rfl⟩ | hnF
        · exact hD _ (hpar (hpar' i))
        · exact Dlt_mono' le_top (hF hnF)
    · rw [hr] at hξ
      exact absurd hξ (by simp [RData.empty])
  · obtain ⟨-, ht, -, hnodes⟩ := hleg
    rcases hξ with hξ | hξ
    · rw [ht] at hξ
      simp [TData.empty, TData.nodes] at hξ
    · exact hD n (hnodes hξ)
  · obtain ⟨-, he⟩ := hleg
    rw [he] at hξ
    rcases hξ with hξ | hξ <;> simp [LDatum.empty, TData.empty, RData.empty, TData.nodes] at hξ

/-- Lemma 6 for the cut `0`, ground form. -/
theorem lemma6_ground {α : Th} {I : Set Node} (hI : I ⊆ Dlt α) (hId : DownClosed I)
    (hIc : #I ≤ μc) {p : Cond} (hp : p ∈ Cs α) :
    ∃ h0 ∈ Cs α, h0.nodes ⊆ I ∧ ∀ q, Cle α q h0 →
      ∃ π, Relab π ∧ (∀ n ∈ I, π.toEquiv n = n) ∧ ∃ r, Cle α r q ∧ Cle α r (p.map π) := by
  have hP : ({Sec5.Obj.lay (α : WithTop Th), Sec5.Obj.nset I, Sec5.Obj.cond p,
      Sec5.Obj.lay (Th.zero : WithTop Th)} : Set Sec5.Obj).Countable := by
    simp
  obtain ⟨M, hM⟩ := Sec5.CModel.exists Sec5.kinds5_countable hP
  have hα : Sec5.Obj.lay (α : WithTop Th) ∈ M.carrier := hM (by simp)
  have hIM : Sec5.Obj.nset I ∈ M.carrier := hM (by simp)
  have hpM : Sec5.Obj.cond p ∈ M.carrier := hM (by simp)
  have h0M : Sec5.Obj.lay (Th.zero : WithTop Th) ∈ M.carrier := hM (by simp)
  obtain ⟨g, hg, hg0⟩ := Sec5.GoodSeq.exists M Sec5.kinds5_countable hα hp hpM
  let S : Sec5.Setting Sec5.kinds5 := ⟨α, I, hI, hId, hIc, M, hα, hIM, g, hg, subset_rfl⟩
  have hcut : S.IsCut (Th.zero : WithTop Th) := ⟨WithTop.coe_le_coe.2 (Th.zero_le α), h0M⟩
  have hJd : DownClosed (S.J (Th.zero : WithTop Th)) :=
    Sec5.DownClosed.union hId (Sec5.Dlt_downClosed _)
  have hD0 : Dlt (Th.zero : WithTop Th) = ∅ := by
    ext n
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨η, hη, -⟩
    exact absurd (WithTop.coe_lt_coe.1 hη) (not_lt.2 (Th.zero_le η))
  refine ⟨S.hc (Th.zero : WithTop Th), S.lemma6_cond hcut, ?_, fun q hq => ?_⟩
  · intro n hn
    have := Sec5.cut_nodes S.h_mem hJd hn
    rcases this with h | h
    · exact h
    · rw [hD0] at h
      exact h.elim
  · obtain ⟨π, hπ, hfix, r, hr1, hr2⟩ := S.lemma6 hcut hq
    refine ⟨π, hπ, fun n hn => hfix n (Or.inl hn), r, hr1, ?_⟩
    have hhp : Cle α S.h p := by
      have := S.h_le 0
      rw [show S.g 0 = p from hg0] at this
      exact this
    exact cle_trans hr2 (((hπ.hinv.mono le_top).CLe_map S.h p).2 hhp)

/-- The inputs of §7. -/
theorem inputs : Inputs Relab where
  mem_D_layer h := layer_of_mem_spec_nodes h
  D_cohen i := by
    show Node.cohen i ∈ (spec Th.zero).nodes
    rw [spec_nodes_zero]
    exact ⟨i, rfl⟩
  D_parent {γ j τ} hT hdec hIncl i := by
    show Node.parent γ j i ∈ (spec γ).nodes
    rw [spec_nodes_T hT]
    exact ⟨j, i, τ, rfl, hdec, hIncl⟩
  D_rnode {γ j i} hT hpar k := (mem_spec_nodes_succ hT).2 ⟨j, i, k, rfl, hpar⟩
  pred_D hn := (Sec5.pred_subset_Dlt hn).trans (Dlt_mono' le_top)
  nodes_actual hp := nodes_actual' hp
  Cs_top hp := mem_Cset_mono le_top hp
  Cle_top h := CLe_mono le_top h
  restrict_mem hp := restrict_mem_Cset hp le_top
  restrict_mono h := CLe.restrict le_top h
  le_restrict hp :=
    (CLe_iff_restrict le_top hp (restrict_mem_Cset hp le_top)).2
      (CLe.refl (restrict_mem_Cset hp le_top))
  splice hp hqp := ⟨splice_le_left le_top hp hqp, (splice_mem le_top hp hqp).2⟩
  Sok_mono h hp := inS_mono le_rfl h hp
  lemma1_restrict := @fun _ _ hJ hJd _ hp _ hw => lemma1_restrict hJ hJd hp hw
  lemma1_reduction := @fun _ _ hJ hJd _ hp _ _ hw hv hvJ hvw =>
    lemma1_reduction hJ hJd hp hw hv hvJ hvw
  cond_map_eq_self hp h := Cond.map_eq_self hp h
  aut_symm h := h.symm
  aut_PG h α := ⟨h.pmap le_top le_top, fun _ => rfl⟩
  lemma6 := @fun _ _ hI hId hIc _ hp => lemma6_ground hI hId hIc hp

end Sec7

end

end OCA
