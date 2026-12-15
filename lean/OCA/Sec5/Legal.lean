import OCA.Sec5.Induction
import OCA.Construction.Order

/-!
# PROOF.md §5.1: the cuts `h^ℓ` are conditions

At a `T` layer `γ ≥ ℓ` a stem of `h^ℓ` belongs to a parent node `t ∈ I`.  The prefix `h^ℓ|γ` is the
cut `ℓ` of the restricted setting; by Lemma 6 for the shorter environment `γ` it is completed to a
shifted realization of `h|γ` by a permutation fixing `J_ℓ ∩ D_{<γ}`, which fixes the type of `t` and
the point codes of its stems.  So the statement "the filled point lies in `X_t`" forced by `h|γ`
is forced by every such realization, hence by `h^ℓ|γ` (density).
-/

namespace OCA

open Classical Cardinal

noncomputable section

namespace Sec5

namespace Setting

variable {𝒬 : Set QFam} (S : Setting 𝒬)

/-- The empty datum is legal over every prefix. -/
theorem legal_empty {ξ : Th} {c : Cond} (hc : c ∈ Cset (Layers.Hs ξ) ξ) :
    c ∈ (spec ξ).legal LDatum.empty := by
  rw [Layers.spec_legal]
  split_ifs with hT hR
  · exact ⟨hc, rfl, Layers.TData.empty_small, fun n hn => by simp [LDatum.empty, TData.empty] at hn,
      fun t ζ y hy => by simp [LDatum.empty, TData.empty] at hy,
      fun s hs => by simp [LDatum.empty, TData.empty] at hs⟩
  · exact ⟨hc, rfl, Layers.RData.empty_small, fun n hn => by simp [LDatum.empty, RData.empty] at hn⟩
  · exact ⟨hc, rfl⟩

theorem TypeData.map_refl' (τ : TypeData) : τ.map NodeEquiv.refl = τ := by
  refine TypeData.ext' rfl ?_
  simp only [TypeData.map_tab]
  ext x
  simp [TypeData.entryMap_apply]

/-- A permutation fixing the predecessors of a parent node does not change its type. -/
theorem inXtRO_relab {π : NodeEquiv} (hπ : Relab π) {γ : Th} (hγ : γ.IsT) {t : Node}
    (ht : t ∈ D γ) (hfix : Fixes π (imageOf t)) (H : Th → LayerSpec)
    (x : Bits (PG H γ)) : inXtRO H γ (π.toEquiv t) x = inXtRO H γ t x := by
  obtain ⟨j, i, τ, rfl, hj, hinc⟩ := Layers.mem_D_T hγ ht
  have hI : imageOf (Node.parent γ j i) = Set.range τ.e := Layers.imageOf_parent hj
  have htype := hπ.type (Node.parent γ j i) ⟨γ, WithTop.coe_lt_top γ, ht⟩
  have hτ : τ.map π = τ := by
    rw [TypeData.map_congr (σ := NodeEquiv.refl) (fun x hx => (hinc.2.2.2.2.1 x hx).1.1)
      (fun n hn => ?_), TypeData.map_refl']
    have hn' : n ∈ Set.range τ.e := by
      rcases hn with hn | hn
      · exact hn
      · obtain ⟨x, hx, hn⟩ := Set.mem_iUnion₂.1 hn
        obtain ⟨-, h1, h2, h3⟩ := hinc.2.2.2.2.1 x hx
        rcases hn with (hn | hn) | hn
        · exact h1 hn
        · exact h2 hn
        · exact h3 hn
    rw [← hI] at hn'
    exact hfix n hn'
  unfold inXtRO
  rw [htype, typeOf_parent, hj]
  simp only [Option.map_some, hτ]

/-- The stems of `h^ℓ` are legal over `h^ℓ|γ`: the key point of §5.1. -/
theorem stem_forced (hS : S.Shorter) {ℓ : WithTop Th} (hℓ : S.IsCut ℓ) {ξ : Th} (hT : ξ.IsT)
    (hξα : (ξ : WithTop Th) < S.α) (hne : S.h ξ ≠ LDatum.empty)
    (hpre : (S.hc ℓ).restrict ξ ∈ Cset (Layers.Hs ξ) ξ) {t : Node} (htJ : t ∈ S.J ℓ)
    (htD : t ∈ D ξ) {y : PCode} (hy : y.nodes ⊆ imageOf t)
    (hh : S.h.restrict ξ ∈ forcedOne (Layers.Hs ξ) ξ
      (inXtRO (Layers.Hs ξ) ξ t (codeBits y))) :
    (S.hc ℓ).restrict ξ ∈ forcedOne (Layers.Hs ξ) ξ (inXtRO (Layers.Hs ξ) ξ t (codeBits y)) := by
  by_cases hξℓ : (ξ : WithTop Th) < ℓ
  · have : (S.hc ℓ).restrict ξ = S.h.restrict ξ := by
      rw [← Cond.res_coe, ← Cond.res_coe]
      show Cond.res (Cond.cut S.h (S.J ℓ)) ξ = _
      rw [← cut_res_comm]
      exact cut_eq_self (Cs_res S.h_mem hξα.le)
        ((Dlt_mono hξℓ.le).trans Set.subset_union_right)
    rw [this]
    exact hh
  · have hℓξ : ℓ ≤ (ξ : WithTop Th) := not_lt.1 hξℓ
    have htI : t ∈ S.I := by
      rcases htJ with htI | ⟨η, hη, htη⟩
      · exact htI
      · exfalso
        have h1 := layer_of_mem_D htη
        have h2 := layer_of_mem_D htD
        rw [h1] at h2
        rw [h2] at hη
        exact hξℓ hη
    have hξcut : S.IsCut ξ := ⟨hξα.le, (S.h_supp hne).1⟩
    obtain ⟨-, hfwd⟩ := hS ξ hξcut hξα
    have hImg : imageOf t ⊆ S.I ∩ Dlt ξ :=
      fun n hn => ⟨S.I_down t htI (imageOf_subset_pred t hn),
        pred_subset_Dlt htD (imageOf_subset_pred t hn)⟩
    refine forcedOne_of_dense hpre fun q hq => ?_
    have hq' : Cle ξ q (((S.restrict ξ hξcut).hc ℓ).map NodeEquiv.refl) := by
      rw [Cond.map_refl, show ℓ = min ℓ (ξ : WithTop Th) from (min_eq_left hℓξ).symm,
        S.restrict_hc, Cond.res_coe]
      exact (CLe_congr (agree_Hs ξ) q _).1 hq
    obtain ⟨π, hπ, hπI, -, r, hrq, hr⟩ := hfwd ℓ ⟨hℓξ, hℓ.2⟩ hℓξ NodeEquiv.refl PRelab.refl
      (fun _ _ => rfl) q hq'
    have hctop : (S.restrict ξ hξcut).hc ξ = S.h.restrict ξ := by
      have := (S.restrict ξ hξcut).hc_top
      rw [S.restrict_h, Cond.res_coe] at this
      exact this
    rw [hctop] at hr
    have hfix : Fixes π (imageOf t) := fun n hn => hπI n (hImg hn)
    have htr := relab_forcedOne_inXt hπ ⟨ξ, WithTop.coe_lt_top ξ, htD⟩ hh
    rw [inXtRO_relab hπ hT htD hfix, PCode.map_congr π NodeEquiv.refl
      (fun n hn => hfix n (hy hn)), PCode.map_refl] at htr
    have hr' := (CLe_congr (agree_Hs ξ) r _).2 hr
    refine ⟨r, (CLe_congr (agree_Hs ξ) r q).2 hrq, ?_⟩
    exact Layers.forcedOne_mono hr'.1 hr'.2.1 hr'.2.2 htr

/-- §5.1: every `h^ℓ` is a condition (using Lemma 6 for the shorter environments). -/
theorem hc_mem (hS : S.Shorter) {ℓ : WithTop Th} (hℓ : S.IsCut ℓ) : S.hc ℓ ∈ Cs S.α := by
  have hsmall : (S.hc ℓ).Small := cut_small S.h_mem.1 _
  have hvan : ∀ η : Th, ¬ (η : WithTop Th) < S.α → S.hc ℓ η = LDatum.empty := fun η hη => by
    show Cond.cut S.h (S.J ℓ) η = _
    simp [Cond.cut, S.h_mem.2.1 η hη]
  refine ⟨hsmall, hvan, ?_⟩
  intro ξ
  induction ξ using WellFoundedLT.induction with
  | _ ξ IH =>
  intro hξα
  have hpre : (S.hc ℓ).restrict ξ ∈ Cset (Layers.Hs ξ) ξ :=
    Layers.mem_Cset_Hs hsmall fun η hη => IH η hη (lt_trans (Th.coe_lt_coe.2 hη) hξα)
  have hl := S.h_mem.2.2 ξ hξα
  by_cases he : S.h ξ = LDatum.empty
  · have h0 : S.hc ℓ ξ = LDatum.empty := by
      show Cond.cut S.h (S.J ℓ) ξ = _
      simp only [Cond.cut, if_pos he]
    rw [h0]
    exact legal_empty hpre
  have h0 : S.hc ℓ ξ = ⟨(S.h ξ).t.cut (S.J ℓ), (S.h ξ).r.cut (S.J ℓ)⟩ := by
    show Cond.cut S.h (S.J ℓ) ξ = _
    simp only [Cond.cut, if_neg he]
  have hsm' := hsmall.2 ξ
  rw [h0] at hsm' ⊢
  by_cases hT : ξ.IsT
  · rw [Layers.spec_legal_T hT] at hl ⊢
    obtain ⟨-, hr, -, hpar, hstem, hside⟩ := hl
    refine ⟨hpre, ?_, hsm'.1, fun n hn => hpar hn.1, fun t ζ y hy => ?_, fun s hs => ?_⟩
    · show RData.cut (S.J ℓ) (S.h ξ).r = RData.empty
      rw [hr]
      exact RData.ext' (by simp [RData.cut, RData.empty]) rfl (fun _ _ => by simp [RData.cut, RData.empty])
    · have hy' : (if t ∈ S.J ℓ then (S.h ξ).t.stem t ζ else none) = some y := hy
      by_cases ht : t ∈ S.J ℓ
      · rw [if_pos ht] at hy'
        obtain ⟨hyn, hyf⟩ := hstem t ζ y hy'
        refine ⟨hyn, ?_⟩
        have htD : t ∈ D ξ := hpar ((datum_facts S.h_mem hξα).1.2.1 t ζ (by rw [hy']; simp))
        exact S.stem_forced hS hℓ hT hξα he hpre ht htD hyn hyf
      · rw [if_neg ht] at hy'
        cases hy'
    · obtain ⟨hs1, hs2⟩ := hs
      obtain ⟨h1, h2, h3, h4, h5⟩ := hside s hs1
      refine ⟨h1, fun i => ⟨h2 i, hs2.1 i⟩, h3, h4, fun e he' hes σ τ hc => ⟨h5 e he' hes σ τ hc, ?_⟩⟩
      exact ⟨hs2.1, hs2.2⟩
  by_cases hR : ξ.IsR
  · rw [Layers.spec_legal_R hR] at hl ⊢
    obtain ⟨-, ht, -, hnodes⟩ := hl
    refine ⟨hpre, ?_, hsm'.2, fun n hn => hnodes hn.1⟩
    show TData.cut (S.J ℓ) (S.h ξ).t = TData.empty
    rw [ht]
    exact TData.ext' (by simp [TData.cut, TData.empty]) rfl (fun _ _ => by simp [TData.cut, TData.empty])
      (by ext s; simp [TData.cut, TData.empty])
  · rw [Layers.spec_legal, if_neg hT, if_neg hR] at hl
    exact absurd hl.2 he

end Setting

end Sec5

end

end OCA
