import OCA.Completion.Induction
import OCA.Completion.SuccGlue

/-!
# §6.2: forming `q ≤ k` by including the data of `ρ h^ν`, and the verification at later stages

"We will form `q ≤ k` by including the data of `ρ h^ν` at the heights of `k` and closing the color
sets": `q = Succ.glueC k u` with `u = ρ h^ν` (`OCA/Completion/SuccGlue.lean`).

* `glue_cle_of_stages`: `q ≤ u` follows from the relation at each positive stage `γ`, under the
  inductive hypothesis (13) `q|γ ≤ u|γ` (`\eqref{eq:step}`).
* `Setting.low_of_le`: at a stage already dealt with (the entry of `u` equals that of `ρ h^ξ`
  with `k ≤ ρ h^ξ`) the relation holds.
* `Setting.glue_cle`: at the stages `γ ≥ ν` in `M ∩ α` the retained nodes are those of `M ∩ I`,
  their sequences through `η` are fixed and already present, and only the colors can change; so
  the relation at `γ` is exactly (14) (`\eqref{eq:goal}`): for every tuple `z` from the sequences of
  `k` on the retained nodes at distinct nonblank positions of indices at least `η`, and every color
  `F ∈ M` of the same arity supported by `J^γ_ν`, `q|γ ⊩ 1_S ⊩ z ∉ ρ F`.
-/

namespace OCA

namespace Comp

open Classical

noncomputable section

/-! ## `q ≤ u` stage by stage -/

/-- (13) by induction along the stages: `glueC k u ≤ u` if the relation holds at every positive
stage `γ < α` under the hypothesis `q|γ ≤ u|γ`. -/
theorem glue_cle_of_stages {α : WithTop Th} {k u : Cond} (hk : k ∈ Cs α) (hu : u ∈ Cs α)
    (hh : ∀ γ : Th, (u γ).height ≤ (k γ).height)
    (hst : ∀ γ : Th, ¬ γ.IsZero → (γ : WithTop Th) < α →
      Cle γ ((Succ.glueC k u).restrict γ) (u.restrict γ) →
      (Succ.glueC k u).restrict γ ∈ (spec γ).le (Succ.glueC k u γ) (u γ)) :
    Cle α (Succ.glueC k u) u := by
  have hq := Succ.glueC_mem hk hu hh
  have key : ∀ γ : Th, (γ : WithTop Th) < α →
      (Succ.glueC k u).restrict γ ∈ (spec γ).le (Succ.glueC k u γ) (u γ) := by
    intro γ
    induction γ using WellFoundedLT.induction with
    | _ γ IH =>
    intro hγα
    have hqγ : (Succ.glueC k u).restrict γ ∈ Cs γ := restrict_mem_Cs hq hγα.le
    by_cases h0 : γ.IsZero
    · rw [spec_le_zero' h0]
      exact hqγ
    · apply hst γ h0 hγα
      refine ⟨hqγ, restrict_mem_Cs hu hγα.le, Relation.ReflTransGen.single ?_⟩
      intro η hη
      have hηγ : η < γ := Th.coe_lt_coe.1 hη
      show ((Succ.glueC k u).restrict γ).restrict η ∈
        (spec η).le ((Succ.glueC k u).restrict γ η) (u.restrict γ η)
      rw [restrict_restrict _ hηγ.le, restrict_lt _ hηγ, restrict_lt _ hηγ]
      exact IH η hηγ (lt_trans hη hγα)
  exact ⟨hq, hu, Relation.ReflTransGen.single key⟩

/-! ## Entries already dealt with -/

/-- If `k` already strengthens `y` (listed nodes, colors), including `y` changes nothing. -/
theorem glueD_eq_of_ext {x y : Datum} (hy : y.Small) (hl : y.listed ⊆ x.listed)
    (hx : ∀ t ξ, t ∉ x.listed → x.seq t ξ = none) (hc : y.colors ⊆ x.colors) :
    Succ.glueD x y = x := by
  refine Datum.ext' (Set.union_eq_left.2 hl) rfl (fun t ξ => ?_) (Set.union_eq_left.2 hc)
  rw [Succ.glueD_seq]
  split_ifs with ht
  · rfl
  · have h1 : y.seq t ξ = none := by
      by_contra hne
      exact ht (hl (hy.2.2.1 t ξ hne).1)
    rw [h1, hx t ξ ht]

/-- At a positive stage where `k ≤ w` and `w` has the entry of `u`, the relation holds. -/
theorem stage_of_le {α : WithTop Th} {k u w : Cond} (hk : k ∈ Cs α) (hu : u ∈ Cs α)
    (hh : ∀ γ : Th, (u γ).height ≤ (k γ).height) (hkw : Cle α k w) {γ : Th}
    (h0 : ¬ γ.IsZero) (hγα : (γ : WithTop Th) < α) (hwu : w γ = u γ) :
    (Succ.glueC k u).restrict γ ∈ (spec γ).le (Succ.glueC k u γ) (u γ) := by
  have hE := Layers.ext_of_cle h0 hγα hkw
  rw [hwu] at hE
  have hkf := Succ.posFacts_of_legal h0 (hk.2.2 γ hγα)
  have hsm := hk.1.2 γ
  have hglue : Succ.glueD (k γ) (u γ) = k γ :=
    glueD_eq_of_ext (hu.1.2 γ) hE.listed (fun t ξ ht => by
      by_contra hne
      exact ht (hsm.2.2.1 t ξ hne).1) hE.colors
  have hqγ : Succ.glueC k u γ = k γ := by
    rw [Succ.glueC_apply, hglue]
    refine Datum.ext' rfl rfl (fun _ _ => rfl) ?_
    exact Succ.clColors_eq_self hkf.dop hkf.sec
  have hle := Rle_of_CLe hkw γ hγα
  rw [hwu] at hle
  rw [hqγ]
  exact le_mono (cle_restrict hγα.le (Succ.glueC_le hk hu hh)) hle

/-! ## The setting -/

namespace Setting

variable {𝒬 : Set QFam} (S : Setting 𝒬)

theorem hc_listed (ℓ : WithTop Th) (γ : Th) :
    (S.hc ℓ γ).listed = (S.h γ).listed ∩ S.J ℓ := by
  rw [S.hc_apply]
  split_ifs with h
  · rw [h]
    simp [Datum.empty]
  · rfl

theorem hc_height (ℓ : WithTop Th) (γ : Th) : (S.hc ℓ γ).height = (S.h γ).height := by
  rw [S.hc_apply]
  split_ifs with h
  · rw [h]
  · rfl

theorem hc_seq (ℓ : WithTop Th) (γ : Th) (t : Node) (ξ : Om1) :
    (S.hc ℓ γ).seq t ξ = if t ∈ S.J ℓ then (S.h γ).seq t ξ else none := by
  rw [S.hc_apply]
  by_cases h : S.h γ = Datum.empty
  · rw [ite_eq_left h, h]
    split_ifs <;> rfl
  · rw [ite_eq_right h]
    rfl

theorem hc_colors (ℓ : WithTop Th) (γ : Th) :
    (S.hc ℓ γ).colors = {F | F ∈ (S.h γ).colors ∧ F.nodes ⊆ S.J ℓ} := by
  rw [S.hc_apply]
  split_ifs with h
  · rw [h]
    ext F
    simp [Datum.empty]
  · rfl

/-- At a stage `γ ≥ ν`, `J_ξ` and `J_ν` agree on `D(γ)` (both are `I` there). -/
theorem J_iff_of_ge {ξ ν : WithTop Th} (hξν : ξ ≤ ν) {γ : Th} (hνγ : ν ≤ γ) {t : Node}
    (ht : t ∈ D γ) : t ∈ S.J ξ ↔ t ∈ S.I := by
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd (lt_of_lt_of_le (lt_of_lt_of_le ((mem_Dlt_iff ht).1 h) hξν) hνγ)
        (lt_irrefl _)
  · exact fun h => Or.inl h

theorem J_iff_of_ge' {ξ ν : WithTop Th} (hξν : ξ ≤ ν) {γ : Th} (hνγ : ν ≤ γ) {t : Node}
    (ht : t ∈ D γ) : t ∈ S.J ξ ↔ t ∈ S.J ν :=
  (S.J_iff_of_ge hξν hνγ ht).trans (S.J_iff_of_ge le_rfl hνγ ht).symm

theorem h_listed_D (γ : Th) : (S.h γ).listed ⊆ D γ := (entry_facts S.h_mem γ).1

/-- At a stage `γ ≥ ν`, `ρ h^ξ` and `ρ h^ν` have the same listed nodes, height and sequences. -/
theorem hc_map_shape {ξ ν : WithTop Th} (hξν : ξ ≤ ν) {γ : Th} (hνγ : ν ≤ γ) (ρ : NodeEquiv) :
    (((S.hc ξ).map ρ) γ).listed = (((S.hc ν).map ρ) γ).listed ∧
      (((S.hc ξ).map ρ) γ).height = (((S.hc ν).map ρ) γ).height ∧
      ∀ t ζ, (((S.hc ξ).map ρ) γ).seq t ζ = (((S.hc ν).map ρ) γ).seq t ζ := by
  refine ⟨?_, ?_, fun t ζ => ?_⟩
  · simp only [Cond.map_apply, Datum.map_listed, S.hc_listed]
    congr 1
    ext t
    simp only [Set.mem_inter_iff]
    exact ⟨fun h => ⟨h.1, (S.J_iff_of_ge' hξν hνγ (S.h_listed_D γ h.1)).1 h.2⟩,
      fun h => ⟨h.1, (S.J_iff_of_ge' hξν hνγ (S.h_listed_D γ h.1)).2 h.2⟩⟩
  · simp only [Cond.map_apply, Datum.map_height, S.hc_height]
  · simp only [Cond.map_apply, Datum.map_seq, S.hc_seq]
    congr 1
    by_cases hs : (S.h γ).seq (ρ.toEquiv.symm t) ζ = none
    · simp [hs]
    · have hl := ((S.h_mem.1.2 γ).2.2.1 _ ζ hs).1
      have := S.J_iff_of_ge' hξν hνγ (S.h_listed_D γ hl)
      by_cases h1 : ρ.toEquiv.symm t ∈ S.J ξ
      · rw [ite_eq_left h1, ite_eq_left (this.1 h1)]
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (this.2 h))]

theorem h_height_le {ξ : WithTop Th} {ρ : NodeEquiv} {k : Cond}
    (hkξ : Cle S.α k ((S.hc ξ).map ρ)) (γ : Th) : (S.h γ).height ≤ (k γ).height := by
  by_cases he : S.h γ = Datum.empty
  · rw [he]
    exact Om1.zero_le _
  have h0 : ¬ γ.IsZero := fun h0 => he (S.h_zero h0)
  have hγα : (γ : WithTop Th) < S.α := (S.h_supp he).2
  have := (Layers.ext_of_cle h0 hγα hkξ).height
  simpa only [Cond.map_apply, Datum.map_height, S.hc_height] using this

/-- The heights of `ρ h^ν` are at most those of `k` when `k ≤ ρ h^ξ`. -/
theorem heights_le {ξ : WithTop Th} {ρ : NodeEquiv} (_hρ : Relab ρ) {k : Cond}
    (hkξ : Cle S.α k ((S.hc ξ).map ρ)) (ν : WithTop Th) (γ : Th) :
    (((S.hc ν).map ρ) γ).height ≤ (k γ).height := by
  simpa only [Cond.map_apply, Datum.map_height, S.hc_height] using S.h_height_le hkξ γ

/-- At a stage dealt with by an earlier cut. -/
theorem low_of_le {ν ξ : WithTop Th} {ρ : NodeEquiv} (hρ : Relab ρ) {k : Cond}
    (hk : k ∈ Cs S.α) (hkξ : Cle S.α k ((S.hc ξ).map ρ)) {γ : Th} (h0 : ¬ γ.IsZero)
    (hγα : (γ : WithTop Th) < S.α) (heq : S.hc ξ γ = S.hc ν γ) :
    (Succ.glueC k ((S.hc ν).map ρ)).restrict γ ∈
      (spec γ).le (Succ.glueC k ((S.hc ν).map ρ) γ) (((S.hc ν).map ρ) γ) := by
  have hu : (S.hc ν).map ρ ∈ Cs S.α := (hρ.Cs_iff le_top _).2 (S.hc_mem ν)
  have hh := S.heights_le hρ hkξ ν
  exact stage_of_le hk hu hh hkξ h0 hγα (by simp only [Cond.map_apply, heq])

/-- **§6.2**: `q = glueC k (ρ h^ν)` is below `k`, and below `ρ h^ν` provided the stages below `ν`
are handled (`hlow`) and (14) holds at the stages `γ ≥ ν` of `M ∩ α` under (13) (`hgoal`). -/
theorem glue_cle {ν : WithTop Th} {ρ : NodeEquiv} (hρ : Relab ρ) (hρI : Fixes ρ S.I)
    {k : Cond} (hk : k ∈ Cs S.α) {ξ : WithTop Th} (hξν : ξ ≤ ν)
    (hkξ : Cle S.α k ((S.hc ξ).map ρ))
    (hlow : ∀ γ : Th, ¬ γ.IsZero → (γ : WithTop Th) < ν → (γ : WithTop Th) < S.α →
      Cle γ ((Succ.glueC k ((S.hc ν).map ρ)).restrict γ) (((S.hc ν).map ρ).restrict γ) →
      (Succ.glueC k ((S.hc ν).map ρ)).restrict γ ∈
        (spec γ).le (Succ.glueC k ((S.hc ν).map ρ) γ) (((S.hc ν).map ρ) γ))
    (hgoal : ∀ γ : Th, ¬ γ.IsZero → ν ≤ γ → (γ : WithTop Th) < S.α → γ ∈ S.M.lay →
      Cle γ ((Succ.glueC k ((S.hc ν).map ρ)).restrict γ) (((S.hc ν).map ρ).restrict γ) →
      ∀ F ∈ S.M.codes, Layers.ColorOK γ F → F.nodes ⊆ S.J ν → ∀ (ts : ℕ → Node) (ξs : ℕ → Om1),
        (∀ i ∈ F.dim, ts i ∈ (S.h γ).listed ∧ ts i ∈ S.I ∧ S.η ≤ ξs i ∧ ξs i < (k γ).height ∧
          (k γ).seq (ts i) (ξs i) ≠ none) →
        (∀ i ∈ F.dim, ∀ i' ∈ F.dim, i ≠ i' → ((ts i).pred, ξs i) ≠ ((ts i').pred, ξs i')) →
        (Succ.glueC k ((S.hc ν).map ρ)).restrict γ ∈ forcedOne spec γ
          (memF wordAtom (F.map ρ) (fun i => codeBits (tupleCodes (k γ) ts ξs i))).valᶜ) :
    Cle S.α (Succ.glueC k ((S.hc ν).map ρ)) k ∧
      Cle S.α (Succ.glueC k ((S.hc ν).map ρ)) ((S.hc ν).map ρ) := by
  set u := (S.hc ν).map ρ with hu_def
  have hu : u ∈ Cs S.α := (hρ.Cs_iff le_top _).2 (S.hc_mem ν)
  have hh := S.heights_le hρ hkξ ν
  refine ⟨Succ.glueC_le hk hu hh, glue_cle_of_stages hk hu hh fun γ h0 hγα h12 => ?_⟩
  by_cases hγν : (γ : WithTop Th) < ν
  · exact hlow γ h0 hγν hγα h12
  have hνγ : ν ≤ γ := not_lt.1 hγν
  by_cases he : S.h γ = Datum.empty
  · refine S.low_of_le hρ hk hkξ h0 hγα ?_
    rw [S.hc_apply, S.hc_apply, ite_eq_left he, ite_eq_left he]
  have hγM : γ ∈ S.M.lay := (S.h_supp he).1
  obtain ⟨hlist, hheight, hcol⟩ := S.h_pos h0 hγα hγM
  obtain ⟨hsl, hsh, hss⟩ := S.hc_map_shape hξν hνγ ρ
  have hE := Layers.ext_of_cle h0 hγα hkξ
  -- the listed nodes of `u` at `γ` are those of `h` in `I`
  have hul : ∀ t ∈ (u γ).listed, t ∈ (S.h γ).listed ∧ t ∈ S.I := by
    intro t ht
    simp only [hu_def, Cond.map_apply, Datum.map_listed, S.hc_listed] at ht
    obtain ⟨t', ⟨ht'l, ht'J⟩, rfl⟩ := ht
    have ht'I := (S.J_iff_of_ge le_rfl hνγ (S.h_listed_D γ ht'l)).1 ht'J
    rw [hρI t' ht'I]
    exact ⟨ht'l, ht'I⟩
  have hukl : (u γ).listed ⊆ (k γ).listed := by
    rw [← hsl]
    exact hE.listed
  refine Succ.glueC_le_u_at hk hu hh hγα h0 (fun t ht _ ζ hζ => ?_)
    (fun t ht t' ht' hp ζ h1 h2 => ?_) (fun hp => ?_)
  · rw [← hsl] at ht
    rw [← hsh] at hζ
    rw [hE.seq t ht ζ hζ, hss]
  · rw [Succ.glueD_seq_of_mem (hukl ht), Succ.glueD_seq_of_mem (hukl ht')]
    rw [← hsl] at ht ht'
    rw [← hsh] at h1
    exact hE.copies t ht t' ht' hp ζ h1 h2
  · refine (forces_posRules_iff _).2 fun G hG ts ξs hN => ?_
    simp only [hu_def, Cond.map_apply, Datum.map_colors, S.hc_colors] at hG
    obtain ⟨F, ⟨hFh, hFJ⟩, rfl⟩ := hG
    rw [hcol] at hFh
    have hdim : (F.map ρ).dim = F.dim := CCode.dim_map ρ F
    have hcodes : ∀ i ∈ (F.map ρ).dim, codeBits (tupleCodes (Succ.glueD (k γ) (u γ)) ts ξs i) =
        (codeBits (tupleCodes (k γ) ts ξs i) : Bits (PG spec γ)) := by
      intro i hi
      have hti := hukl (hN.1 i hi).1
      unfold tupleCodes
      rw [Succ.glueD_seq_of_mem hti]
    rw [memF_congr wordAtom hcodes]
    refine hgoal γ h0 hνγ hγα hγM h12 F hFh.1 hFh.2 hFJ ts ξs (fun i hi => ?_)
      (fun i hi i' hi' hii' => hN.2 i (hdim ▸ hi) i' (hdim ▸ hi') hii')
    rw [← hdim] at hi
    obtain ⟨h1, h2, h3, h4⟩ := hN.1 i hi
    have hηu : (u γ).height = S.η := by
      simp only [hu_def, Cond.map_apply, Datum.map_height, S.hc_height, hheight]
    refine ⟨(hul _ h1).1, (hul _ h1).2, hηu ▸ h2, h3, ?_⟩
    rwa [Succ.glueD_seq_of_mem (hukl h1)] at h4

end Setting

end

end Comp

end OCA
