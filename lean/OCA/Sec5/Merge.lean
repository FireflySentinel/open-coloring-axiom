import OCA.Sec5.Setting

/-!
# The generic criterion over all layers (sufficiency), in ground form

`merge`: if `q` already carries the nodes, stems and strings of `u` (with heights at least those of
`u`, and siblings listed by `u` agreeing on the new heights), then adding the side items of `u`
(with the formal sections required by rule 2, closed under (1)) at every `T` layer gives a common
strengthening of `q` and `u` — provided the new slot tuples of `q` avoid the colors of `u` (rule 1)
over every common strengthening of the prefixes.  This is PROOF.md §2.3, second corollary, used at
all layers at once (the realization arguments of §5 check one layer after the other).
-/

namespace OCA

open Classical

noncomputable section

namespace Sec5

/-- The merged condition: at the `T` layers the side items of `u` and the sections are added. -/
def mergeC (α : WithTop Th) (q u : Cond) : Cond := fun ξ =>
  if ξ.IsT ∧ (ξ : WithTop Th) < α then ⟨(q ξ).t.joinSide (u ξ).t, (q ξ).r⟩ else q ξ

/-- The rule-1 hypothesis of the merge at the `T` layer `γ`. -/
def MergeRule (q u : Cond) (γ : Th) : Prop :=
  ∀ c : Cond, Cle γ c (q.restrict γ) → Cle γ c (u.restrict γ) →
    ∀ s ∈ (u γ).t.side, ∀ ξs, NewSlots (q γ).t (u γ).t s.d s.par ξs →
      c ∈ forcedOne (Layers.Hs γ) γ
        (memF wordAtom s.F (fun i => codeBits (tupleCodes (q γ).t s.par ξs i))).valᶜ

theorem dopClosure_empty : Layers.dopClosure (∅ : Set SideItem) = ∅ := by
  have h : ∀ n, Layers.dopStep^[n] (∅ : Set SideItem) = ∅ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [Layers.dopStep]
  simp only [Layers.dopClosure, h, Set.iUnion_empty]

theorem joinSide_empty : TData.empty.joinSide TData.empty = TData.empty := by
  have h1 : Layers.secItems TData.empty TData.empty = ∅ := by
    ext s
    simp [Layers.secItems, TData.empty]
  refine TData.ext' rfl rfl (fun _ _ => rfl) ?_
  show Layers.dopClosure (TData.empty.side ∪ TData.empty.side ∪
    Layers.secItems TData.empty TData.empty) = TData.empty.side
  rw [h1]
  show Layers.dopClosure (∅ ∪ ∅ ∪ ∅) = ∅
  rw [Set.union_empty, Set.union_empty, dopClosure_empty]

set_option maxHeartbeats 1000000 in
/-- The merge (ground form of the generic criterion at all layers). -/
theorem merge {α : WithTop Th} {q u : Cond} (hq : q ∈ Cs α) (hu : u ∈ Cs α)
    (hT : ∀ γ : Th, γ.IsT → (γ : WithTop Th) < α →
      (u γ).t.parents ⊆ (q γ).t.parents ∧ (u γ).t.height ≤ (q γ).t.height ∧
      ∀ t ∈ (u γ).t.parents, ∀ ζ < (u γ).t.height, (q γ).t.stem t ζ = (u γ).t.stem t ζ)
    (hR : ∀ ρ : Th, ρ.IsR → (ρ : WithTop Th) < α → Layers.RExt (q ρ).r (u ρ).r)
    (hrule : ∀ γ : Th, γ.IsT → (γ : WithTop Th) < α → MergeRule q u γ) :
    Cle α (mergeC α q u) q ∧ Cle α (mergeC α q u) u := by
  obtain ⟨r, hr_def⟩ : ∃ r, r = mergeC α q u := ⟨_, rfl⟩
  rw [← hr_def]
  have hrT : ∀ ξ : Th, ξ.IsT → (ξ : WithTop Th) < α →
      r ξ = ⟨(q ξ).t.joinSide (u ξ).t, (q ξ).r⟩ := fun ξ hT' hξ => by
    simp only [hr_def, mergeC, if_pos (And.intro hT' hξ)]
  have hrO : ∀ ξ : Th, ¬ (ξ.IsT ∧ (ξ : WithTop Th) < α) → r ξ = q ξ := fun ξ h => by
    simp only [hr_def, mergeC, if_neg h]
  -- facts at a `T` layer
  have hTfacts : ∀ γ : Th, ∀ hγ : γ.IsT, (γ : WithTop Th) < α →
      (∀ s ∈ (q γ).t.side ∪ (u γ).t.side ∪ Layers.secItems (q γ).t (u γ).t,
        Layers.SideOK γ (q γ).t.parents s) ∧ ((q γ).t.joinSide (u γ).t).Small := by
    intro γ hγ hγα
    have hFq := Layers.tLegalFacts hγ (hq.2.2 γ hγα)
    have hFu := Layers.tLegalFacts hγ (hu.2.2 γ hγα)
    have hpar := (hT γ hγ hγα).1
    have hok : ∀ s ∈ (q γ).t.side ∪ (u γ).t.side ∪ Layers.secItems (q γ).t (u γ).t,
        Layers.SideOK γ (q γ).t.parents s := by
      rintro s ((hs | hs) | ⟨s₀, hs₀, e, -, hes, ξs, -, rfl⟩)
      · exact hFq.side s hs
      · exact (hFu.side s hs).mono hpar
      · have hok := (hFu.side s₀ hs₀).mono hpar
        refine ⟨Finset.sdiff_nonempty.2 (ssubset_iff_subset_not_subset.1 hes).2, hok.2.1, ?_, ?_,
          ⟨hok.2.2.2.2.1, fun i => (Layers.canonCodes_facts hγ hFq _ _ _ i).1⟩, ?_⟩
        · show s₀.F.dim \ e = s₀.d \ e
          rw [hok.2.2.1]
        · rw [Layers.CCode.nodes_sec]
          exact Set.union_subset hok.2.2.2.1
            (Set.iUnion_subset fun i => (Layers.canonCodes_facts hγ hFq _ _ _ i).2.2)
        · rintro w' (hw' | hw')
          · exact hok.2.2.2.2.2 w' hw'
          · obtain ⟨i, hw'⟩ := Set.mem_iUnion.1 hw'
            exact (Layers.canonCodes_facts hγ hFq _ _ _ i).2.1 w' hw'
    have hsm := hFq.small
    refine ⟨hok, hsm.1, Layers.dopClosure_countable ((hsm.2.1.union (hu.1.2 γ).1.2.1).union
      (Layers.secItems_countable (hu.1.2 γ).1.2.1)), hsm.2.2.1, hsm.2.2.2.1, fun s hs => ?_⟩
    exact ⟨(Layers.SideOK.closure hok s hs).2.2.2.2.1,
      (Layers.SideOK.closure hok s hs).2.2.2.2.2⟩
  have hsmall : r.Small := by
    refine ⟨(hq.1.1.union hu.1.1).mono fun ξ hξ => ?_, fun ξ => ?_⟩
    · by_contra hc
      simp only [Set.mem_union, not_or] at hc
      have hq0 : q ξ = LDatum.empty := by_contra fun h => hc.1 h
      have hu0 : u ξ = LDatum.empty := by_contra fun h => hc.2 h
      apply hξ
      show r ξ = LDatum.empty
      by_cases h : ξ.IsT ∧ (ξ : WithTop Th) < α
      · rw [hrT ξ h.1 h.2, hq0, hu0]
        show (⟨TData.empty.joinSide TData.empty, RData.empty⟩ : LDatum) = LDatum.empty
        rw [joinSide_empty]
        rfl
      · rw [hrO ξ h, hq0]
    · by_cases h : ξ.IsT ∧ (ξ : WithTop Th) < α
      · rw [hrT ξ h.1 h.2]
        exact ⟨(hTfacts ξ h.1 h.2).2, (hq.1.2 ξ).2⟩
      · rw [hrO ξ h]
        exact hq.1.2 ξ
  have hz : ∀ η : Th, ¬ (η : WithTop Th) < α → r η = LDatum.empty := fun η hη => by
    rw [hrO η (fun h => hη h.2)]
    exact hq.2.1 η hη
  -- `r ≤ q`
  have h1 : r ∈ Cs α ∧ Rle spec α r q := by
    refine Layers.step_of_layers hq hsmall hz ?_
    intro η hηα hη hle
    by_cases hTη : η.IsT
    · rw [hrT η hTη hηα]
      obtain ⟨hok, hXs⟩ := hTfacts η hTη hηα
      have hlq := hq.2.2 η hηα
      rw [Layers.spec_legal_T hTη] at hlq
      obtain ⟨-, hrE, -, hparq, hstemq, -⟩ := hlq
      have hstem' : ∀ t ξ y, (q η).t.stem t ξ = some y → y.nodes ⊆ imageOf t ∧
          r.restrict η ∈ forcedOne (Layers.Hs η) η (inXtRO (Layers.Hs η) η t (codeBits y)) :=
        fun t ξ y hy => ⟨(hstemq t ξ y hy).1, Layers.forcedOne_mono hη
          (Layers.restrict_mem hq hηα) hle (hstemq t ξ y hy).2⟩
      refine ⟨?_, ?_⟩
      · rw [Layers.spec_legal_T hTη]
        exact ⟨hη, hrE, hXs, hparq, hstem', Layers.side_clause_of_closure hok⟩
      · rw [Layers.spec_le_T hTη]
        exact ⟨hη, subset_rfl, le_rfl, fun _ _ _ _ => rfl,
          Set.subset_union_left.trans (Set.subset_union_left.trans (Layers.subset_dopClosure _)),
          Layers.tRules_of_noNew (x' := (q η).t.joinSide (u η).t) (x := (q η).t)
            (Layers.side_nonempty (hq.2.2 η hηα)) (fun _ _ h1 h2 => absurd h2 (not_lt.2 h1)) _⟩
    · rw [hrO η (fun h => hTη h.1)]
      have hl := Layers.legal_mono hη (Layers.restrict_mem hq hηα) hle (hq.2.2 η hηα)
      exact ⟨hl, Layers.le_refl_of_legal hη hl⟩
  have hrq : Cle α r q := CLe_of_Rle h1.1 hq h1.2
  -- `r ≤ u`
  have h2 : r ∈ Cs α ∧ Rle spec α r u := by
    refine Layers.step_of_layers hu hsmall hz ?_
    intro η hηα hη hle
    have hlegal : r.restrict η ∈ (spec η).legal (r η) := h1.1.2.2 η hηα
    refine ⟨hlegal, ?_⟩
    by_cases hTη : η.IsT
    · rw [hrT η hTη hηα, Layers.spec_le_T hTη]
      obtain ⟨hpar, hht, hstem⟩ := hT η hTη hηα
      refine ⟨hη, hpar, hht, hstem,
        Set.subset_union_right.trans (Set.subset_union_left.trans (Layers.subset_dopClosure _)), ?_⟩
      have hc1 : Cle η (r.restrict η) (q.restrict η) := cle_restrict hηα.le hrq
      have hc2 : Cle η (r.restrict η) (u.restrict η) :=
        (CLe_congr (agree_Hs η) _ _).1 ⟨hη, Layers.restrict_mem hu hηα, hle⟩
      unfold tRules
      refine forces_iInf.2 fun s => forces_iInf.2 fun hs => forces_inf.2 ⟨?_, ?_⟩
      · refine forces_iInf.2 fun ξs => forces_iInf.2 fun hN => ?_
        exact Layers.forces_forcedOneRO (hrule η hTη hηα _ hc1 hc2 s hs ξs hN)
      · refine forces_iInf.2 fun e => forces_iInf.2 fun he => forces_iInf.2 fun hes =>
          forces_iInf.2 fun ξs => forces_iInf.2 fun hN => ?_
        refine Forces.of_le ?_ (le_iSup₂_of_le
          (⟨s.d \ e, s.par, .sec s.F e (Layers.canonCodes (q η).t s.par e ξs)⟩ : SideItem) ?_
          (le_iSup_of_le ⟨rfl, fun _ _ => rfl⟩ le_rfl))
        · apply Layers.forces_forcedOneRO
          rw [Layers.eqColorF_val_eq_top]
          · exact Layers.mem_forcedOne_top hη
          · intro σ
            apply Layers.meetsF_sec_congr
            intro i hi
            show tupleCodes (q η).t s.par ξs i = Layers.canonCodes (q η).t s.par e ξs i
            unfold Layers.canonCodes
            rw [if_pos hi]
        · exact Layers.subset_dopClosure _ (Or.inr ⟨s, hs, e, he, hes, ξs, hN, rfl⟩)
    by_cases hRη : η.IsR
    · rw [hrO η (fun h => hTη h.1), Layers.spec_le_R hRη]
      have hx := hR η hRη hηα
      exact ⟨hη, hx.nodes, hx.height, hx.str, hx.same⟩
    · have hu0 : u η = LDatum.empty := by
        have hl := hu.2.2 η hηα
        rw [Layers.spec_legal, if_neg hTη, if_neg hRη] at hl
        exact hl.2
      rw [hu0]
      exact Layers.le_empty hη
  exact ⟨hrq, CLe_of_Rle h2.1 hu h2.2⟩

end Sec5

end

end OCA
