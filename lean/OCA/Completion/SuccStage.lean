import OCA.Completion.SuccGlue
import OCA.Construction.Perm.Spec

/-!
# §6.4: the condition `q` and the stages where nothing has to be shown

For the successor cut `ν = β + 1` (`β > 0`) we start below `h^β` with a condition `k` and a
permutation `ρ` fixing `J_β` pointwise which sends the nodes of `M ∩ (D(β) ∖ I)` to copies not
listed in `k`.  The condition `q = glueC k (ρ h^ν)` includes the data of `ρ h^ν` at the heights of
`k` and closes the color sets; at the moved nodes the sequences of `h` are kept below `η` and
`[η, ζ)` stays blank (formula (15), `\eqref{eq:blank}`).

`glue_le_ref`: `q ≤ k`, and `q ≤ ρ h^ν` provided (14) (`\eqref{eq:goal}`) holds at every stage
`γ > β` for the colors of `h^ν` at `γ` not supported by `J_β` (under the inductive hypothesis
(13), `\eqref{eq:step}`, `q|γ ≤ ρ(h^ν|γ)`).  Below and at `β` both extension rules hold: the
colors are fixed by `ρ` and avoided since `k ≤ h^β`, every new copy is blank on the added interval
and has no copy in `I`.
-/

namespace OCA

namespace Succ

open Classical

noncomputable section

variable {𝒬 : Set Comp.QFam}

/-! ## The cuts of `h` -/

section Cuts

variable (S : Comp.Setting 𝒬)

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

theorem Dlt_subset_J (ℓ : WithTop Th) : Dlt ℓ ⊆ S.J ℓ := Set.subset_union_right

/-- A node of `J_{β+1}` outside `J_β` lies in `D(β)`. -/
theorem mem_D_of_J_succ {β : Th} {n : Node} (hn : n ∈ S.J (β.succ : WithTop Th))
    (hnβ : n ∉ S.J β) : n ∈ D β := by
  rcases hn with hI | ⟨η, hη, hnη⟩
  · exact absurd (Or.inl hI) hnβ
  · rcases (Th.coe_lt_succ_iff.1 hη).lt_or_eq with h | h
    · exact absurd (Or.inr ⟨η, Th.coe_lt_coe.2 h, hnη⟩) hnβ
    · rw [← h]
      exact hnη

/-- A node of `D(β)` in `J_β` is in `I`. -/
theorem mem_I_of_J {β : Th} {n : Node} (hn : n ∈ D β) (hnJ : n ∈ S.J β) : n ∈ S.I := by
  rcases hnJ with hI | hD
  · exact hI
  · exact absurd ((Comp.mem_Dlt_iff hn).1 hD) (lt_irrefl _)

/-- A node listed by `h` at `γ`, retained by `h^{β+1}` but not by `h^β`, lives at `γ = β`. -/
theorem eq_of_listed {β γ : Th} {n : Node} (hn : n ∈ (S.h γ).listed)
    (hnν : n ∈ S.J (β.succ : WithTop Th)) (hnβ : n ∉ S.J β) : γ = β := by
  have h1 := (Comp.entry_facts S.h_mem γ).1 hn
  have h2 := mem_D_of_J_succ S hnν hnβ
  exact (Comp.layer_of_mem_D h1).symm.trans (Comp.layer_of_mem_D h2)

/-- Copies of a positive-stage node of `I` are in `I`. -/
theorem copy_mem_I {β : Th} (hβ0 : ¬ β.IsZero) {t s : Node} (ht : t ∈ D β) (hs : s ∈ D β)
    (hpred : t.pred = s.pred) (htI : t ∈ S.I) : s ∈ S.I := by
  have ht' := ht
  have hs' := hs
  rw [D, spec_nodes_pos hβ0] at ht' hs'
  obtain ⟨j, i, rfl, ⟨A, rfl⟩, -, -⟩ := ht'
  obtain ⟨j', i', rfl, ⟨A', rfl⟩, -, -⟩ := hs'
  have hA : A = A' := by
    apply Subtype.ext
    have h1 : Node.pred (Node.node β (predEnc A) i) = A.1 := predDec_predEnc A
    have h2 : Node.pred (Node.node β (predEnc A') i') = A'.1 := predDec_predEnc A'
    rw [← h1, ← h2, hpred]
  subst hA
  exact S.I_copy β (predEnc A) i i' htI hs

/-- The entry of `h` at a stage `γ ≥ α`, at stage zero, or outside the support is empty. -/
theorem h_pos_of_ne {γ : Th} (h : S.h γ ≠ Datum.empty) :
    (γ : WithTop Th) < S.α ∧ ¬ γ.IsZero :=
  ⟨by
    by_contra hγ
    exact h (S.h_mem.2.1 γ hγ), fun h0 => h (Comp.entry_zero S.h_mem h0)⟩

end Cuts

/-! ## The reference condition `ρ h^{β+1}` -/

/-- `ρ h^{β+1}`. -/
def refC (S : Comp.Setting 𝒬) (ρ : NodeEquiv) (β : Th) : Cond :=
  (S.hc (β.succ : WithTop Th)).map ρ

section Ref

variable (S : Comp.Setting 𝒬) {β : Th} {ρ : NodeEquiv}

theorem refC_apply (γ : Th) : refC S ρ β γ = (S.hc (β.succ : WithTop Th) γ).map ρ := rfl

theorem refC_mem (hρ : Relab ρ) : refC S ρ β ∈ Cs S.α :=
  (PRelab.Cs_iff hρ le_top _).2 (S.hc_mem _)

theorem refC_height (γ : Th) : (refC S ρ β γ).height = (S.h γ).height := by
  rw [refC_apply, Datum.map_height, hc_height]

theorem refC_listed (γ : Th) :
    (refC S ρ β γ).listed = ρ.toEquiv '' ((S.h γ).listed ∩ S.J (β.succ : WithTop Th)) := by
  rw [refC_apply, Datum.map_listed, hc_listed]

theorem refC_colors (γ : Th) :
    (refC S ρ β γ).colors = CCode.map ρ '' {F | F ∈ (S.h γ).colors ∧
      F.nodes ⊆ S.J (β.succ : WithTop Th)} := by
  rw [refC_apply, Datum.map_colors, hc_colors]

theorem symm_fix {n : Node} (h : ρ.toEquiv n = n) : ρ.toEquiv.symm n = n := by
  rw [Equiv.symm_apply_eq, h]

/-- On the nodes of `J_β` (fixed by `ρ`) the sequences of `ρ h^{β+1}` are those of `h`. -/
theorem refC_seq_fix (hρJ : ∀ n ∈ S.J β, ρ.toEquiv n = n) {s : Node} (hs : s ∈ S.J β)
    (γ : Th) (ξ : Om1) : (refC S ρ β γ).seq s ξ = (S.h γ).seq s ξ := by
  rw [refC_apply, Datum.map_seq, symm_fix (hρJ s hs), hc_seq,
    ite_eq_left (S.J_mono (Th.coe_le_coe.2 (Th.lt_succ β).le) hs)]
  rcases hy : (S.h γ).seq s ξ with _ | y
  · rfl
  · simp only [Option.map_some]
    congr 1
    exact PCode.map_eq_self ρ fun n hn =>
      hρJ n (S.J_down β s hs ((Comp.entry_facts S.h_mem γ).2.2.1 s ξ y hy hn))

end Ref

/-! ## The order -/

section Order

variable (S : Comp.Setting 𝒬) {β : Th} {k : Cond} {ρ : NodeEquiv}

/-- The heights of `ρ h^{β+1}` are those of `h`, at most those of `k ≤ h^β`. -/
theorem refC_height_le (hk : Cle S.α k (S.hc β)) (γ : Th) :
    (refC S ρ β γ).height ≤ (k γ).height := by
  rw [refC_height]
  by_cases he : S.h γ = Datum.empty
  · rw [he]
    exact Om1.zero_le _
  · obtain ⟨hγ, h0⟩ := h_pos_of_ne S he
    have h1 := CLe.le_at hk hγ h0
    rw [← hc_height S β]
    exact h1.2.2.1

theorem forces_mono_cle {γ : Th} {a b : Cond} (hab : Cle γ a b) {φ : RO (C γ)}
    (hb : b ∈ Cs γ) (h : (⟨b, hb⟩ : C γ) ⊩ φ) (ha : a ∈ Cs γ) : (⟨a, ha⟩ : C γ) ⊩ φ := by
  obtain ⟨ha', hb', hle⟩ := hab
  exact h.mono hle

/-- **The order part of the successor step.**  `q = glueC k (ρ h^{β+1}) ≤ k`, and
`q ≤ ρ h^{β+1}` provided (14) holds at the stages `γ > β` for the colors of `h^{β+1}` at `γ`
not supported by `J_β`, under the inductive hypothesis (13). -/
theorem glue_le_ref {β : Th} (hβ0 : ¬ β.IsZero) (hβα : (β : WithTop Th) < S.α)
    (hk : Cle S.α k (S.hc β)) (hρ : Relab ρ) (hρJ : ∀ n ∈ S.J β, ρ.toEquiv n = n)
    (hfresh : ∀ t ∈ (S.h β).listed, t ∉ S.J β → ρ.toEquiv t ∉ (k β).listed)
    (goal : ∀ γ : Th, β < γ → (γ : WithTop Th) < S.α → ¬ γ.IsZero →
      ∀ hq : (glueC k (refC S ρ β)).restrict γ ∈ Cs γ,
      Cle γ ((glueC k (refC S ρ β)).restrict γ) ((refC S ρ β).restrict γ) →
      ∀ F ∈ (S.hc (β.succ : WithTop Th) γ).colors, ¬ F.nodes ⊆ S.J β →
      ∀ ts ξs, NewSlots (k γ) (S.hc (β.succ : WithTop Th) γ) F.dim ts ξs →
        (⟨_, hq⟩ : C γ) ⊩ forcedOneRO spec γ
          (memF wordAtom (F.map ρ) (fun i => codeBits (tupleCodes (k γ) ts ξs i))).valᶜ) :
    Cle S.α (glueC k (refC S ρ β)) k ∧ Cle S.α (glueC k (refC S ρ β)) (refC S ρ β) := by
  set u := refC S ρ β with hu_def
  have hkm : k ∈ Cs S.α := hk.1
  have hum : u ∈ Cs S.α := refC_mem S hρ
  have hh : ∀ γ : Th, (u γ).height ≤ (k γ).height := refC_height_le S hk
  have hqk : Cle S.α (glueC k u) k := glueC_le hkm hum hh
  have hqm : glueC k u ∈ Cs S.α := hqk.1
  refine ⟨hqk, hqm, hum, Relation.ReflTransGen.single ?_⟩
  -- the nodes listed by `u`
  have hlist : ∀ γ : Th, ∀ t ∈ (u γ).listed, ∃ s ∈ (S.h γ).listed,
      s ∈ S.J (β.succ : WithTop Th) ∧ t = ρ.toEquiv s := by
    intro γ t ht
    rw [hu_def, refC_listed] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    exact ⟨s, hs.1, hs.2, rfl⟩
  -- blanks of `u` above its height
  have hblank : ∀ γ : Th, ∀ t ξ, (u γ).height ≤ ξ → (u γ).seq t ξ = none := by
    intro γ t ξ hξ
    by_contra hne
    exact absurd ((Comp.entry_facts hum γ).2.1 t ξ hne).2 (not_lt.2 hξ)
  -- the moved nodes are not listed by `k`
  have hmoved : ∀ γ : Th, ∀ s ∈ (S.h γ).listed, s ∈ S.J (β.succ : WithTop Th) → s ∉ S.J β →
      ρ.toEquiv s ∉ (k γ).listed := by
    intro γ s hs hsν hsβ
    have := eq_of_listed S hs hsν hsβ
    subst this
    exact hfresh s hs hsβ
  intro γ hγ
  induction γ using WellFoundedLT.induction with
  | _ γ IH =>
  have hqr : (glueC k u).restrict γ ∈ Cs γ := Comp.restrict_mem_Cs hqm hγ.le
  by_cases h0 : γ.IsZero
  · rw [Comp.spec_le_zero' h0]
    exact hqr
  -- the inductive hypothesis (13)
  have hur : u.restrict γ ∈ Cs γ := Comp.restrict_mem_Cs hum hγ.le
  have hstep : Cle γ ((glueC k u).restrict γ) (u.restrict γ) := by
    refine CLe_of_Rle hqr hur fun η hη => ?_
    have hηγ : η < γ := Th.coe_lt_coe.1 hη
    rw [Comp.restrict_restrict _ hηγ.le, Comp.restrict_lt _ hηγ, Comp.restrict_lt _ hηγ]
    exact IH η hηγ (lt_trans hη hγ)
  have hkγ := CLe.le_at hk hγ h0
  obtain ⟨hkγm, hkl, hkh, hks, hkcol, hkc, hkr⟩ := hkγ
  -- facts at nodes of `J_β`
  have hfixed : ∀ s ∈ (S.h γ).listed, s ∈ S.J β →
      s ∈ (S.hc β γ).listed ∧ s ∈ (k γ).listed := by
    intro s hs hsJ
    have h1 : s ∈ (S.hc β γ).listed := by rw [hc_listed]; exact ⟨hs, hsJ⟩
    exact ⟨h1, hkl h1⟩
  have hheight : (u γ).height = (S.hc β γ).height := by
    rw [hu_def, refC_height, hc_height]
  refine glueC_le_u_at hkm hum hh hγ h0 ?_ ?_ ?_
  · -- agreement below the height of `u`
    intro t ht htk ξ hξ
    obtain ⟨s, hs, hsν, rfl⟩ := hlist γ t ht
    by_cases hsJ : s ∈ S.J β
    · rw [hρJ s hsJ] at htk ⊢
      rw [hu_def, refC_seq_fix S hρJ hsJ, hks s (hfixed s hs hsJ).1 ξ (hheight ▸ hξ), hc_seq,
        ite_eq_left hsJ]
    · exact absurd htk (hmoved γ s hs hsν hsJ)
  · -- copies agree on the new interval
    intro t ht t' ht' hpred ξ hξ hξk
    obtain ⟨s, hs, hsν, rfl⟩ := hlist γ t ht
    obtain ⟨s', hs', hs'ν, rfl⟩ := hlist γ t' ht'
    by_cases hsJ : s ∈ S.J β <;> by_cases hs'J : s' ∈ S.J β
    · rw [hρJ s hsJ, hρJ s' hs'J] at hpred ⊢
      rw [glueD_seq_of_mem (hfixed s hs hsJ).2, glueD_seq_of_mem (hfixed s' hs' hs'J).2]
      exact hkc s (hfixed s hs hsJ).1 s' (hfixed s' hs' hs'J).1 hpred ξ (hheight ▸ hξ) hξk
    · exfalso
      have hγβ := eq_of_listed S hs' hs'ν hs'J
      subst hγβ
      have hsD := (Comp.entry_facts S.h_mem γ).1 hs
      have hs'D := (Comp.entry_facts S.h_mem γ).1 hs'
      have hfix' : ∀ n ∈ s'.pred, ρ.toEquiv n = n := fun n hn =>
        hρJ n (Dlt_subset_J S _ (Comp.pred_subset_Dlt hs'D hn))
      have hp' : (ρ.toEquiv s').pred = s'.pred := by
        rw [PRelab.pred_map_of_mem hρ (Comp.D_subset_Dlt_succ _ hs'D |> Comp.Dlt_mono le_top)]
        exact (Set.image_congr (g := id) fun n hn => hfix' n hn).trans (Set.image_id _)
      rw [hρJ s hsJ, hp'] at hpred
      exact hs'J (Or.inl (copy_mem_I S h0 hsD hs'D hpred (mem_I_of_J S hsD hsJ)))
    · exfalso
      have hγβ := eq_of_listed S hs hsν hsJ
      subst hγβ
      have hsD := (Comp.entry_facts S.h_mem γ).1 hs
      have hs'D := (Comp.entry_facts S.h_mem γ).1 hs'
      have hfix : ∀ n ∈ s.pred, ρ.toEquiv n = n := fun n hn =>
        hρJ n (Dlt_subset_J S _ (Comp.pred_subset_Dlt hsD hn))
      have hp : (ρ.toEquiv s).pred = s.pred := by
        rw [PRelab.pred_map_of_mem hρ (Comp.D_subset_Dlt_succ _ hsD |> Comp.Dlt_mono le_top)]
        exact (Set.image_congr (g := id) fun n hn => hfix n hn).trans (Set.image_id _)
      rw [hρJ s' hs'J, hp] at hpred
      exact hsJ (Or.inl (copy_mem_I S h0 hs'D hsD hpred.symm (mem_I_of_J S hs'D hs'J)))
    · rw [glueD_seq_of_not_mem (hmoved γ s hs hsν hsJ),
        glueD_seq_of_not_mem (hmoved γ s' hs' hs'ν hs'J), hblank γ _ ξ hξ, hblank γ _ ξ hξ]
  · -- rule (ii)
    intro hp
    unfold posRules
    refine forces_iInf.2 fun F' => forces_iInf.2 fun hF' => forces_iInf.2 fun ts =>
      forces_iInf.2 fun ξs => forces_iInf.2 fun hN => ?_
    rw [hu_def, refC_colors] at hF'
    obtain ⟨F, ⟨hFh, hFν⟩, rfl⟩ := hF'
    rw [CCode.dim_map] at hN
    -- the slots are at fixed nodes listed by `k`
    have hslot : ∀ i ∈ F.dim, ts i ∈ (S.h γ).listed ∧ ts i ∈ S.J β := by
      intro i hi
      obtain ⟨ht, hlo, -, hne⟩ := hN.1 i hi
      obtain ⟨s, hs, hsν, he⟩ := hlist γ (ts i) ht
      by_cases hsJ : s ∈ S.J β
      · rw [he, hρJ s hsJ]
        exact ⟨hs, hsJ⟩
      · exfalso
        apply hne
        rw [he, glueD_seq_of_not_mem (hmoved γ s hs hsν hsJ)]
        exact hblank γ _ _ hlo
    have hcodes : ∀ i ∈ F.dim, tupleCodes (glueD (k γ) (u γ)) ts ξs i = tupleCodes (k γ) ts ξs i := by
      intro i hi
      simp only [tupleCodes]
      rw [glueD_seq_of_mem (hfixed _ (hslot i hi).1 (hslot i hi).2).2]
    have hcong : memF wordAtom (F.map ρ)
        (fun i => codeBits (tupleCodes (glueD (k γ) (u γ)) ts ξs i) : ℕ → Bits (PG spec γ)) =
        memF wordAtom (F.map ρ) (fun i => codeBits (tupleCodes (k γ) ts ξs i)) := by
      refine memF_congr wordAtom fun i hi => ?_
      rw [CCode.dim_map] at hi
      rw [hcodes i hi]
    rw [hcong]
    have hNk : ∀ x : Datum, x.listed = (S.h γ).listed ∩ S.J β ∨
        x.listed = (S.h γ).listed ∩ S.J (β.succ : WithTop Th) → x.height = (S.h γ).height →
        NewSlots (k γ) x F.dim ts ξs := by
      intro x hxl hxh
      refine ⟨fun i hi => ?_, hN.2⟩
      obtain ⟨-, hlo, hhi, hne⟩ := hN.1 i hi
      refine ⟨?_, ?_, hhi, ?_⟩
      · rcases hxl with hxl | hxl <;> rw [hxl]
        · exact (hslot i hi)
        · exact ⟨(hslot i hi).1, S.J_mono (Th.coe_le_coe.2 (Th.lt_succ β).le) (hslot i hi).2⟩
      · rw [hxh, ← refC_height S γ (ρ := ρ) (β := β)]
        exact hlo
      · rwa [glueD_seq_of_mem (hfixed _ (hslot i hi).1 (hslot i hi).2).2] at hne
    by_cases hFJ : F.nodes ⊆ S.J β
    · -- a color of `h^β`: avoided since `k ≤ h^β`
      rw [CCode.map_eq_self ρ fun n hn => hρJ n (hFJ hn)]
      have hFβ : F ∈ (S.hc β γ).colors := by rw [hc_colors]; exact ⟨hFh, hFJ⟩
      have hkr' := forces_iInf.1 (forces_iInf.1 (forces_iInf.1 (forces_iInf.1
        (forces_iInf.1 hkr F) hFβ) ts) ξs) (hNk _ (Or.inl (hc_listed S β γ)) (hc_height S β γ))
      have hqk' := Comp.cle_restrict hγ.le hqk
      exact forces_mono_cle hqk' _ hkr' hp
    · -- (14)
      have hβγ : β < γ := by
        by_contra hle
        apply hFJ
        intro n hn
        have := ((Comp.entry_facts S.h_mem γ).2.2.2 F hFh).2 hn
        exact Dlt_subset_J S _ (Comp.Dlt_mono (Th.coe_le_coe.2 (not_lt.1 hle)) this)
      have hFν' : F ∈ (S.hc (β.succ : WithTop Th) γ).colors := by
        rw [hc_colors]; exact ⟨hFh, hFν⟩
      exact goal γ hβγ hγ h0 hp hstep F hFν' hFJ ts ξs
        (hNk _ (Or.inr (hc_listed S _ γ)) (hc_height S _ γ))

end Order

end

end Succ

end OCA
