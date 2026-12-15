import OCA.Sec5.Setting
import OCA.Sec6.CodeCount
import OCA.Lemma2

/-!
# «证明的准备», first kind: the question `quotQ` is dense

For a `T` layer `γ`, a downward closed `J₀ ⊆ D_{<γ}` and a color code `F`, below every condition
of `C_γ` there is one deciding, for every finite Cohen word `a` on the nodes of `F` outside `J₀`, a
`J₀`-code `W a` of the color (2) of `F` for `a` over `S[J₀]` (`QuotValid`).  The codes come from
`OCA.Sec6.exists_quot_witness` (stated for `C_γ * S_γ` built from `spec`), transported to the
two-step forcing built from `Layers.Hs γ` (`agree_Hs`); the countably many words are handled one
after the other by the countable closure of `C_γ`.
-/

namespace OCA

open Classical Transport

noncomputable section

namespace Sec5

/-- `memC` read in the two-step forcing built from `spec`. -/
theorem roMap_memC_spec (γ : Th) (F : CCode) (x : ℕ → PCode) :
    roMap (pgIso (agree_Hs γ)) (memC γ F x) = (memF wordAtom F (fun i => codeBits (x i))).val := by
  unfold memC
  rw [← val_bmap, bmap_memF]
  simp only [image_wordAtom, mapBits_codeBits]

theorem forcesP_iff_spec {γ : Th} {c : Cond} {w : Word} {F : CCode} {x : ℕ → PCode} :
    ForcesP γ c w (memC γ F x) ↔ ∃ h : (c, w) ∈ PSet spec (cliqueVal spec) γ γ,
      (⟨(c, w), h⟩ : PG spec γ) ⊩ (memF wordAtom F (fun i => codeBits (x i))).val := by
  constructor
  · rintro ⟨h, hf⟩
    have := (forces_roMap_apply (pgIso (agree_Hs γ)) _ ⟨(c, w), h⟩).2 hf
    rw [roMap_memC_spec] at this
    exact ⟨_, this⟩
  · rintro ⟨h, hf⟩
    have h' : (c, w) ∈ PSet (Layers.Hs γ) (cliqueVal (Layers.Hs γ)) γ γ :=
      ((pgIso (agree_Hs γ)).symm ⟨(c, w), h⟩).mem
    refine ⟨h', (forces_roMap_apply (pgIso (agree_Hs γ)) (memC γ F x) ⟨(c, w), h'⟩).1 ?_⟩
    rw [roMap_memC_spec]
    exact hf

theorem le_merge_of_le {w b a : Word} (hb : w ≤ b) (ha : w ≤ a) : w ≤ b.merge a := by
  rw [Word.le_def] at hb ha ⊢
  refine ⟨fun i => ?_, fun r n => ?_⟩
  · rw [L1.merge_str]
    split_ifs
    · exact hb.1 i
    · exact ha.1 i
  · rw [L1.merge_fin]
    exact Finset.union_subset (hb.2 r n) (ha.2 r n)

theorem quotValid_of_WProp {γ : Th} {J₀ : Set Node} {F : CCode} {a : Word} {q' : Cond}
    {W : CCode} (hW : Sec6.WProp γ J₀ F a q' W) : QuotValid γ J₀ F a W q' := by
  intro c' hc' b hb x hx hpair hforce
  have hpair' : (c', b) ∈ PSet spec (cliqueVal spec) γ γ :=
    ((pgIso (agree_Hs γ)) ⟨(c', b), hpair⟩).mem
  obtain ⟨hm, hfm⟩ := forcesP_iff_spec.1 hforce
  let cB : PG spec γ := ⟨(c', b), hpair'⟩
  have hcB : cB ⊩ ((BForm.meets (wordAtom a : Set (PG spec γ))).val ⇨
      (memF wordAtom F (fun i => codeBits (x i))).val) := by
    refine forces_himp.2 fun e he hea => forces_of_dense fun e' he' => ?_
    have h1 := hea.mono he'
    rw [BForm.val_meets] at h1
    obtain ⟨e'', he'', a', ha', he''a⟩ := forces_iSup_ι.1 h1 e' le_rfl
    refine ⟨e'', he'', hfm.mono ?_⟩
    have h2 : e'' ≤ cB := he''.trans (he'.trans he)
    exact ⟨h2.1, le_merge_of_le h2.2 (he''a.2.trans ha')⟩
  exact forcesP_iff_spec.2 ⟨hpair', hW.2.2.2.2 cB hc' hb x hx hcB⟩

/-- The witnesses of the first kind are decided densely. -/
theorem quotQ_dense' {γ : Th} (hγ : γ.IsT) {J₀ : Set Node} (hJ₀ : DownClosed J₀)
    (hJ₀γ : J₀ ⊆ Dlt γ) {F : CCode} (hF : F.Ctbl) (hFw : ∀ w ∈ F.words, w.Fin)
    (_hFd : F.nodes ⊆ Dlt γ) : (quotQ γ J₀ F).Dense := by
  intro q hq
  have h2 : CCCin (γ : WithTop Th) (γ : WithTop Th) := fun A => lemma2_ccc (γ : WithTop Th) A
  have hγ0 : Th.zero < γ := lt_of_le_of_ne (Th.zero_le γ) (Th.ne_zero_of_isT hγ).symm
  let L : Set Node := {n | n ∈ F.nodes ∧ n ∉ J₀ ∧ n.IsCohen}
  have hLc : L.Countable := (Sec6.ccode_nodes_countable hF hFw).mono fun _ h => h.1
  have hext : extraWords F J₀ ⊆ Sec6.CohW L := by
    rintro a ⟨ha1, ha2, ha3⟩
    refine ⟨ha1, fun n hn => ⟨(ha2 hn).1, (ha2 hn).2, ?_⟩, ha3⟩
    rcases hn with ⟨i, rfl, -⟩ | ⟨k, hk⟩
    · trivial
    · exact absurd (ha3 n k) hk
  have hEc : (extraWords F J₀).Countable := (Sec6.CohW_countable hLc).mono hext
  have hEne : (extraWords F J₀).Nonempty := by
    have h0 := Sec6.empty_mem_CohW (∅ : Set Node)
    exact ⟨Word.empty, h0.1, fun n hn => (h0.2.1 hn).elim, h0.2.2⟩
  obtain ⟨e, he⟩ := hEc.exists_eq_range hEne
  have heE : ∀ n, e n ∈ extraWords F J₀ := fun n => by rw [he]; exact ⟨n, rfl⟩
  obtain ⟨r, hr, hall⟩ := countably_closed_meet (countablyClosed_C γ) ⟨q, hq⟩
    (fun n => {r : C γ | ∃ W, CodeOK W J₀ F.dim ∧ QuotValid γ J₀ F (e n) W r.val})
    (fun n r _ => by
      obtain ⟨q', hq', W, hW⟩ := Sec6.exists_quot_witness h2 hJ₀γ hJ₀ F (e n)
        (Sec6.cohen_free hγ0 hJ₀ (L := L) (Set.disjoint_right.2 fun _ h => h.2.1)
          (fun _ h => h.2.2) (hext (heE n))) r.val r.mem
      obtain ⟨hq'1, _, hle⟩ := hq'
      exact ⟨⟨q', hq'1⟩, hle, W, ⟨hW.2.2.2.1, hW.1, hW.2.1, hW.2.2.1⟩, quotValid_of_WProp hW⟩)
    (fun n r r' hr' hD => by
      obtain ⟨W, hW1, hW2⟩ := hD
      exact ⟨W, hW1, fun c' hc' => hW2 c' (cle_trans hc' ⟨r'.mem, r.mem, hr'⟩)⟩)
  choose Wn hWn using hall
  let Wf : Word → CCode := fun a =>
    if h : ∃ n, e n = a then Wn (Nat.find h) else ColorCode.tree ∅ ∅
  refine ⟨r.val, Wf, ⟨r.mem, hq, hr⟩, ⟨r.mem, fun a ha => ?_⟩, hEc.image _⟩
  have h : ∃ n, e n = a := by
    have : a ∈ Set.range e := by rw [← he]; exact ha
    exact this
  have hWf : Wf a = Wn (Nat.find h) := dif_pos h
  rw [hWf]
  have := hWn (Nat.find h)
  rw [Nat.find_spec h] at this
  exact this

end Sec5

end

end OCA
