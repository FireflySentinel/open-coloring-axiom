import OCA.Completion.SuccN
import OCA.Completion.Steps
import OCA.Construction.Perm

/-!
# §6.4: the successor step at a clique forcing

`succStep`: for a positive stage `β` of `M` below `α`, below every `p ≤ h^β` there are `q ≤ p` and a
permutation `ρ` fixing `J_β` with `q ≤ ρ h^{β+1}`.

A second countable model `N ∋ M, h, p, …` gives `k ≤ p` of height `ζ = N ∩ ω₁` at `β`; `ρ` sends
the nodes of `M ∩ (D(β) ∖ I)` to copies not listed in `k`, and `q` includes the data of `ρ h^{β+1}`
at the heights of `k` (`glue_le_ref`).  At a later stage `γ` (`goal_at`) the comparison map `u`
(`refQ`) and the bound `τ < ζ` of (17) (`tauQ`) come from `N`, the hypothesis of Lemma 5.1 from
the codes in `M` (`avoid_at`), and the deciding antichains for `uF` and `ρF` from (16) and (11)
(`V2.map`, `V2.of_dense`); `fresh_avoid` concludes.
-/

namespace OCA

namespace Succ

open Classical Transport

noncomputable section

attribute [local instance] Pair.wordTop

/-- The questions used by the successor step in the model `M`. -/
def kinds : Set Comp.QFam := {qAnti, qGam}

theorem kinds_countable : kinds.Countable := ((Set.finite_singleton _).insert _).countable

variable {𝒬 : Set Comp.QFam}

/-- `J^γ_β`. -/
abbrev Jg (S : Comp.Setting 𝒬) (β γ : Th) : Set Node := S.J β ∩ Dlt γ

/-! ## A color of `h^{β+1}` at a later stage -/

/-- The facts about a color `F` of `h^{β+1}` at `γ > β`: `F ∈ M`, and `L = F.nodes ∖ J` is a
countable set of nodes of `D(β)`. -/
structure LData (S : Comp.Setting 𝒬) (β γ : Th) (F : CCode) : Prop where
  γM : γ ∈ S.M.lay
  FM : F ∈ S.M.codes
  FA : Layers.ColorOK γ F
  Fν : F.nodes ⊆ S.J (β.succ : WithTop Th)
  Jd : DownClosed (Jg S β γ)
  DJ : Dlt β ⊆ Jg S β γ
  L : F.nodes \ Jg S β γ ⊆ D β
  JL : Disjoint (Jg S β γ) (F.nodes \ Jg S β γ)
  Lc : (F.nodes \ Jg S β γ).Countable
  FJ : F.nodes ⊆ Jg S β γ ∪ (F.nodes \ Jg S β γ)
  U : Jg S β γ ∪ F.nodes = Jg S β γ ∪ (F.nodes \ Jg S β γ)
  JM : Comp.Obj.nset (Jg S β γ) ∈ S.M.carrier

theorem lData (S : Comp.Setting 𝒬) {β γ : Th} (hβ : S.IsCut (β : WithTop Th)) (hβγ : β < γ)
    (hγα : (γ : WithTop Th) < S.α) (hγ0 : ¬ γ.IsZero) {F : CCode}
    (hF : F ∈ (S.hc (β.succ : WithTop Th) γ).colors) : LData S β γ F := by
  rw [hc_colors] at hF
  obtain ⟨hFh, hFν⟩ := hF
  have hne : S.h γ ≠ Datum.empty := fun he => by rw [he] at hFh; exact hFh
  have hγM := (S.h_supp hne).1
  obtain ⟨-, -, hcol⟩ := S.h_pos hγ0 hγα hγM
  rw [hcol] at hFh
  have hJd : DownClosed (Jg S β γ) := Comp.DownClosed.inter (S.J_down β) (Comp.Dlt_downClosed γ)
  have hDJ : Dlt β ⊆ Jg S β γ :=
    Set.subset_inter (Dlt_subset_J S β) (Comp.Dlt_mono (Th.coe_le_coe.2 hβγ.le))
  refine ⟨hγM, hFh.1, hFh.2, hFν, hJd, hDJ, fun n hn => ?_, disjoint_sdiff_self_right, ?_, ?_, ?_, ?_⟩
  · exact mem_D_of_J_succ S (hFν hn.1) fun h => hn.2 ⟨h, hFh.2.2.1 hn.1⟩
  · refine Set.Countable.mono Set.sdiff_subset ?_
    show (⋃ w ∈ F.words, w.supp).Countable
    exact (Comp.ccode_words_countable hFh.2.2.2.1).biUnion fun w hw =>
      (Comp.word_supp_finite (hFh.2.2.2.2 w hw)).countable
  · exact fun n hn => by
      by_cases h : n ∈ Jg S β γ
      · exact Or.inl h
      · exact Or.inr ⟨hn, h⟩
  · rw [Set.union_sdiff_self]
  · exact S.M.nset_inter_mem (S.M.nset_union_mem S.I_mem hβ.2) hγM

/-- The codes of the tuple at the retained nodes are supported by `I ∩ D_{<γ} ⊆ J^γ_β`. -/
theorem slots_facts (S : Comp.Setting 𝒬) {β γ : Th} (hβγ : β < γ) {k : Cond}
    (hk : k ∈ Cs S.α) {d : Finset ℕ} {ts : ℕ → Node} {ξs : ℕ → Om1}
    (hN : NewSlots (k γ) (S.hc (β.succ : WithTop Th) γ) d ts ξs) :
    NewSlots (k γ) (S.hc β γ) d ts ξs ∧ ∀ i, (Comp.zt (k γ) d ts ξs i).nodes ⊆ Jg S β γ := by
  have hI : ∀ i ∈ d, ts i ∈ (S.h γ).listed ∧ ts i ∈ S.I := by
    intro i hi
    have h1 := (hN.1 i hi).1
    rw [hc_listed] at h1
    refine ⟨h1.1, ?_⟩
    have hD := (Comp.entry_facts S.h_mem γ).1 h1.1
    rcases h1.2 with h | h
    · exact h
    · have h2 := (Comp.mem_Dlt_iff hD).1 h
      exact absurd (Th.coe_lt_succ_iff.1 h2) (not_le.2 hβγ)
  refine ⟨⟨fun i hi => ?_, hN.2⟩, fun i => ?_⟩
  · obtain ⟨-, h2, h3, h4⟩ := hN.1 i hi
    rw [hc_listed, hc_height]
    rw [hc_height] at h2
    exact ⟨⟨(hI i hi).1, Or.inl (hI i hi).2⟩, h2, h3, h4⟩
  · exact (S.zt_nodes hk (fun i hi => ⟨(Comp.entry_facts S.h_mem γ).1 (hI i hi).1, (hI i hi).2⟩)
      i).trans (Set.inter_subset_inter_left _ (Set.subset_union_left))

/-! ## The hypothesis of Lemma 5.1 -/

/-- The tuple of `k` avoids every member of `Γ(p, uF)` for the `p` below `η`: the codes chosen in
`M` name these members below `k|γ ≤ u(h|γ)`, and they are colors of `h^β ≥ k`. -/
theorem avoid_at (S : Comp.Setting 𝒬) (hQ : qGam ∈ 𝒬) {β γ : Th} (hβ0 : ¬ β.IsZero)
    (hβ : S.IsCut (β : WithTop Th)) (hβγ : β < γ) (hγα : (γ : WithTop Th) < S.α)
    (hγ0 : ¬ γ.IsZero) {k : Cond} (hk : Cle S.α k (S.hc β)) {u : NodeEquiv}
    (hu : Moves (Jg S β γ) u) (hkγ : k.restrict γ ∈ Cs (γ : WithTop Th))
    (hku : Cle (γ : WithTop Th) (k.restrict γ) ((S.h.restrict γ).map u)) {F : CCode}
    (hF : F ∈ (S.hc (β.succ : WithTop Th) γ).colors) {ts : ℕ → Node} {ξs : ℕ → Om1}
    (hN : NewSlots (k γ) (S.hc (β.succ : WithTop Th) γ) F.dim ts ξs) :
    (pairE (J := Jg S β γ) hkγ) ⊩ Pair.avoidGamma
      (Pair.Kc (J := Jg S β γ) hβγ (F.nodes \ Jg S β γ) u.toEquiv) F.dim
      (MvN hβγ hβ0 (lData S hβ hβγ hγα hγ0 hF).Jd (lData S hβ hβγ hγα hγ0 hF).DJ
        (lData S hβ hβγ hγα hγ0 hF).L (lData S hβ hβγ hγα hγ0 hF).JL hu F) S.η
      (fun i => (Comp.zt (k γ) F.dim ts ξs i).bits Pair.pjAtom) := by
  have hd := lData S hβ hβγ hγα hγ0 hF
  set J := Jg S β γ with hJdef
  set L := F.nodes \ J with hLdef
  obtain ⟨W, hW⟩ := gam_codes S hQ hd.γM hγα hβ.2 hd.JM hd.FM hd.Lc hβγ hβ0 hd.Jd hd.DJ hd.L hd.JL
  obtain ⟨hN', hz⟩ := slots_facts S hβγ hk.1 hN
  refine Pair.avoidGamma_of_codes (K := Pair.Kc (J := J) hβγ L u.toEquiv) (q := k.restrict γ) W
    (fun p (j : Pair.Spec L) hp => ?_) (Pair.forces_condIn_of (Comp.cle_refl hkγ))
    (fun p (j : Pair.Spec L) hp => ?_)
  · have h1 := (hW p hp j).2
    have h2 := Pair.names_Gamma_map (hβγ := hβγ) hβ0 hd.DJ (Set.injOn_id L)
      (by rw [Set.image_id]; exact hd.L) hd.Jd (by rw [Set.image_id]; exact hd.JL) hu.relab hu.fix
      h1.nodes h1.names (fun i => (Comp.zt (k γ) F.dim ts ξs i).bits Pair.pjAtom)
    exact inf_eq_of_le h2 (condIn_mono hku)
  · obtain ⟨hWM, hNam⟩ := hW p hp j
    obtain ⟨-, -, hcol⟩ := S.h_pos hγ0 hγα hd.γM
    have hWc : W p j ∈ (S.hc β γ).colors := by
      rw [hc_colors, hcol]
      refine ⟨⟨hWM, ?_, hNam.nodes.trans Set.inter_subset_right, hNam.ctbl, hNam.fin⟩,
        hNam.nodes.trans Set.inter_subset_left⟩
      rw [hNam.dim]
      exact hd.FA.1
    have hN'' : NewSlots (k γ) (S.hc β γ) (W p j).dim ts ξs := by rw [hNam.dim]; exact hN'
    obtain ⟨hm, hav⟩ := Layers.avoid_of_cle hγ0 hγα hk hWc hN''
    have hzt : (memF (wordAtom : Word → Set (PG spec γ)) (W p j)
        fun i => codeBits (tupleCodes (k γ) ts ξs i)) =
        memF wordAtom (W p j) fun i => codeBits (Comp.zt (k γ) F.dim ts ξs i) :=
      (Comp.memF_zt (d := F.dim) wordAtom (W p j) (k γ) ts ξs hNam.dim).symm
    rw [hzt] at hav
    have h1 := (forces_not_memF_loc hd.Jd hNam.nodes hz).1 hav
    have he : projPJ hd.Jd (⟨(k.restrict γ, Word.empty), hm⟩ : PG spec γ) = pairE (J := J) hkγ :=
      Subtype.ext (Fac.PT.ext' (by rw [projPJ_val]; show (_, Word.empty.restrict J) = _; rw [Word.restrict_empty]; rfl))
    rw [he] at h1
    exact h1

/-! ## Goal (14) at a later stage -/

section Goal

variable (S : Comp.Setting 𝒬) {𝒬' : Set Comp.QFam} (T : Comp.Setting 𝒬')

/-- What is needed of the second model `N`, its limit condition `k = T.h`, and of `ρ`. -/
structure NData (β : Th) (ρ : NodeEquiv) : Prop where
  shorter : S.Shorter
  kinds : kinds ⊆ 𝒬
  nkinds : nKinds ⊆ 𝒬'
  α : T.α = S.α
  M_sub : S.M.carrier ⊆ T.M.carrier
  h_mem : Comp.Obj.cond S.h ∈ T.M.carrier
  hβ_mem : Comp.Obj.cond (S.hc β) ∈ T.M.carrier
  J_mem : Comp.Obj.nset (S.J β) ∈ T.M.carrier
  η_mem : Comp.Obj.om S.η ∈ T.M.carrier
  blank_mem : Comp.Obj.pcode (⟨∅⟩ : PCode) ∈ T.M.carrier
  β0 : ¬ β.IsZero
  cut : S.IsCut (β : WithTop Th)
  βα : (β : WithTop Th) < S.α
  k_le : Cle S.α T.h (S.hc β)
  relab : Relab ρ
  fix : ∀ n ∈ S.J β, ρ.toEquiv n = n
  fresh : ∀ t ∈ (S.h β).listed, t ∉ S.J β → ρ.toEquiv t ∉ (T.h β).listed

variable {S T}

/-- (16): the comparison map `u` fixing `J^γ_β`, in `N`, with `k|γ ≤ u(h|γ)`. -/
theorem NData.ref {β : Th} {ρ : NodeEquiv} (H : NData S T β ρ) {γ : Th} (hγM : γ ∈ S.M.lay)
    (hγα : (γ : WithTop Th) < S.α) :
    ∃ u : NodeEquiv, Comp.Obj.any u ∈ T.M.carrier ∧ Moves (Jg S β γ) u ∧
      Cle (γ : WithTop Th) (T.h.restrict γ) ((S.h.restrict γ).map u) := by
  have hγT : Comp.Obj.lay (γ : WithTop Th) ∈ T.M.carrier := H.M_sub hγM
  have hps : ∀ x ∈ [Comp.Obj.lay (γ : WithTop Th), Comp.Obj.cond (S.h.restrict γ),
      Comp.Obj.cond ((S.hc β).restrict γ), Comp.Obj.nset (Jg S β γ)], x ∈ T.M.carrier := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨hγT, ?_, ?_, T.M.nset_inter_mem H.J_mem hγT⟩
    · have := T.M.res_mem H.h_mem hγT
      rwa [Comp.Cond.res_coe] at this
    · have := T.M.res_mem H.hβ_mem hγT
      rwa [Comp.Cond.res_coe] at this
  have hlev : (γ : WithTop Th) ≤ T.α := by rw [H.α]; exact hγα.le
  obtain ⟨i, u, huN, hgood⟩ := T.good.meets qRef (H.nkinds (Or.inr (Or.inl rfl))) _ hps hlev
    (ref_dense S H.shorter hγM hγα H.cut)
  have hres : Comp.Cond.res (T.g i) (γ : WithTop Th) = (T.g i).restrict γ :=
    Comp.Cond.res_coe _ _
  have hg : (T.g i).restrict γ ∈ (refQ γ (S.h.restrict γ) ((S.hc β).restrict γ)
      (Jg S β γ)).good u := by
    rw [← hres]
    exact hgood
  have hki : Cle (γ : WithTop Th) (T.h.restrict γ) ((T.g i).restrict γ) := by
    have h1 := T.h_le i
    rw [H.α] at h1
    exact Comp.cle_restrict hγα.le h1
  refine ⟨u, huN rfl, ?_⟩
  rcases hg.2 with hinc | ⟨hu, hle⟩
  · exact absurd (Comp.cle_restrict hγα.le H.k_le) (hinc _ hki)
  · exact ⟨hu, cleT hki hle⟩

/-- (17): a bound `τ < ζ` at `k|γ`, in `N`. -/
theorem NData.bound {β : Th} {ρ : NodeEquiv} (H : NData S T β ρ) {γ : Th} (hβγ : β < γ)
    (hγα : (γ : WithTop Th) < S.α) (hγ0 : ¬ γ.IsZero) {u : NodeEquiv}
    (huN : Comp.Obj.any u ∈ T.M.carrier) (hu : Moves (Jg S β γ) u)
    (hku : Cle (γ : WithTop Th) (T.h.restrict γ) ((S.h.restrict γ).map u)) {F : CCode}
    (hF : F ∈ (S.hc (β.succ : WithTop Th) γ).colors) {ts : ℕ → Node} {ξs : ℕ → Om1}
    (hN : NewSlots (T.h γ) (S.hc (β.succ : WithTop Th) γ) F.dim ts ξs) :
    ∃ τ, τ < T.η ∧ S.η < τ ∧ Pair.condIn γ (Jg S β γ) (T.h.restrict γ) ≤
      Bnd hβγ H.β0 (lData S H.cut hβγ hγα hγ0 hF).Jd (lData S H.cut hβγ hγα hγ0 hF).DJ
        (lData S H.cut hβγ hγα hγ0 hF).L (lData S H.cut hβγ hγα hγ0 hF).JL hu F
        (Comp.zt (T.h γ) F.dim ts ξs) S.η τ := by
  have hd := lData S H.cut hβγ hγα hγ0 hF
  have hkm : T.h ∈ Cs S.α := H.k_le.1
  have hkγ : T.h.restrict γ ∈ Cs (γ : WithTop Th) := Comp.restrict_mem_Cs hkm hγα.le
  set z := Comp.zt (T.h γ) F.dim ts ξs with hzdef
  -- the parameters
  set n := F.dim.sup id + 1 with hn
  have hz0 : ∀ i, n ≤ i → z i = ⟨∅⟩ := by
    intro i hi
    have hid : i ∉ F.dim := fun h => by
      have := Finset.le_sup (f := id) h
      simp only [id] at this
      omega
    rw [hzdef, Comp.zt, ite_eq_right hid]
  have hzN : ∀ i, Comp.Obj.pcode (z i) ∈ T.M.carrier := by
    intro i
    rw [hzdef, Comp.zt]
    split_ifs with hi
    · obtain ⟨-, -, -, hne⟩ := hN.1 i hi
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hne
      rw [tupleCodes, hy]
      exact T.h_seq_mem hy
    · exact H.blank_mem
  let ps : List Comp.Obj := Comp.Obj.lay (γ : WithTop Th) :: Comp.Obj.lay (β : WithTop Th) ::
    Comp.Obj.nset (Jg S β γ) :: Comp.Obj.ccode F :: Comp.Obj.om S.η :: Comp.Obj.any u ::
    tupList z n
  have hps : ∀ x ∈ ps, x ∈ T.M.carrier := by
    have hl : ∀ x ∈ tupList z n, x ∈ T.M.carrier := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact hzN i
    simp only [ps, List.mem_cons, forall_eq_or_imp]
    exact ⟨H.M_sub hd.γM, H.M_sub H.cut.2, H.M_sub hd.JM, H.M_sub hd.FM, H.η_mem, huN, hl⟩
  have hqeq : qTau ps = tauQ γ β (Jg S β γ) F S.η u z := by
    show tauQ γ β (Jg S β γ) F S.η (asNE (Comp.Obj.any u)) (tupOf (tupList z n)) = _
    rw [asNE_any, tupOf_tupList hz0]
  have hmeets : ∃ i, ∃ τ : Om1, Comp.Obj.om τ ∈ T.M.carrier ∧
      (T.g i).restrict γ ∈ (tauQ γ β (Jg S β γ) F S.η u z).good τ := by
    have hlev : (qTau ps).lev ≤ T.α := by
      rw [hqeq, H.α]
      exact hγα.le
    have hdd : (qTau ps).Dense := by rw [hqeq]; exact tau_dense _ _ _ _ _ _ _
    have h := T.good.meets qTau (H.nkinds (Or.inr (Or.inr rfl))) ps hps hlev hdd
    rw [hqeq] at h
    obtain ⟨i, τ, hτ, hgood⟩ := h
    refine ⟨i, τ, hτ rfl, ?_⟩
    have hg : Comp.Cond.res (T.g i) (γ : WithTop Th) ∈ (tauQ γ β (Jg S β γ) F S.η u z).good τ :=
      hgood
    rwa [Comp.Cond.res_coe] at hg
  obtain ⟨i, τ, hτN, hgood⟩ := hmeets
  have hki : Cle (γ : WithTop Th) (T.h.restrict γ) ((T.g i).restrict γ) := by
    have h1 := T.h_le i
    rw [H.α] at h1
    exact Comp.cle_restrict hγα.le h1
  have hτη : τ < T.η := by
    have h1 : τ ∈ T.M.om := hτN
    rw [T.om_eq] at h1
    exact h1
  rcases hgood.2 hβγ H.β0 hd.Jd hd.DJ hd.L hd.JL hu with ⟨hτ, hle⟩ | hno
  · exact ⟨τ, hτη, hτ, Bnd_mono hki hle⟩
  · exfalso
    have hav := avoid_at S (H.kinds (Or.inr rfl)) H.β0 H.cut hβγ hγα hγ0 H.k_le hu hkγ hku hF hN
    obtain ⟨q', hq', τ', hτ', hle⟩ := exists_bound (hu := hu) hd.Lc hkγ hav
    exact hno q' (cleT hq' hki) τ' hτ' hle

/-- The deciding families for `F` on `J ∪ L`, chosen in `M` and valid below `h|γ`. -/
theorem anti_at (hQ : qAnti ∈ 𝒬) {β γ : Th} {F : CCode} (hd : LData S β γ F)
    (hγα : (γ : WithTop Th) < S.α) :
    ∃ 𝒜 : Stem → Set (Word × Bool), ∀ σ,
      V2 γ (Jg S β γ ∪ (F.nodes \ Jg S β γ)) F σ (𝒜 σ) (S.h.restrict γ) := by
  have hKd : DownClosed (Jg S β γ ∪ F.nodes) := by
    rw [hd.U]
    exact factor_downClosed_union hd.DJ hd.Jd hd.L
  obtain ⟨i, 𝒜, -, hgood⟩ := S.good.meets qAnti hQ [Comp.Obj.lay (γ : WithTop Th),
    Comp.Obj.nset (Jg S β γ), Comp.Obj.ccode F] (S.M.mem3 hd.γM hd.JM hd.FM) hγα.le
    (anti_dense hKd)
  have hres : Comp.Cond.res (S.g i) (γ : WithTop Th) = (S.g i).restrict γ :=
    Comp.Cond.res_coe _ _
  have hg : (S.g i).restrict γ ∈ (antiQ γ (Jg S β γ) F).good 𝒜 := by
    rw [← hres]
    exact hgood
  refine ⟨𝒜, fun σ => ?_⟩
  have h1 := (hg.2 σ).mono (Comp.cle_restrict hγα.le (S.h_le i))
  rwa [hd.U] at h1

/-- The sequences at the moved nodes: `u t` in `k`, `ρ t` in `ρ h^{β+1}`. -/
theorem NData.seqs {β : Th} {ρ : NodeEquiv} (H : NData S T β ρ) {γ : Th} (hβγ : β < γ)
    (_hγα : (γ : WithTop Th) < S.α) {u : NodeEquiv} (hu : Moves (Jg S β γ) u)
    (hku : Cle (γ : WithTop Th) (T.h.restrict γ) ((S.h.restrict γ).map u)) {F : CCode}
    (hd : LData S β γ F) {t : Node} (ht : t ∈ F.nodes \ Jg S β γ) :
    u.toEquiv t ∈ (T.h β).listed ∧ ρ.toEquiv t ∉ (T.h β).listed ∧
      ρ.toEquiv t ∈ (refC S ρ β β).listed ∧
      (∀ ξ, S.η ≤ ξ → (refC S ρ β β).seq (ρ.toEquiv t) ξ = none) ∧
      ∀ ξ, (refC S ρ β β).seq (ρ.toEquiv t) ξ ≠ none →
        (T.h β).seq (u.toEquiv t) ξ = (refC S ρ β β).seq (ρ.toEquiv t) ξ := by
  have htD : t ∈ D β := hd.L ht
  have hβh : (S.h β).listed = {t | t ∈ S.M.nod ∧ t ∈ D β} ∧ (S.h β).height = S.η :=
    ⟨(S.h_pos H.β0 H.βα H.cut.2).1, (S.h_pos H.β0 H.βα H.cut.2).2.1⟩
  have htM : t ∈ S.M.nod := S.M.node_mem_of_ccode hd.FM hd.FA.2.2.1 hd.FA.2.2.2 ht.1
  have hth : t ∈ (S.h β).listed := by rw [hβh.1]; exact ⟨htM, htD⟩
  have htJ : t ∉ S.J β := fun h => ht.2 ⟨h, hd.FA.2.1 ht.1⟩
  have htν : t ∈ S.J (β.succ : WithTop Th) := hd.Fν ht.1
  have hpred : t.pred ⊆ Dlt β := Comp.pred_subset_Dlt htD
  -- codes of `h` at `t` are fixed by permutations fixing `D_{<β}`
  have hfixc : ∀ (v : NodeEquiv), (∀ n ∈ Dlt β, v.toEquiv n = n) → ∀ ξ,
      ((S.h β).seq t ξ).map (PCode.map v) = (S.h β).seq t ξ := by
    intro v hv ξ
    rcases hy : (S.h β).seq t ξ with _ | y
    · rfl
    · simp only [Option.map_some]
      congr 1
      exact PCode.map_eq_self v fun n hn =>
        hv n (hpred ((Comp.entry_facts S.h_mem β).2.2.1 t ξ y hy hn))
  have hρfix : ∀ n ∈ Dlt β, ρ.toEquiv n = n := fun n hn => H.fix n (Or.inr hn)
  have hufix : ∀ n ∈ Dlt β, u.toEquiv n = n := fun n hn => hu.fix n (hd.DJ hn)
  -- `u t` in `k`
  have hle := CLe.le_at hku (Th.coe_lt_coe.2 hβγ) H.β0
  rw [Comp.restrict_lt _ hβγ, Cond.map_apply, Comp.restrict_lt _ hβγ] at hle
  obtain ⟨-, hl, -, hs, -, -, -⟩ := hle
  have hut : u.toEquiv t ∈ ((S.h β).map u).listed := ⟨t, hth, rfl⟩
  have hut' : u.toEquiv t ∈ (T.h β).listed := hl hut
  have huseq : ∀ ξ < S.η, (T.h β).seq (u.toEquiv t) ξ = (S.h β).seq t ξ := by
    intro ξ hξ
    rw [hs _ hut ξ (by rw [Datum.map_height, hβh.2]; exact hξ), Datum.map_seq_apply, hfixc u hufix]
  -- `ρ t` in `ρ h^{β+1}`
  have hρseq : ∀ ξ, (refC S ρ β β).seq (ρ.toEquiv t) ξ = (S.h β).seq t ξ := by
    intro ξ
    rw [refC_apply, Datum.map_seq_apply, hc_seq, ite_eq_left htν, hfixc ρ hρfix]
  have hρblank : ∀ ξ, S.η ≤ ξ → (refC S ρ β β).seq (ρ.toEquiv t) ξ = none := by
    intro ξ hξ
    by_contra hne
    have h1 := ((Comp.entry_facts (refC_mem S H.relab (β := β)) β).2.1 _ ξ hne).2
    rw [refC_height, hβh.2] at h1
    exact absurd h1 (not_lt.2 hξ)
  refine ⟨hut', H.fresh t hth htJ, ?_, hρblank, fun ξ hne => ?_⟩
  · rw [refC_listed]
    exact ⟨t, ⟨hth, htν⟩, rfl⟩
  · have hξ : ξ < S.η := by
      by_contra h
      exact hne (hρblank ξ (not_lt.1 h))
    rw [huseq ξ hξ, hρseq]

/-- **(14) at a later stage.** -/
theorem NData.goal {β : Th} {ρ : NodeEquiv} (H : NData S T β ρ) {γ : Th} (hβγ : β < γ)
    (hγα : (γ : WithTop Th) < S.α) (hγ0 : ¬ γ.IsZero)
    (hq : (glueC T.h (refC S ρ β)).restrict γ ∈ Cs (γ : WithTop Th))
    (hstep : Cle (γ : WithTop Th) ((glueC T.h (refC S ρ β)).restrict γ) ((refC S ρ β).restrict γ))
    {F : CCode} (hF : F ∈ (S.hc (β.succ : WithTop Th) γ).colors) {ts : ℕ → Node} {ξs : ℕ → Om1}
    (hN : NewSlots (T.h γ) (S.hc (β.succ : WithTop Th) γ) F.dim ts ξs) :
    (⟨(glueC T.h (refC S ρ β)).restrict γ, hq⟩ : C (γ : WithTop Th)) ⊩ forcedOneRO spec γ
      (memF wordAtom (F.map ρ) (fun i => codeBits (tupleCodes (T.h γ) ts ξs i))).valᶜ := by
  have hd := lData S H.cut hβγ hγα hγ0 hF
  set J := Jg S β γ with hJdef
  set L := F.nodes \ J with hLdef
  set k := T.h with hkdef
  set q := glueC k (refC S ρ β) with hqdef
  have hkm : k ∈ Cs S.α := H.k_le.1
  have hum : refC S ρ β ∈ Cs S.α := refC_mem S H.relab
  have hhk := refC_height_le S (k := k) (β := β) (ρ := ρ) H.k_le
  have hqk : Cle (γ : WithTop Th) (q.restrict γ) (k.restrict γ) :=
    Comp.cle_restrict hγα.le (glueC_le hkm hum hhk)
  have hkγ : k.restrict γ ∈ Cs (γ : WithTop Th) := Comp.restrict_mem_Cs hkm hγα.le
  -- `ρ` fixes `J`
  have hρM : Moves J ρ := ⟨H.relab, fun n hn => H.fix n hn.1⟩
  -- (16)
  obtain ⟨u, huN, hu, hku⟩ := H.ref hd.γM hγα
  -- (17)
  obtain ⟨τ, hτζ, -, hbd⟩ := H.bound hβγ hγα hγ0 huN hu hku hF hN
  -- the deciding families
  obtain ⟨𝒜, h𝒜⟩ := anti_at (H.kinds (Or.inl rfl)) hd hγα
  have h𝒜u : ∀ σ, V2 γ (J ∪ u.toEquiv '' L) (F.map u) σ (mapQ u (𝒜 σ)) (q.restrict γ) := by
    intro σ
    have h1 := (h𝒜 σ).map hu.relab
    rw [hu.image_union] at h1
    exact h1.mono (cleT hqk hku)
  have hJL : J ∪ L ⊆ S.J (β.succ : WithTop Th) ∩ Dlt γ := by
    refine Set.union_subset (fun n hn => ⟨S.J_mono (Th.coe_le_coe.2 (Th.lt_succ β).le) hn.1, hn.2⟩)
      fun n hn => ⟨hd.Fν hn.1, hd.FA.2.1 hn.1⟩
  have h𝒜ρ : ∀ σ, V2 γ (J ∪ ρ.toEquiv '' L) (F.map ρ) σ (mapQ ρ (𝒜 σ)) (q.restrict γ) := by
    intro σ
    refine V2.of_dense hq fun r hr => ?_
    have hr' : Cle (γ : WithTop Th) r (((S.hc (β.succ : WithTop Th)).restrict γ).map ρ) := by
      rw [Cond.restrict_map]
      exact cleT hr hstep
    obtain ⟨σ', hσ', hag, r', hr'r, hr'h⟩ := S.prefix_real H.shorter hd.γM hγα
      (S.succ_cut H.cut H.βα) H.relab hr'
    refine ⟨r', hr'r, ?_⟩
    have h1 := ((h𝒜 σ).map hσ').mono hr'h
    have hagJL : ∀ n ∈ J ∪ L, σ'.toEquiv n = ρ.toEquiv n := fun n hn => hag n (hJL hn)
    have e1 : σ'.toEquiv '' (J ∪ L) = J ∪ ρ.toEquiv '' L := by
      rw [← hρM.image_union]
      exact Set.image_congr hagJL
    have e2 : F.map σ' = F.map ρ :=
      CCode.map_congr σ' ρ fun n hn => hagJL n (hd.FJ hn)
    have e3 : mapQ σ' (𝒜 σ) = mapQ ρ (𝒜 σ) := mapQ_congr (h𝒜 σ).supp hagJL
    rw [e1, e2, e3] at h1
    exact h1
  -- the sequences at `β`
  have hqβ : q.restrict γ β = q β := Comp.restrict_lt _ hβγ
  have hseq := fun t (ht : t ∈ L) => H.seqs hβγ hγα hu hku hd ht
  have hqu : ∀ t ∈ L, ∀ ξ, (q β).seq (u.toEquiv t) ξ = (k β).seq (u.toEquiv t) ξ :=
    fun t ht ξ => glueD_seq_of_mem (hseq t ht).1 ξ
  have hqρ : ∀ t ∈ L, ∀ ξ, (q β).seq (ρ.toEquiv t) ξ = (refC S ρ β β).seq (ρ.toEquiv t) ξ :=
    fun t ht ξ => glueD_seq_of_not_mem (hseq t ht).2.1 ξ
  have hζ : (q β).height = T.η := by
    show (k β).height = T.η
    rw [hkdef]
    exact (T.h_pos H.β0 (by rw [H.α]; exact H.βα) (H.M_sub H.cut.2)).2.1
  obtain ⟨-, hz⟩ := slots_facts S hβγ hkm hN
  have hpair : ((q.restrict γ, Word.empty) : Cond × Word) ∈
      PSet spec (cliqueVal spec) (γ : WithTop Th) (γ : WithTop Th) := ⟨hq, mem_inS_empty _⟩
  have hfin := fresh_avoid (hβγ := hβγ) (hβ0 := H.β0) (hJd := hd.Jd) (hDJ := hd.DJ) (hL := hd.L)
    (hJL := hd.JL) hu hρM hd.FJ hq h𝒜u h𝒜ρ
    (fun t ht => by
      rw [hqβ]
      exact ⟨Or.inl (hseq t ht).1, Or.inr (hseq t ht).2.2.1⟩)
    (fun t ht ξ _ hne => by
      rw [hqβ] at hne ⊢
      rw [hqu t ht, hqρ t ht]
      rw [hqρ t ht] at hne
      exact (hseq t ht).2.2.2.2 ξ hne)
    (η := S.η) (ζ := T.η) (τ := τ) hτζ.le (by rw [hqβ, hζ])
    (fun t ht ξ hξ _ => by rw [hqβ, hqρ t ht]; exact (hseq t ht).2.2.2.1 ξ hξ)
    hz (Bnd_mono hqk hbd) (x := ⟨(q.restrict γ, Word.empty), hpair⟩)
    (Comp.cle_refl hq) rfl
  rw [forces_forcedOneRO]
  refine ⟨hpair, ?_⟩
  have hzt : (memF (wordAtom : Word → Set (PG spec γ)) (F.map ρ)
      fun i => codeBits (tupleCodes (T.h γ) ts ξs i)) =
      memF wordAtom (F.map ρ) fun i => codeBits (Comp.zt (T.h γ) F.dim ts ξs i) :=
    (Comp.memF_zt (d := F.dim) wordAtom (F.map ρ) (T.h γ) ts ξs (CCode.dim_map _ _)).symm
  rw [hzt]
  exact hfin

end Goal

/-! ## The second model and the step -/

/-- **§6.4: the successor step at a positive stage.** -/
theorem stepAt (S : Comp.Setting 𝒬) (hK : kinds ⊆ 𝒬) (hS : S.Shorter) {β : Th}
    (hβ0 : ¬ β.IsZero) (hβ : S.IsCut (β : WithTop Th)) (hβα : (β : WithTop Th) < S.α) :
    S.StepAt β := by
  intro p hp
  have hpm : p ∈ Cs S.α := hp.1
  -- the second model `N`
  let P : Set Comp.Obj := S.M.carrier ∪ {Comp.Obj.cond p, Comp.Obj.cond S.h,
    Comp.Obj.cond (S.hc β), Comp.Obj.nset (S.J β), Comp.Obj.om S.η, Comp.Obj.pcode ⟨∅⟩}
  have hPc : P.Countable := S.M.countable.union (Set.toFinite _).countable
  obtain ⟨N, hPN⟩ := Comp.CModel.exists nKinds_countable hPc
  have hPN' : ∀ o ∈ ({Comp.Obj.cond p, Comp.Obj.cond S.h, Comp.Obj.cond (S.hc β),
      Comp.Obj.nset (S.J β), Comp.Obj.om S.η, Comp.Obj.pcode ⟨∅⟩} : Set Comp.Obj), o ∈ N.carrier :=
    fun o ho => hPN (Or.inr ho)
  obtain ⟨g, hg, hg0⟩ := Comp.GoodSeq.exists N nKinds_countable hpm (hPN' _ (by simp))
  let T : Comp.Setting nKinds :=
    { α := S.α, I := S.I, I_sub := S.I_sub, I_down := S.I_down, I_copy := S.I_copy, M := N
      α_mem := hPN (Or.inl S.α_mem), I_mem := hPN (Or.inl S.I_mem), g := g, good := hg
      kinds := Set.subset_union_left }
  have hkp : Cle S.α T.h p := by
    have h1 := T.h_le 0
    rwa [show T.g 0 = p from hg0] at h1
  have hkβ : Cle S.α T.h (S.hc β) := cleT hkp hp
  -- the fresh copies
  obtain ⟨ρ, hρ, hρfix, hρfresh⟩ := exists_relab_fresh_fix hβ0 S.I_down S.I_copy
    (N := (S.h β).listed \ S.I) (((S.h_mem.1.2 β).1).mono Set.sdiff_subset)
    (fun n hn => (Comp.entry_facts S.h_mem β).1 hn.1) (fun n hn => hn.2)
    (Z := (T.h β).listed) ((T.h_mem.1.2 β).1)
  have H : NData S T β ρ :=
    { shorter := hS, kinds := hK, nkinds := Set.Subset.rfl, α := rfl
      M_sub := fun o ho => hPN (Or.inl ho), h_mem := hPN' _ (by simp), hβ_mem := hPN' _ (by simp)
      J_mem := hPN' _ (by simp), η_mem := hPN' _ (by simp), blank_mem := hPN' _ (by simp)
      β0 := hβ0, cut := hβ, βα := hβα, k_le := hkβ, relab := hρ
      fix := fun n hn => hρfix n hn
      fresh := fun t ht htJ => (hρfresh t ⟨ht, fun hI => htJ (Or.inl hI)⟩).2.2 }
  obtain ⟨h1, h2⟩ := glue_le_ref S hβ0 hβα hkβ hρ H.fix H.fresh
    fun γ hβγ hγα hγ0 hq hstep F hF _ ts ξs hN => H.goal hβγ hγα hγ0 hq hstep hF hN
  exact ⟨ρ, hρ, H.fix, _, cleT h1 hkp, h2⟩

/-- **The successor step at the positive stages**, for models closed under `kinds`. -/
theorem succStep {𝒬 : Set Comp.QFam} (hK : kinds ⊆ 𝒬) (S : Comp.Setting 𝒬) (hS : S.Shorter)
    (β : Th) (hβ0 : ¬ β.IsZero) (hβ : S.IsCut (β : WithTop Th)) (hβα : (β : WithTop Th) < S.α) :
    S.StepAt β :=
  stepAt S hK hS hβ0 hβ hβα

end

end Succ

end OCA
