import OCA.Completion.SuccAnti

/-!
# §6.4: the comparison of the clique products of two copies, and the passage to `S_γ`

`J ⊆ D_{<γ}` is downward closed and contains `D_{<β}`, `L ⊆ D(β) ∖ J`, and a permutation `v`
fixing `J` pointwise places the factors of `L` at the copies `v t` (`Moves`).  With the labels of
`L`, `K^v = Pair.Kc L v` is the clique product over `v(L)` in the `S[J]`-extension, and the
statements `⟦vF meets σ⟧` are the names `MvN v F σ` in `B * K^v`.

* `decides_of_V2`: a family of words valid (`V2`) for `vF` on `J ∪ v(L)` below `q` gives a
  deciding family of `⟦vF meets σ⟧` in `K^v` below `⟦q ∈ H⟧`; translating the words by another such
  permutation gives the same family (`fam_mapQ`);
* `fresh_avoid` (the end of §6.4): if `ρ(t)` copies `u(t)` outside `[η, ζ)` and is blank there,
  the bound (17) for `u` gives that `1_{S_γ}` forces `z ∉ ρF` below `q`.
-/

namespace OCA

namespace Succ

open Classical Transport

noncomputable section

attribute [local instance] Pair.wordTop

variable {γ β : Th} {J L : Set Node}

/-- `v` is an admissible permutation fixing `J` pointwise. -/
structure Moves (J : Set Node) (v : NodeEquiv) : Prop where
  relab : Relab v
  fix : ∀ n ∈ J, v.toEquiv n = n

namespace Moves

variable {v : NodeEquiv} (hv : Moves J v)

include hv

theorem LD (hL : L ⊆ D β) : v.toEquiv '' L ⊆ D β := by
  rintro _ ⟨t, ht, rfl⟩
  exact (PRelab.mem_D_iff hv.relab (WithTop.coe_lt_top β) t).2 (hL ht)

theorem disj (hJL : Disjoint J L) : Disjoint J (v.toEquiv '' L) := by
  refine Set.disjoint_left.2 fun n hn => ?_
  rintro ⟨t, ht, hnt⟩
  have h1 : v.toEquiv n = v.toEquiv t := by rw [hv.fix n hn, hnt]
  have h2 : n = t := v.toEquiv.injective h1
  subst h2
  exact Set.disjoint_left.1 hJL hn ht

theorem image_union : v.toEquiv '' (J ∪ L) = J ∪ v.toEquiv '' L := by
  rw [Set.image_union]
  congr 1
  exact (Set.image_congr (g := id) fun n hn => hv.fix n hn).trans (Set.image_id _)

theorem pred (hDJ : Dlt β ⊆ J) (hL : L ⊆ D β) {t : Node} (ht : t ∈ L) :
    (v.toEquiv t).pred = t.pred := by
  have htD : t ∈ D β := hL ht
  rw [PRelab.pred_map_of_mem hv.relab (mem_Dlt_of_mem_D htD (WithTop.coe_lt_top β))]
  exact (Set.image_congr (g := id) fun n hn =>
    hv.fix n (hDJ (pred_subset_Dlt htD hn))).trans (Set.image_id _)

/-- Codes on `J` are not moved. -/
theorem pcode {y : PCode} (hy : y.nodes ⊆ J) : y.map v = y :=
  PCode.map_eq_self v fun n hn => hv.fix n (hy hn)

theorem ccode {F : CCode} (hF : F.nodes ⊆ J) : F.map v = F :=
  CCode.map_eq_self v fun n hn => hv.fix n (hF hn)

theorem ccode_nodes {F : CCode} (hF : F.nodes ⊆ J ∪ L) :
    (F.map v).nodes ⊆ J ∪ v.toEquiv '' L := by
  rw [CCode.nodes_map, ← hv.image_union]
  exact Set.image_mono hF

end Moves

/-! ## Families of words in the clique products -/

/-- The family of conditions of `K^ν` given by a set of words with truth values
(`Pair.decidesUnder_of_words`). -/
def fam (γ : Th) (J L : Set Node) (ν : Node → Node) (q : Cond) (𝒬 : Set (Word × Bool)) :
    Pair.KC × Bool → RO (Pair.PB γ J) :=
  fun at' => ⨆ (w : Word) (_ : (w, at'.2) ∈ 𝒬 ∧ Pair.KC.unrelab L ν w = at'.1),
    (BForm.meets {z : Pair.PB γ J | Cle γ z.val.val.1 q ∧ z.val.val.2 ≤ w.restrict J}).val

/-- The family given by `v 𝒜` with the numbering `v` is the family given by `𝒜` with the identity
numbering, when `v` fixes `J`. -/
theorem fam_mapQ {v : NodeEquiv} (hvJ : ∀ n ∈ J, v.toEquiv n = n) (q : Cond)
    (𝒜 : Set (Word × Bool)) :
    fam γ J L v.toEquiv q (mapQ v 𝒜) = fam γ J L id q 𝒜 := by
  have hres : ∀ w : Word, (w.map v).restrict J = w.restrict J := by
    intro w
    have himg : v.toEquiv '' J = J :=
      (Set.image_congr (g := id) fun n hn => hvJ n hn).trans (Set.image_id _)
    conv_lhs => rw [← himg]
    rw [← Word.restrict_map]
    exact Word.map_eq_self v fun n hn => hvJ n (Fac.supp_restrict_subset _ _ hn)
  have hun : ∀ w : Word, Pair.KC.unrelab L v.toEquiv (w.map v) = Pair.KC.unrelab L id w := by
    intro w
    refine Pair.KC.ext (funext fun t => ?_)
    show (if t ∈ L then (w.map v).fin (v.toEquiv t) else ∅) = (if t ∈ L then w.fin (id t) else ∅)
    rw [Word.map_fin, Equiv.symm_apply_apply]
    rfl
  funext at'
  apply le_antisymm
  · refine iSup₂_le fun w hw => ?_
    obtain ⟨⟨wt, hwt, he⟩, hu⟩ := hw
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, ht⟩ := he
    refine le_iSup₂_of_le (f := fun (w : Word)
      (_ : (w, at'.2) ∈ 𝒜 ∧ Pair.KC.unrelab L id w = at'.1) =>
        (BForm.meets {z : Pair.PB γ J | Cle γ z.val.val.1 q ∧
          z.val.val.2 ≤ w.restrict J}).val) wt.1 ⟨?_, ?_⟩ ?_
    · rw [← ht]
      exact hwt
    · rw [← hun]
      exact hu
    · rw [hres]
  · refine iSup₂_le fun w hw => ?_
    obtain ⟨hwt, hu⟩ := hw
    refine le_iSup₂_of_le (f := fun (w : Word)
      (_ : (w, at'.2) ∈ mapQ v 𝒜 ∧ Pair.KC.unrelab L v.toEquiv w = at'.1) =>
        (BForm.meets {z : Pair.PB γ J | Cle γ z.val.val.1 q ∧
          z.val.val.2 ≤ w.restrict J}).val) (w.map v) ⟨⟨(w, at'.2), hwt, rfl⟩, ?_⟩ ?_
    · rw [hun]
      exact hu
    · rw [hres]

/-! ## The names of `vF` in `B * K^v` -/

section Names

variable (hβγ : β < γ) (hβ0 : ¬ β.IsZero) (hJd : DownClosed J) (hDJ : Dlt β ⊆ J)
  (hL : L ⊆ D β) (hJL : Disjoint J L)

/-- `⟦vF meets σ⟧` in `B * K^v`. -/
def MvN {v : NodeEquiv} (hv : Moves J v) (F : CCode) (σ : Stem) :
    RO (Pair.BK (Pair.Kc (J := J) hβγ L v.toEquiv)) :=
  (meetsF (Pair.kAtom (hβγ := hβγ) hβ0 hDJ v.toEquiv.injective.injOn (hv.LD hL) hJd (hv.disj hJL))
    (F.map v) σ).val

variable {hβγ hβ0 hJd hDJ hL hJL}

/-- A valid family of words for `vF` gives a deciding family in `K^v`. -/
theorem decides_of_V2 {v : NodeEquiv} (hv : Moves J v) {F : CCode} (hF : F.nodes ⊆ J ∪ L)
    {q : Cond} (hq : q ∈ Cs (γ : WithTop Th)) {𝒬 : Set (Word × Bool)} {σ : Stem}
    (h : V2 γ (J ∪ v.toEquiv '' L) (F.map v) σ 𝒬 q) :
    Pair.DecidesUnder (Pair.Kc (J := J) hβγ L v.toEquiv) (Pair.condIn γ J q)
      (fam γ J L v.toEquiv q 𝒬) (MvN hβγ hβ0 hJd hDJ hL hJL hv F σ) := by
  have hJ' : DownClosed (J ∪ v.toEquiv '' L) := factor_downClosed_union hDJ hJd (hv.LD hL)
  have hF' : (F.map v).nodes ⊆ J ∪ v.toEquiv '' L := hv.ccode_nodes hF
  refine Pair.decidesUnder_of_words hβ0 hDJ v.toEquiv.injective.injOn (hv.LD hL) hJd (hv.disj hJL) hq 𝒬 _
    ?_ ?_ ?_
  · intro w t hwt
    refine RO.mem_reg.2 fun q₁ hq₁ => ?_
    obtain ⟨q₂, hq₂, hs⟩ := h.leg (w, t) hwt q₁.val ⟨q₁.mem, hq, hq₁⟩
    exact ⟨⟨q₂, hq₂.1⟩, hq₂.2.2, ⟨q₂, hq₂.1⟩, ⟨hs, h.supp (w, t) hwt⟩, le_rfl⟩
  · intro w t hwt z hz hzw
    have h1 := h.dec (w, t) hwt z.val hz hzw
    have hE : roMap (Pair.bkcIso (hβγ := hβγ) hβ0 hDJ v.toEquiv.injective.injOn (hv.LD hL) hJd (hv.disj hJL))
        (MvN hβγ hβ0 hJd hDJ hL hJL hv F σ) = (meetsF Pair.pjAtom (F.map v) σ).val :=
      Pair.roMap_meetsF_kAtom _ _ _ _ _ _ _ _
    rw [hE]
    have hz' : projPJ hJ' z.val = z := projPJ_of_mem hJ' z
    cases t
    · have := (forces_not_meetsF_loc hJ' hF' σ).1 h1
      rwa [hz'] at this
    · have := (forces_meetsF_loc hJ' hF' σ).1 h1
      rwa [hz'] at this
  · intro z hz
    obtain ⟨wt, hwt, z', hz', hzw⟩ := h.pre z.val hz z.prop
    refine ⟨wt.1, wt.2, hwt, projPJ hJ' z', ?_, ?_, ?_⟩
    · have h1 := (projPJ_isProj (γ := γ) hJ').mono hz'
      rwa [projPJ_of_mem hJ' z] at h1
    · exact cleT ⟨z'.mem.1, z.val.mem.1, hz'.1⟩ hz
    · exact Fac.restrict_le_of_supp hzw (h.supp wt hwt)

/-- **The end of §6.4.**  `u, ρ` fix `J`; the words of `𝒜` translated by `u` and by `ρ` are valid
for `uF` and `ρF` below `q`; the sequences of `ρ t` in `q` are those of `u t` at the nonblank
places, and blank on `[η, ζ)`.  If `q` (and `1_B`) forces that every `a ∈ K^u` with
`z ∈ P_a^{K^u}(uF)` uses an index in `[η, τ)`, `τ ≤ ζ`, then `q` and `1_{S_γ}` force `z ∉ ρF`. -/
theorem fresh_avoid {u ρ : NodeEquiv} (hu : Moves J u) (hρ : Moves J ρ) {F : CCode}
    (hF : F.nodes ⊆ J ∪ L) {q : Cond} (hq : q ∈ Cs (γ : WithTop Th))
    {𝒜 : Stem → Set (Word × Bool)}
    (h𝒜u : ∀ σ, V2 γ (J ∪ u.toEquiv '' L) (F.map u) σ (mapQ u (𝒜 σ)) q)
    (h𝒜ρ : ∀ σ, V2 γ (J ∪ ρ.toEquiv '' L) (F.map ρ) σ (mapQ ρ (𝒜 σ)) q)
    (hlist : ∀ t ∈ L, u.toEquiv t ∈ (q β).listed ∧ ρ.toEquiv t ∈ (q β).listed)
    (hagree : ∀ t ∈ L, ∀ ξ < (q β).height, (q β).seq (ρ.toEquiv t) ξ ≠ none →
      (q β).seq (u.toEquiv t) ξ = (q β).seq (ρ.toEquiv t) ξ)
    {η ζ τ : Om1} (hτ : τ ≤ ζ) (hζ : ζ ≤ (q β).height)
    (hblank : ∀ t ∈ L, ∀ ξ, η ≤ ξ → ξ < ζ → (q β).seq (ρ.toEquiv t) ξ = none)
    {z : ℕ → PCode} (hz : ∀ i, (z i).nodes ⊆ J)
    (hbound : Pair.condIn γ J q ≤ ⨅ a : Pair.KC,
      ((Pair.Kc (J := J) hβγ L u.toEquiv).inK a ⊓
        Pair.inPa (Pair.Kc (J := J) hβγ L u.toEquiv) F.dim
          (MvN hβγ hβ0 hJd hDJ hL hJL hu F) a (fun i => (z i).bits Pair.pjAtom) ⇨
        RO.ofProp (Pair.UsesIn η τ a)))
    {x : PG spec γ} (hx : Cle (γ : WithTop Th) x.val.1 q) (hxw : x.val.2 = Word.empty) :
    x ⊩ (memF wordAtom (F.map ρ) (fun i => codeBits (z i))).valᶜ := by
  have hcopy : ∀ t ∈ L, (u.toEquiv t).pred = (ρ.toEquiv t).pred := fun t ht => by
    rw [hu.pred hDJ hL ht, hρ.pred hDJ hL ht]
  have hfam : ∀ σ, fam γ J L ρ.toEquiv q (mapQ ρ (𝒜 σ)) = fam γ J L u.toEquiv q (mapQ u (𝒜 σ)) :=
    fun σ => by rw [fam_mapQ hρ.fix, fam_mapQ hu.fix]
  have hdρ : ∀ σ, Pair.DecidesUnder (Pair.Kc (J := J) hβγ L ρ.toEquiv) (Pair.condIn γ J q)
      (fam γ J L ρ.toEquiv q (mapQ ρ (𝒜 σ))) (MvN hβγ hβ0 hJd hDJ hL hJL hρ F σ) :=
    fun σ => decides_of_V2 hρ hF hq (h𝒜ρ σ)
  have hdu : ∀ σ, Pair.DecidesUnder (Pair.Kc (J := J) hβγ L u.toEquiv) (Pair.condIn γ J q)
      (fam γ J L ρ.toEquiv q (mapQ ρ (𝒜 σ))) (MvN hβγ hβ0 hJd hDJ hL hJL hu F σ) :=
    fun σ => by rw [hfam σ]; exact decides_of_V2 hu hF hq (h𝒜u σ)
  have hzero := Pair.not_inPa_of_omit
    (Pair.Kc_subUnder (hβγ := hβγ) hβ0 hlist hcopy hagree hDJ) _ hdρ hdu
    (fun i => (z i).bits Pair.pjAtom) hbound
    (Pair.Kc_omit (hβγ := hβγ) hDJ hβ0 hτ hζ (fun t ht => (hlist t ht).2) hblank)
  -- the pair `(q, ∅)` in `B * K^ρ`
  set E := Pair.bkcIso (hβγ := hβγ) hβ0 hDJ ρ.toEquiv.injective.injOn (hρ.LD hL) hJd (hρ.disj hJL) with hE
  have hqpair : (q, Word.empty) ∈ PSet spec (cliqueVal spec) (γ : WithTop Th) (γ : WithTop Th) :=
    ⟨hq, mem_inS_empty _⟩
  let y₀ : Pair.PB γ J := ⟨⟨(q, Word.empty), hqpair⟩, by
    show Word.empty.supp ⊆ J
    rw [Word.supp_empty]
    exact Set.empty_subset _⟩
  let Y : Pair.BK (Pair.Kc (J := J) hβγ L ρ.toEquiv) := Pair.BK.emb _ y₀
  have hY : Y ⊩ (Pair.memB F.dim (MvN hβγ hβ0 hJd hDJ hL hJL hρ F)
      (fun i => Pair.liftBits ((z i).bits Pair.pjAtom)))ᶜ :=
    Pair.forces_not_memB_of_forall' hzero Y
      (Pair.forces_condIn_of (Comp.cle_refl hq))
  have hmem : Pair.memB F.dim (MvN hβγ hβ0 hJd hDJ hL hJL hρ F)
      (fun i => Pair.liftBits ((z i).bits Pair.pjAtom)) =
      (memF (Pair.kAtom (hβγ := hβγ) hβ0 hDJ ρ.toEquiv.injective.injOn (hρ.LD hL) hJd (hρ.disj hJL)) (F.map ρ)
        (fun i => Pair.liftBits ((z i).bits Pair.pjAtom))).val := by
    rw [Pair.val_memF_eq_memB, CCode.dim_map]
    rfl
  rw [hmem] at hY
  have hJ' : DownClosed (J ∪ ρ.toEquiv '' L) := factor_downClosed_union hDJ hJd (hρ.LD hL)
  have hF' : (F.map ρ).nodes ⊆ J ∪ ρ.toEquiv '' L := hρ.ccode_nodes hF
  have hEY : E Y ⊩ (memF Pair.pjAtom (F.map ρ) (fun i => (z i).bits Pair.pjAtom)).valᶜ := by
    have h1 := (forces_roMap_apply E _ Y).2 hY
    rw [roMap_compl, Pair.roMap_memF_kAtom] at h1
    have hbits : (fun i => mapBits E (Pair.liftBits ((z i).bits (Pair.repB γ J).atom))) =
        fun i => ((z i).bits Pair.pjAtom : Bits (PJ (γ : WithTop Th) γ (J ∪ ρ.toEquiv '' L))) :=
      funext fun i => funext fun n => funext fun b =>
        Pair.mapBits_liftBits hβ0 hDJ ρ.toEquiv.injective.injOn (hρ.LD hL) hJd (hρ.disj hJL) (z i)
          (pwords_supp_of_nodes (hz i)) n b
    have hbits' : (fun i => mapBits E (Pair.liftBits ((z i).bits Pair.pjAtom))) =
        fun i => ((z i).bits Pair.pjAtom : Bits (PJ (γ : WithTop Th) γ (J ∪ ρ.toEquiv '' L))) :=
      hbits
    rw [hbits'] at h1
    exact h1
  refine (forces_not_memF_loc hJ' hF' (fun i => (hz i).trans Set.subset_union_left)).2 ?_
  refine hEY.mono ?_
  show (projPJ hJ' x).val ≤ (E Y).val
  have hEYv : (E Y).val.val = (q, Word.empty) := Pair.bkcIso_emb hβ0 hDJ ρ.toEquiv.injective.injOn (hρ.LD hL)
    hJd (hρ.disj hJL) y₀
  refine ⟨?_, ?_⟩
  · show (⟨x.val.1, _⟩ : C γ) ≤ ⟨(E Y).val.val.1, _⟩
    have : (E Y).val.val.1 = q := by rw [hEYv]
    exact hx.2.2.trans (le_of_eq (CT.ext' this.symm))
  · show x.val.2.restrict _ ≤ (E Y).val.val.2
    rw [hEYv, hxw]
    exact Word.le_empty _

end Names

end

end Succ

end OCA
