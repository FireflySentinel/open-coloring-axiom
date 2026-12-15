import OCA.Completion.Witness

/-!
# §6.3: limit cuts and Cohen coordinates

* `Setting.core`: the common end of both arguments.  If a pair `(c, b ∪ a)` with `c` below
  `h^ν|γ` and `k|γ` forces `z ∈ F` (`b` a word on `J₀ = J^γ_ξ`, `a` a finite Cohen word on the
  nodes of `F` outside `J₀`, `k ≤ h^ξ`), then by (11) and the witness of the first kind chosen
  in `M`, `(c', b) ⊩ z ∈ W_a` for some `c' ≤ c`; but `W_a` is a color of `h^ξ` at `γ`, so
  `k ≤ h^ξ` gives avoidance of `W_a` by `z`.
* `Setting.lim_step` (`LimAt`): at a limit cut `ν`, a word forcing `z ∈ F` restricts to the union of
  the `J^γ_ξ` over the earlier cuts (Lemma 4.1 (ii)); the restriction is a finite word, so it
  belongs to some `B_ξ`, even when the support of `F` is spread over all earlier cuts.
* `Setting.cohen_step` (`StepAt 0`): the extra nodes used by `F` are Cohen coordinates; a pair
  `(b, a)` forcing `z ∈ F` gives `b ⊩ z ∈ P_a^Q(F)`.
-/

namespace OCA

namespace Comp

open Classical

noncomputable section

/-! ## Countable supports -/

theorem word_supp_finite {w : Word} (hw : w.Fin) : w.supp.Finite := by
  refine ((hw.1.image fun i => Node.cohen i).union hw.2).subset ?_
  rintro n (⟨i, rfl, hi⟩ | hn)
  · exact Or.inl ⟨i, hi, rfl⟩
  · exact Or.inr hn

theorem pcode_words_countable {y : PCode} (hy : y.Ctbl) : y.words.Countable := by
  refine ((show y.entries.Countable from hy).image fun e => e.2.2).mono ?_
  rintro w ⟨n, b, h⟩
  exact ⟨(n, b, w), h, rfl⟩

theorem ccode_words_countable : ∀ {F : CCode}, F.Ctbl → F.words.Countable
  | .tree _ T, h => by
    refine ((show T.Countable from h).image Prod.snd).mono ?_
    rintro w ⟨σ, hσ⟩
    exact ⟨(σ, w), hσ, rfl⟩
  | .dop F _ _ _, h => ccode_words_countable (F := F) h
  | .sec F _ y, h =>
    (ccode_words_countable (F := F) h.1).union
      (Set.countable_iUnion fun i => pcode_words_countable (h.2 i))

theorem subObjs_countable : ∀ F : CCode, (subObjs F).Countable
  | .tree _ _ => Set.countable_empty
  | .dop _ _ _ _ => Set.countable_singleton _
  | .sec _ _ _ => (Set.countable_range _).insert _

theorem ccodeObjs_countable {F : CCode} (hF : F.Ctbl) : (ccodeObjs F).Countable :=
  ((ccode_words_countable hF).image _).union (subObjs_countable F)

theorem wordObjs_countable {w : Word} (hw : w.Fin) : (wordObjs w).Countable := by
  refine ((word_supp_finite hw).countable.image _).union ?_
  refine (Set.Finite.countable (hw.2.biUnion fun r _ => (w.fin r).finite_toSet.image Obj.om)).mono ?_
  rintro o ⟨r, ζ, hζ, rfl⟩
  refine Set.mem_iUnion₂.2 ⟨r, ?_, ζ, hζ, rfl⟩
  intro h
  rw [h] at hζ
  exact absurd hζ (Finset.notMem_empty _)

namespace CModel

variable {𝒬 : Set QFam} (M : CModel 𝒬)

theorem word_mem_of_ccode {F : CCode} (hF : F ∈ M.codes) (hc : F.Ctbl) {w : Word}
    (hw : w ∈ F.words) : Obj.word w ∈ M.carrier :=
  M.mem_of_sk (f := skSyntax) (mem_allSk_basic (by simp [basicSk])) (xs := [Obj.ccode F])
    (M.mem1 hF) (by simp only [skSyntax]; exact ctblPart_countable _)
    (by simp only [skSyntax, ctblPart_eq (ccodeObjs_countable hc)]; exact Or.inl ⟨w, hw, rfl⟩)

theorem node_mem_of_word {w : Word} (hw : Obj.word w ∈ M.carrier) (hfin : w.Fin) {n : Node}
    (hn : n ∈ w.supp) : n ∈ M.nod :=
  M.mem_of_sk (f := skSyntax) (mem_allSk_basic (by simp [basicSk])) (xs := [Obj.word w])
    (M.mem1 hw) (by simp only [skSyntax]; exact ctblPart_countable _)
    (by simp only [skSyntax, ctblPart_eq (wordObjs_countable hfin)]; exact Or.inl ⟨n, hn, rfl⟩)

theorem node_mem_of_ccode {F : CCode} (hF : F ∈ M.codes) (hc : F.Ctbl)
    (hw : ∀ w ∈ F.words, w.Fin) {n : Node} (hn : n ∈ F.nodes) : n ∈ M.nod := by
  obtain ⟨w, hwF, hnw⟩ := Set.mem_iUnion₂.1 hn
  exact M.node_mem_of_word (M.word_mem_of_ccode hF hc hwF) (hw w hwF) hnw

end CModel

/-! ## The density of the first kind of witness -/

/-- The witnesses of the first kind are decided densely. -/
def QuotDense : Prop :=
  ∀ γ : Th, ¬ γ.IsZero → ∀ J₀ : Set Node, DownClosed J₀ → J₀ ⊆ Dlt γ → ∀ F : CCode, F.Ctbl →
    (∀ w ∈ F.words, w.Fin) → F.nodes ⊆ Dlt γ → (quotQ γ J₀ F).Dense

/-! ## The tuple of codes -/

/-- The codes of `x` at the places `(ts i, ξs i)` for `i ∈ d`, the empty code elsewhere. -/
def zt (x : Datum) (d : Finset ℕ) (ts : ℕ → Node) (ξs : ℕ → Om1) : ℕ → PCode :=
  fun i => if i ∈ d then tupleCodes x ts ξs i else ⟨∅⟩

theorem memF_zt {P : Type} [Preorder P] (atom : Word → Set P) (F : CCode) (x : Datum)
    (ts : ℕ → Node) (ξs : ℕ → Om1) {d : Finset ℕ} (hd : F.dim = d) :
    memF atom F (fun i => (zt x d ts ξs i).bits atom) =
      memF atom F (fun i => (tupleCodes x ts ξs i).bits atom) :=
  memF_congr atom fun i hi => by rw [zt, ite_eq_left (hd ▸ hi)]

namespace Setting

variable {𝒬 : Set QFam} (S : Setting 𝒬)

theorem zt_nodes {α : WithTop Th} {k : Cond} (hk : k ∈ Cs α) {γ : Th} {d : Finset ℕ}
    {ts : ℕ → Node} {ξs : ℕ → Om1} (hts : ∀ i ∈ d, ts i ∈ D γ ∧ ts i ∈ S.I) (i : ℕ) :
    (zt (k γ) d ts ξs i).nodes ⊆ S.I ∩ Dlt γ := by
  unfold zt
  split_ifs with hi
  · unfold tupleCodes
    rcases hy : (k γ).seq (ts i) (ξs i) with _ | y
    · simp [PCode.nodes_empty]
    · simp only [Option.getD_some]
      have h1 := (entry_facts hk γ).2.2.1 _ _ y hy
      exact fun n hn => ⟨S.I_down _ (hts i hi).2 (h1 hn), pred_subset_Dlt (hts i hi).1 (h1 hn)⟩
  · simp [PCode.nodes_empty]

/-- The common end of the limit step and the Cohen step. -/
theorem core (hS : S.Shorter) (hQ : qQuot ∈ 𝒬) (hD : QuotDense) {γ : Th} (h0 : ¬ γ.IsZero)
    (hγα : (γ : WithTop Th) < S.α) (hγM : γ ∈ S.M.lay) {ν : WithTop Th} (hν : S.IsCut ν)
    {ξ : WithTop Th} (hξ : S.IsCut ξ) (hξν : ξ ≤ ν) {k : Cond} (hkξ : Cle S.α k (S.hc ξ))
    {F : CCode} (hFM : F ∈ S.M.codes) (hFA : Layers.ColorOK γ F) (hFJ : F.nodes ⊆ S.J ν)
    {ts : ℕ → Node} {ξs : ℕ → Om1}
    (hts : ∀ i ∈ F.dim, ts i ∈ (S.h γ).listed ∧ ts i ∈ S.I ∧ S.η ≤ ξs i ∧
      ξs i < (k γ).height ∧ (k γ).seq (ts i) (ξs i) ≠ none)
    (hdist : ∀ i ∈ F.dim, ∀ i' ∈ F.dim, i ≠ i' → ((ts i).pred, ξs i) ≠ ((ts i').pred, ξs i'))
    {c : Cond} (hcν : Cle γ c ((S.hc ν).restrict γ)) (hck : Cle γ c (k.restrict γ))
    {b a : Word} (hb : b.supp ⊆ S.J ξ ∩ Dlt γ) (ha : a ∈ extraWords F (S.J ξ ∩ Dlt γ))
    (hpair : (c, b) ∈ PSet spec (cliqueVal spec) γ γ)
    (hforce : ForcesP γ c (b.merge a) (memC γ F (zt (k γ) F.dim ts ξs))) : False := by
  set J₀ := S.J ξ ∩ Dlt γ with hJ₀
  have hk : k ∈ Cs S.α := hkξ.1
  have hJ₀d : DownClosed J₀ := DownClosed.inter (S.J_down ξ) (Dlt_downClosed γ)
  have hJ₀M : Obj.nset J₀ ∈ S.M.carrier :=
    S.M.nset_inter_mem (S.M.nset_union_mem S.I_mem hξ.2) hγM
  -- the witness chosen in `M`
  have hdense := hD γ h0 J₀ hJ₀d Set.inter_subset_right F hFA.2.2.1 hFA.2.2.2 hFA.2.1
  obtain ⟨i, W, hWM, hgood⟩ := S.good.meets qQuot hQ
    [Obj.lay (γ : WithTop Th), Obj.nset J₀, Obj.ccode F] (S.M.mem3 hγM hJ₀M hFM) hγα.le hdense
  have hgood' : (S.g i).restrict γ ∈ (quotQ γ J₀ F).good W := by
    rw [← Cond.res_coe]
    exact hgood
  obtain ⟨-, hW⟩ := hgood'
  obtain ⟨hWok, hWval⟩ := hW a ha
  have hWa : Obj.ccode (W a) ∈ S.M.carrier := hWM ⟨a, ha, rfl⟩
  -- (11): below `c` a condition below a translate of `h|γ` by a map fixing `J^γ_ν`
  have hcν' : Cle γ c (((S.hc ν).restrict γ).map NodeEquiv.refl) := by
    rw [Cond.map_refl]; exact hcν
  obtain ⟨σ, hσ, hσag, r', hr'c, hr'h⟩ := S.prefix_real hS hγM hγα hν Relab.refl hcν'
  have hJν : J₀ ∪ F.nodes ⊆ S.J ν ∩ Dlt γ := Set.union_subset
    (Set.inter_subset_inter_left _ (S.J_mono hξν)) (Set.subset_inter hFJ hFA.2.1)
  have hσfix : Fixes σ (J₀ ∪ F.nodes) := fun n hn => hσag n (hJν hn)
  have hval : QuotValid γ J₀ F a (W a) r' := by
    have h1 : QuotValid γ J₀ F a (W a) (S.h.restrict γ) :=
      hWval.mono (cle_restrict hγα.le (S.h_le i))
    have h2 := h1.relab hσ hσfix (ha.2.1.trans fun n hn => Or.inr hn.1)
      (hWok.1.trans Set.subset_union_left)
    exact h2.mono hr'h
  -- the codes of the tuple are supported by `I ∩ D_{<γ}`
  have hzt : ∀ j, (zt (k γ) F.dim ts ξs j).nodes ⊆ J₀ := by
    intro j n hn
    have := S.zt_nodes hk (d := F.dim) (fun i hi => ⟨S.h_listed_D γ (hts i hi).1, (hts i hi).2.1⟩)
      j hn
    exact ⟨Or.inl this.1, this.2⟩
  have hr'pair : (r', b) ∈ PSet spec (cliqueVal spec) γ γ :=
    ⟨hr'c.1, inS_mono le_rfl hr'c hpair.2⟩
  have hforce' : ForcesP γ r' (b.merge a) (memC γ F (zt (k γ) F.dim ts ξs)) := by
    have hforce2 := hforce
    obtain ⟨hm, -⟩ := hforce2
    exact hforce.mono hr'c le_rfl ⟨hr'c.1, inS_mono le_rfl hr'c hm.2⟩
  obtain ⟨hm, hfW⟩ := hval r' (cle_refl hr'c.1) b (hb) _ hzt hr'pair hforce'
  -- `W a` is a color of `h^ξ` at `γ`
  obtain ⟨-, -, hcol⟩ := S.h_pos h0 hγα hγM
  have hWcol : W a ∈ (S.hc ξ γ).colors := by
    rw [S.hc_colors, hcol]
    refine ⟨⟨hWa, ?_, hWok.1.trans Set.inter_subset_right, hWok.2.2.1, hWok.2.2.2⟩,
      hWok.1.trans Set.inter_subset_left⟩
    rw [hWok.2.1]
    exact hFA.1
  have hN : NewSlots (k γ) (S.hc ξ γ) (W a).dim ts ξs := by
    rw [hWok.2.1]
    refine ⟨fun j hj => ?_, hdist⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hts j hj
    obtain ⟨-, hη, -⟩ := S.h_pos h0 hγα hγM
    refine ⟨?_, ?_, h4, h5⟩
    · rw [S.hc_listed]
      exact ⟨h1, Or.inl h2⟩
    · rw [S.hc_height, hη]
      exact h3
  have hav := Layers.avoid_of_cle h0 hγα hkξ hWcol hN
  have hav' : r' ∈ forcedOne spec γ (memF wordAtom (W a)
      (fun j => codeBits (zt (k γ) F.dim ts ξs j))).valᶜ := by
    have := forcedOne_mono (cle_trans hr'c hck) hav
    rwa [show (fun j => (codeBits (tupleCodes (k γ) ts ξs j) : Bits (PG spec γ))) =
      fun j => tupleCodes (k γ) ts ξs j |>.bits wordAtom from rfl, ← memF_zt wordAtom (W a) (k γ)
        ts ξs hWok.2.1] at this
  obtain ⟨hm0, hf0⟩ := hav'
  exact forces_compl.1 hf0 ⟨(r', b), hm⟩ ⟨le_rfl, Word.le_empty b⟩ hfW

/-- The form in which (14) is proved: no pair below `(q|γ, ∅)` forces `z ∈ F`. -/
theorem forcedOne_compl_of {γ : Th} {q : Cond} (hq : q ∈ Cs (γ : WithTop Th)) {F : CCode}
    {x : Datum} {ts : ℕ → Node} {ξs : ℕ → Om1}
    (h : ∀ (c : Cond) (b : Word), Cle γ c q → (c, b) ∈ PSet spec (cliqueVal spec) γ γ →
      ForcesP γ c b (memC γ F (zt x F.dim ts ξs)) → False) :
    q ∈ forcedOne spec γ (memF wordAtom F (fun i => codeBits (tupleCodes x ts ξs i))).valᶜ := by
  refine ⟨pair_one_mem hq, forces_compl.2 fun y hy hyF => ?_⟩
  refine h y.val.1 y.val.2 ⟨y.mem.1, hq, hy.1⟩ y.mem ⟨y.mem, ?_⟩
  have e : memC γ F (zt x F.dim ts ξs) =
      (memF wordAtom F (fun i => codeBits (tupleCodes x ts ξs i))).val :=
    congrArg BForm.val (memF_zt wordAtom F x ts ξs rfl)
  rw [e]
  exact hyF

/-- A successor of a cut below a limit cut is below it. -/
theorem succ_lt_of_lim {ℓ : WithTop Th} (hℓ : S.IsCut ℓ) (hlim : S.IsLimCut ℓ) {b : Th}
    (hb : b ∈ S.M.lay) (hbℓ : (b : WithTop Th) < ℓ) : (b.succ : WithTop Th) < ℓ := by
  rcases lt_or_eq_of_le (Th.succ_le_of_coe_lt hbℓ) with h | h
  · exact h
  · exfalso
    obtain ⟨ξ', -, h1, h2⟩ := hlim b ⟨hbℓ.le.trans hℓ.1, hb⟩ hbℓ
    rw [← h] at h2
    obtain ⟨x, rfl⟩ : ∃ x : Th, (x : WithTop Th) = ξ' := WithTop.ne_top_iff_exists.1 h2.ne_top
    exact absurd (Th.coe_lt_coe.1 h1) (not_lt.2 (Th.coe_lt_succ_iff.1 h2))

/-- The entries of `h^ξ` and `h^ν` at `γ` coincide when `D_{≤γ}` is contained in both `J`s. -/
theorem hc_apply_eq {ξ ν : WithTop Th} {γ : Th} (hξ : (γ.succ : WithTop Th) ≤ ξ)
    (hν : (γ.succ : WithTop Th) ≤ ν) : S.hc ξ γ = S.hc ν γ := by
  rw [S.hc_apply, S.hc_apply]
  split_ifs
  · rfl
  · exact datum_cut_congr S.h_mem γ fun n hn =>
      ⟨fun _ => Or.inr (Dlt_mono hν hn), fun _ => Or.inr (Dlt_mono hξ hn)⟩

/-! ## Limit cuts -/

/-- **§6.3, limit cuts.** -/
theorem lim_step (hS : S.Shorter) (hQ : qQuot ∈ 𝒬) (hD : QuotDense) {ℓ : WithTop Th}
    (hℓ : S.IsCut ℓ) (hlim : S.IsLimCut ℓ) (hex : ∃ ξ, S.IsCut ξ ∧ ξ < ℓ) : S.LimAt ℓ := by
  obtain ⟨ξ₀, hξ₀, hξ₀ℓ⟩ := hex
  intro k hkall
  have hk : k ∈ Cs S.α := (hkall ξ₀ hξ₀ hξ₀ℓ).1
  have hr : ∀ c : Cond, c.map NodeEquiv.refl = c := fun c => Cond.map_refl c
  have hmain := S.glue_cle (ν := ℓ) (ρ := NodeEquiv.refl) Relab.refl (fixes_refl _) hk
    hξ₀ℓ.le (by rw [hr]; exact hkall ξ₀ hξ₀ hξ₀ℓ) ?_ ?_
  · rw [hr] at hmain
    exact ⟨_, hmain.1, hmain.2⟩
  · -- the stages below `ℓ` have been dealt with
    intro γ h0 hγℓ hγα _
    by_cases he : S.h γ = Datum.empty
    · exact S.low_of_le Relab.refl hk (by rw [hr]; exact hkall ξ₀ hξ₀ hξ₀ℓ) h0 hγα
        (by rw [S.hc_apply, S.hc_apply, ite_eq_left he, ite_eq_left he])
    · have hγM := (S.h_supp he).1
      have hsl := S.succ_lt_of_lim hℓ hlim hγM hγℓ
      exact S.low_of_le Relab.refl hk
        (by rw [hr]; exact hkall _ (S.succ_cut ⟨hγα.le, hγM⟩ hγα) hsl) h0 hγα
        (S.hc_apply_eq le_rfl hsl.le)
  · intro γ h0 hℓγ hγα hγM h13 F hFM hFA hFJ ts ξs hts hdist
    rw [hr] at h13 ⊢
    rw [CCode.map_refl]
    have hqk : Cle γ ((Succ.glueC k (S.hc ℓ)).restrict γ) (k.restrict γ) := by
      refine cle_restrict hγα.le (Succ.glueC_le hk (S.hc_mem ℓ) fun γ' => ?_)
      rw [S.hc_height]
      exact S.h_height_le (ξ := ξ₀) (ρ := NodeEquiv.refl)
        (by rw [hr]; exact hkall ξ₀ hξ₀ hξ₀ℓ) γ'
    refine forcedOne_compl_of h13.1 fun c b hcq hpair hforce => ?_
    -- the union of the `J^γ_ξ` over the earlier cuts
    let Ju : Set Node := {n | ∃ ξ, S.IsCut ξ ∧ ξ < ℓ ∧ n ∈ S.J ξ ∩ Dlt γ}
    have hJud : DownClosed Ju := by
      rintro n ⟨ξ, h1, h2, h3⟩ m hm
      exact ⟨ξ, h1, h2, DownClosed.inter (S.J_down ξ) (Dlt_downClosed γ) n h3 hm⟩
    have hFu : F.nodes ⊆ Ju := by
      intro n hn
      rcases hFJ hn with hI | hlt
      · exact ⟨ξ₀, hξ₀, hξ₀ℓ, Or.inl hI, hFA.2.1 hn⟩
      · have hnM : n ∈ S.M.nod := S.M.node_mem_of_ccode hFM hFA.2.2.1 hFA.2.2.2 hn
        have hnM' : n.layer ∈ S.M.lay := S.M.layer_mem hnM
        obtain ⟨η, hη, hnη⟩ := hlt
        have hlay : n.layer = η := layer_of_mem_D hnη
        rw [hlay] at hnM'
        exact ⟨_, S.succ_cut ⟨hη.le.trans hℓ.1, hnM'⟩ (lt_of_lt_of_le hη hℓ.1),
          S.succ_lt_of_lim hℓ hlim hnM' hη, Or.inr (D_subset_Dlt_succ η hnη), hFA.2.1 hn⟩
    have hztu : ∀ i, (zt (k γ) F.dim ts ξs i).nodes ⊆ Ju := fun i n hn => by
      have := S.zt_nodes hk (d := F.dim)
        (fun i hi => ⟨S.h_listed_D γ (hts i hi).1, (hts i hi).2.1⟩) i hn
      exact ⟨ξ₀, hξ₀, hξ₀ℓ, Or.inl this.1, this.2⟩
    have hforce1 := forcesP_restrict hJud hFu hztu hforce
    -- the restricted word is finite, so it belongs to one of the `S[J^γ_ξ]`
    have hfin : ∀ T : Set Node, T.Finite → T ⊆ Ju →
        ∃ ξ, S.IsCut ξ ∧ ξ < ℓ ∧ T ⊆ S.J ξ ∩ Dlt γ := by
      intro T hT
      induction T, hT using Set.Finite.induction_on with
      | empty => exact fun _ => ⟨ξ₀, hξ₀, hξ₀ℓ, Set.empty_subset _⟩
      | @insert n T _ _ ih =>
        intro hTu
        obtain ⟨ξ₁, h1, h2, h3⟩ := ih ((Set.subset_insert _ _).trans hTu)
        obtain ⟨ξ₂, h4, h5, h6⟩ := hTu (Set.mem_insert _ _)
        rcases le_total ξ₁ ξ₂ with hle | hle
        · refine ⟨ξ₂, h4, h5, Set.insert_subset h6 (h3.trans ?_)⟩
          exact Set.inter_subset_inter_left _ (S.J_mono hle)
        · refine ⟨ξ₁, h1, h2, Set.insert_subset ⟨S.J_mono hle h6.1, h6.2⟩ h3⟩
    obtain ⟨ξ, hξ, hξℓ, hbξ⟩ := hfin _ (word_supp_finite (Fac.fin_restrict hpair.2.1 Ju))
      (Fac.supp_restrict_subset b Ju)
    have hpair1 : (c, b.restrict Ju) ∈ PSet spec (cliqueVal spec) γ γ := by
      obtain ⟨hm, -⟩ := hforce1
      exact hm
    have hempty : Word.empty ∈ extraWords F (S.J ξ ∩ Dlt γ) :=
      ⟨Word.empty_fin, by rw [Word.supp_empty]; exact Set.empty_subset _, fun _ => rfl⟩
    exact S.core hS hQ hD h0 hγα hγM hℓ hξ hξℓ.le (hkall ξ hξ hξℓ) hFM hFA hFJ hts hdist
      (cle_trans hcq h13) (cle_trans hcq hqk) hbξ hempty hpair1
      (by rw [Fac.merge_empty_right]; exact hforce1)

/-! ## Cohen coordinates -/

/-- **§6.3, the step from `0` to `1`.** -/
theorem cohen_step (hS : S.Shorter) (hQ : qQuot ∈ 𝒬) (hD : QuotDense)
    (h0α : ((Th.zero : Th) : WithTop Th) < S.α) : S.StepAt Th.zero := by
  intro k hkh
  have hk : k ∈ Cs S.α := hkh.1
  have hr : ∀ c : Cond, c.map NodeEquiv.refl = c := fun c => Cond.map_refl c
  have h1cut : S.IsCut (Th.zero.succ : WithTop Th) := S.succ_cut S.zero_cut h0α
  have h01 : ((Th.zero : Th) : WithTop Th) ≤ (Th.zero.succ : WithTop Th) :=
    Th.coe_le_coe.2 (Th.zero_le _)
  have hmain := S.glue_cle (ν := (Th.zero.succ : WithTop Th)) (ρ := NodeEquiv.refl) Relab.refl
    (fixes_refl _) hk h01 (by rw [hr]; exact hkh) ?_ ?_
  · exact ⟨NodeEquiv.refl, Relab.refl, fixes_refl _, _, hmain.1, hmain.2⟩
  · intro γ h0 hγ1 _ _
    exact absurd (le_antisymm (Th.coe_lt_succ_iff.1 hγ1) (Th.zero_le γ)) h0
  · intro γ h0 _ hγα hγM h13 F hFM hFA hFJ ts ξs hts hdist
    rw [hr] at h13 ⊢
    rw [CCode.map_refl]
    have hqk : Cle γ ((Succ.glueC k (S.hc (Th.zero.succ : WithTop Th))).restrict γ)
        (k.restrict γ) := by
      refine cle_restrict hγα.le (Succ.glueC_le hk (S.hc_mem _) fun γ' => ?_)
      rw [S.hc_height]
      exact S.h_height_le (ξ := ((Th.zero : Th) : WithTop Th)) (ρ := NodeEquiv.refl)
        (by rw [hr]; exact hkh) γ'
    refine forcedOne_compl_of h13.1 fun c b hcq hpair hforce => ?_
    set J₀ := S.J ((Th.zero : Th) : WithTop Th) ∩ Dlt γ with hJ₀
    have hJ₀d : DownClosed J₀ := DownClosed.inter (S.J_down _) (Dlt_downClosed γ)
    -- the extra nodes of `F` are Cohen nodes
    have hcoh : F.nodes \ J₀ ⊆ D Th.zero := by
      rintro n ⟨hn, hn0⟩
      rcases hFJ hn with hI | ⟨η, hη, hnη⟩
      · exact absurd ⟨Or.inl hI, hFA.2.1 hn⟩ hn0
      · have : η = Th.zero := le_antisymm (Th.coe_lt_succ_iff.1 hη) (Th.zero_le η)
        rwa [this] at hnη
    have hKd : DownClosed (J₀ ∪ (F.nodes \ J₀)) := by
      rintro n (hn | hn)
      · exact (hJ₀d n hn).trans Set.subset_union_left
      · have := pred_subset_Dlt (hcoh hn)
        rw [Dlt_zero] at this
        exact fun m hm => (this hm).elim
    have hFK : F.nodes ⊆ J₀ ∪ (F.nodes \ J₀) := fun n hn => by
      by_cases h : n ∈ J₀
      · exact Or.inl h
      · exact Or.inr ⟨hn, h⟩
    have hztK : ∀ i, (zt (k γ) F.dim ts ξs i).nodes ⊆ J₀ ∪ (F.nodes \ J₀) := fun i n hn => by
      have := S.zt_nodes hk (d := F.dim)
        (fun i hi => ⟨S.h_listed_D γ (hts i hi).1, (hts i hi).2.1⟩) i hn
      exact Or.inl ⟨Or.inl this.1, this.2⟩
    have hforce1 := forcesP_restrict hKd hFK hztK hforce
    set b₁ := b.restrict (J₀ ∪ (F.nodes \ J₀)) with hb₁
    have hpair1 : (c, b₁) ∈ PSet spec (cliqueVal spec) γ γ := by
      obtain ⟨hm, -⟩ := hforce1
      exact hm
    have hsplit : (b₁.restrict J₀).merge (b₁.restrict (F.nodes \ J₀)) = b₁ :=
      Fac.restrict_merge_self (Fac.supp_restrict_subset _ _) Set.disjoint_sdiff_right
    have ha : b₁.restrict (F.nodes \ J₀) ∈ extraWords F J₀ := by
      refine ⟨Fac.fin_restrict hpair1.2.1 _, Fac.supp_restrict_subset _ _, fun r => ?_⟩
      by_contra hne
      have h1 : r ∈ D Th.zero := hcoh (Fac.supp_restrict_subset _ _ (Fac.mem_supp_of_fin hne))
      exact Fac.not_isNode_of_mem_zero Th.isZero_zero h1
        (hpair1.2.2.2.1 r (Fac.fin_ne_of_restrict hne))
    exact S.core hS hQ hD h0 hγα hγM h1cut S.zero_cut h01 hkh hFM hFA hFJ hts hdist
      (cle_trans hcq h13) (cle_trans hcq hqk) (Fac.supp_restrict_subset b₁ J₀) ha
      ⟨hpair1.1, factor_restrict hJ₀d hpair1.2⟩ (by rw [hsplit]; exact hforce1)

end Setting

end

end Comp

end OCA
