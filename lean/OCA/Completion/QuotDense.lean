import OCA.Completion.Steps
import OCA.Pair.Concrete
import OCA.CCC

/-!
# §6.1: the witnesses of the first kind exist

For a positive stage `γ`, a downward closed `J₀ ⊆ D_{<γ}` and a color `F`, below every condition of
`C_γ` there is one deciding, for every finite Cohen word `a` on the nodes of `F` outside `J₀`, an
`S[J₀]`-code `W a` of the set of points of the `S[J₀]`-extension which `a` forces into `F`
(`quotDense : QuotDense`).

"The codes exist by the maximum principle and the ccc of the indicated complete suborders": the box
values `N σ = ⟦a ⊩ F ∩ σ ≠ ∅⟧` in `C_γ * S[J₀]` never meet two crossing boxes, since `a` is
compatible with every condition of `S[J₀]`; `S[J₀]` is ccc in `V[H_γ]` (Proposition 4.2 and Lemma
4.1 (ii), `Pair.LJ_iccc`), so `N` has a countable tree code on `J₀` (`Pair.exists_tree_code`).  The
countably many words `a` are handled one after the other by the countable closure of `C_γ`.
-/

namespace OCA

namespace Comp

open Classical

noncomputable section

attribute [local instance] Pair.wordTop

/-! ## Finite Cohen words -/

theorem ccode_nodes_countable {F : CCode} (hF : F.Ctbl) (hw : ∀ w ∈ F.words, w.Fin) :
    F.nodes.Countable :=
  (ccode_words_countable hF).biUnion fun w h => (word_supp_finite (hw w h)).countable

theorem extraWords_countable {F : CCode} (hF : F.Ctbl) (hw : ∀ w ∈ F.words, w.Fin)
    (J₀ : Set Node) : (extraWords F J₀).Countable := by
  have hL : (F.nodes \ J₀).Countable := (ccode_nodes_countable hF hw).mono Set.sdiff_subset
  let L' : Set Dl := {i | Node.cohen i ∈ F.nodes \ J₀}
  have hL' : L'.Countable := hL.preimage fun _ _ h => Node.cohen.inj h
  let gr : Word → Set (Dl × List Bool) := fun a => {e | a.str e.1 = e.2 ∧ e.2 ≠ []}
  have hgr : Set.InjOn gr (extraWords F J₀) := by
    intro a ha b hb h
    refine Fac.word_ext (fun i => ?_) fun r => by rw [ha.2.2 r, hb.2.2 r]
    by_cases hai : a.str i = []
    · by_cases hbi : b.str i = []
      · rw [hai, hbi]
      · have h1 : (i, b.str i) ∈ gr b := ⟨rfl, hbi⟩
        rw [← h] at h1
        exact h1.1
    · have h1 : (i, a.str i) ∈ gr a := ⟨rfl, hai⟩
      rw [h] at h1
      exact h1.1.symm
  have hsub : gr '' extraWords F J₀ ⊆
      {t | t.Finite ∧ t ⊆ L' ×ˢ (Set.univ : Set (List Bool))} := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨(ha.1.1.image fun i => (i, a.str i)).subset ?_, ?_⟩
    · rintro ⟨i, s⟩ ⟨h1, h2⟩
      simp only at h1 h2
      exact ⟨i, by show a.str i ≠ []; rw [h1]; exact h2, by show (i, a.str i) = (i, s); rw [h1]⟩
    · rintro ⟨i, s⟩ ⟨h1, h2⟩
      simp only at h1 h2
      exact ⟨ha.2.1 (Or.inl ⟨i, rfl, by rw [h1]; exact h2⟩), trivial⟩
  exact Set.MapsTo.countable_of_injOn (Set.mapsTo_image gr _) hgr
    ((Set.countable_ofPred_finite_subset (hL'.prod Set.countable_univ)).mono hsub)

theorem empty_mem_extraWords (F : CCode) (J₀ : Set Node) : Word.empty ∈ extraWords F J₀ :=
  ⟨Word.empty_fin, by rw [Word.supp_empty]; exact Set.empty_subset _, fun _ => rfl⟩

/-- A finite Cohen word outside `J₀` is compatible with every condition of `S[J₀]`. -/
theorem cohen_free {γ : Th} (h0 : ¬ γ.IsZero) {J₀ : Set Node} (hJ : DownClosed J₀) {F : CCode}
    {a : Word} (ha : a ∈ extraWords F J₀) (c : PG spec γ) (hc : c.val.2.supp ⊆ J₀) :
    ∃ e ≤ c, e ∈ (wordAtom a : Set (PG spec γ)) := by
  have hdisj : Disjoint J₀ a.supp := Set.disjoint_left.2 fun n hn hna => (ha.2.1 hna).2 hn
  have haD : a.supp ⊆ D Th.zero := by
    rintro n (⟨i, rfl, -⟩ | hn)
    · show Node.cohen i ∈ (spec Th.zero).nodes
      rw [spec_nodes_zero]
      exact ⟨i, rfl⟩
    · exact absurd (ha.2.2 n) hn
  have hfin : (c.val.2.merge a).Fin := Fac.fin_merge c.mem.2.1 ha.1
  have hsupp : (c.val.2.merge a).supp ⊆ J₀ ∪ a.supp :=
    (Fac.supp_merge _ _).trans (Set.union_subset_union hc le_rfl)
  have hleg : c.val.1 ∈ Sok (γ : WithTop Th) (c.val.2.merge a) := by
    refine (factor_decomp_zero Th.isZero_zero hJ haD c.mem.1 hfin hsupp).2 ⟨?_, ?_, fun _ => ?_⟩
    · rw [Fac.merge_restrict_left hc le_rfl hdisj]
      exact c.mem.2
    · rw [Fac.merge_restrict_right hc le_rfl hdisj]
      exact ha.2.2
    · exact Th.coe_lt_coe.2 (Th.zero_lt_of_not_isZero h0)
  refine ⟨⟨(c.val.1, c.val.2.merge a), c.mem.1, hleg⟩, ⟨le_rfl, ?_⟩, Fac.merge_le_right _ _⟩
  refine Fac.merge_le_left hc ?_
  rw [Fac.restrict_eq_empty fun n hn hnJ => Set.disjoint_left.1 hdisj hnJ hn]
  exact Word.le_empty _

/-! ## Values of codes through their words -/

section Congr

variable {W : Type}

theorem PtCode.eval_congr_words {g g' : Set W} {y : PtCode W}
    (h : ∀ w ∈ y.words, w ∈ g ↔ w ∈ g') : y.eval g = y.eval g' := by
  have key : ∀ (n : ℕ) (b : Bool), (∃ w ∈ g, (n, b, w) ∈ y.entries) ↔
      ∃ w ∈ g', (n, b, w) ∈ y.entries := by
    intro n b
    constructor
    · rintro ⟨w, hw, he⟩
      exact ⟨w, (h w ⟨n, b, he⟩).1 hw, he⟩
    · rintro ⟨w, hw, he⟩
      exact ⟨w, (h w ⟨n, b, he⟩).2 hw, he⟩
  funext n
  show (if ∃ w ∈ g, (n, false, w) ∈ y.entries then 0
      else if ∃ w ∈ g, (n, true, w) ∈ y.entries then 1 else 2) =
    (if ∃ w ∈ g', (n, false, w) ∈ y.entries then 0
      else if ∃ w ∈ g', (n, true, w) ∈ y.entries then 1 else 2)
  simp only [key]

theorem ColorCode.eval_congr_words {g g' : Set W} :
    ∀ {F : ColorCode W}, (∀ w ∈ F.words, w ∈ g ↔ w ∈ g') → F.eval g = F.eval g'
  | .tree d T, h => by
    show ColorCode.clean d (treeSet d {σ | ∃ w ∈ g, (σ, w) ∈ T}) =
      ColorCode.clean d (treeSet d {σ | ∃ w ∈ g', (σ, w) ∈ T})
    congr 3
    ext σ
    constructor
    · rintro ⟨w, hw, he⟩
      exact ⟨w, (h w ⟨σ, he⟩).1 hw, he⟩
    · rintro ⟨w, hw, he⟩
      exact ⟨w, (h w ⟨σ, he⟩).2 hw, he⟩
  | .dop F e σ τ, h => by
    show ColorCode.clean e (Dop F.dim e σ τ (F.eval g)) =
      ColorCode.clean e (Dop F.dim e σ τ (F.eval g'))
    rw [ColorCode.eval_congr_words (F := F) h]
  | .sec F e y, h => by
    show ColorCode.clean (F.dim \ e) (Sec e (evalTuple g y) (F.eval g)) =
      ColorCode.clean (F.dim \ e) (Sec e (evalTuple g' y) (F.eval g'))
    have h1 : F.eval g = F.eval g' :=
      ColorCode.eval_congr_words (F := F) fun w hw => h w (Or.inl hw)
    have h2 : evalTuple g y = evalTuple g' y := funext fun i =>
      PtCode.eval_congr_words fun w hw => h w (Or.inr (Set.mem_iUnion.2 ⟨i, hw⟩))
    rw [h1, h2]

variable {P : Type} [Preorder P]

/-- The values of `x ∈ F` depend on the atoms only through the words of the codes. -/
theorem val_memF_congr_atoms {atom atom' : W → Set P} {F : ColorCode W} {x : ℕ → PtCode W}
    (hF : ∀ w ∈ F.words, atom w = atom' w) (hx : ∀ i, ∀ w ∈ (x i).words, atom w = atom' w) :
    (memF atom F (fun i => (x i).bits atom)).val =
      (memF atom' F (fun i => (x i).bits atom')).val := by
  refine BForm.val_eq_of_holds fun G _ _ _ => ?_
  rw [holds_memF_bits, holds_memF_bits]
  have hg : ∀ w, (∃ i, w ∈ (x i).words) ∨ w ∈ F.words →
      (w ∈ genWords atom G ↔ w ∈ genWords atom' G) := by
    rintro w (⟨i, hw⟩ | hw)
    · show (G ∩ atom w).Nonempty ↔ (G ∩ atom' w).Nonempty
      rw [hx i w hw]
    · show (G ∩ atom w).Nonempty ↔ (G ∩ atom' w).Nonempty
      rw [hF w hw]
  have h1 : evalTuple (genWords atom G) x = evalTuple (genWords atom' G) x := funext fun i =>
    PtCode.eval_congr_words fun w hw => hg w (Or.inl ⟨i, hw⟩)
  rw [h1, ColorCode.eval_congr_words fun w hw => hg w (Or.inr hw)]

/-- A color does not meet two crossing boxes. -/
theorem meetsF_crossing_bot (atom : W → Set P) (F : ColorCode W) {σ τ : Stem}
    (h : Crossing F.dim σ τ) : (meetsF atom F σ).val ⊓ (meetsF atom F τ).val = ⊥ := by
  have key := BForm.val_le_of_holds (φ := BForm.and (meetsF atom F σ) (meetsF atom F τ))
    (ψ := BForm.bot) fun G _ _ _ hG => by
      rw [BForm.holds_and, holds_meetsF, holds_meetsF] at hG
      obtain ⟨⟨x, hxF, hxσ⟩, ⟨y, hyF, hyτ⟩⟩ := hG
      exact absurd (h.gAdjOn hxσ hyτ) ((isColor_eval _ F).2.2 x hxF y hyF)
  rw [BForm.val_and, BForm.val_bot] at key
  exact le_bot_iff.1 key

/-- Membership in a color implies that the color meets the box of the restriction. -/
theorem memF_inf_tupleStemF_le (atom : W → Set P) (F : ColorCode W) (x : ℕ → Bits P) (m : ℕ)
    (ρ : LevelStem F.dim m) :
    (memF atom F x).val ⊓ (tupleStemF x F.dim m ρ).val ≤ (meetsF atom F ρ.toStem).val := by
  have key := BForm.val_le_of_holds (φ := BForm.and (memF atom F x) (tupleStemF x F.dim m ρ))
    (ψ := meetsF atom F ρ.toStem) fun G _ _ _ h => by
      rw [BForm.holds_and, holds_memF, holds_tupleStemF] at h
      rw [holds_meetsF]
      refine ⟨readTuple x G, h.1, ?_⟩
      rw [← h.2]
      exact mem_boxSet_restr_self _ _ _
  simpa only [BForm.val_and] using key

end Congr

/-! ## The projection onto `C_γ * S[J₀]` -/

section Base

variable {γ : Th} {J₀ : Set Node}

/-- `(p, s) ↦ (p, s|J₀)`, from `C_γ * S_γ` onto `C_γ * S[J₀]`. -/
def piB (hJ : DownClosed J₀) (z : PG spec γ) : Pair.PB γ J₀ :=
  ⟨Fac.projP hJ z, Fac.supp_restrict_subset _ _⟩

theorem projP_eq (hJ : DownClosed J₀) {z : PG spec γ} (hz : z.val.2.supp ⊆ J₀) :
    Fac.projP hJ z = z :=
  Fac.PT.ext' (by rw [Fac.projP_val, Fac.restrict_eq_self hz])

theorem piB_of_mem (hJ : DownClosed J₀) (b : Pair.PB γ J₀) : piB hJ b.val = b :=
  Subtype.ext (projP_eq hJ b.prop)

theorem piB_isProj (hJ : DownClosed J₀) : L2.IsProj (piB (γ := γ) hJ) where
  mono _ _ h := (Fac.projP_isRes le_rfl hJ).mono h
  lift z y hy := by
    have hπ := Fac.projP_isRes (le_refl (γ : WithTop Th)) hJ
    obtain ⟨z', h1, h2⟩ := hπ.red (show y.val ≤ Fac.projP hJ z from hy)
    refine ⟨z', h2, ?_⟩
    show Fac.projP hJ z' ≤ y.val
    have h3 := hπ.mono h1
    rwa [hπ.idem, projP_eq hJ y.prop] at h3

theorem pre_atom_eq (hJ : DownClosed J₀) {w : Word} (hw : w.supp ⊆ J₀) :
    L2.pre (piB (γ := γ) hJ) ((Pair.repB γ J₀).atom w) = wordAtom w := by
  ext z
  constructor
  · rintro ⟨b, hb, hzb⟩
    exact (Fac.le_restrict z.val.2 J₀).trans (hzb.2.trans hb)
  · intro hz
    exact ⟨piB hJ z, Fac.restrict_le_of_supp hz hw, le_rfl⟩

/-- Forcing a pulled-back formula at `z` is forcing it at the projection of `z`. -/
theorem forces_preF (hJ : DownClosed J₀) (φ : BForm (Pair.PB γ J₀)) (z : PG spec γ) :
    z ⊩ (L2.preF (piB hJ) φ).val ↔ piB hJ z ⊩ φ.val := by
  rw [L2.val_preF (piB_isProj hJ)]
  exact L2.forces_pull (piB_isProj hJ)

/-- `x ∈ W` for codes supported by `J₀`, read in `C_γ * S_γ` and in `C_γ * S[J₀]`. -/
theorem forces_memF_iff_B (hJ : DownClosed J₀) {W : CCode} (hW : W.nodes ⊆ J₀) {x : ℕ → PCode}
    (hx : ∀ i, (x i).nodes ⊆ J₀) (z : PG spec γ) :
    z ⊩ (memF wordAtom W (fun i => codeBits (x i))).val ↔
      piB hJ z ⊩ (memF (Pair.repB γ J₀).atom W
        (fun i => (x i).bits (Pair.repB γ J₀).atom)).val := by
  rw [← forces_preF hJ, L2.preF_memF]
  simp only [L2.preBits_bits]
  rw [val_memF_congr_atoms (atom' := wordAtom) (fun w hw => pre_atom_eq hJ fun m hm =>
      hW (Set.mem_iUnion₂.2 ⟨w, hw, hm⟩))
    (fun i w hw => pre_atom_eq hJ fun m hm => hx i (Set.mem_iUnion₂.2 ⟨w, hw, hm⟩))]
  rfl

theorem forces_tupleStemF_iff_B (hJ : DownClosed J₀) {x : ℕ → PCode}
    (hx : ∀ i, (x i).nodes ⊆ J₀) (d : Finset ℕ) (m : ℕ) (ρ : LevelStem d m) (z : PG spec γ) :
    z ⊩ (tupleStemF (fun i => codeBits (x i)) d m ρ).val ↔
      piB hJ z ⊩ (tupleStemF (fun i => (x i).bits (Pair.repB γ J₀).atom) d m ρ).val := by
  rw [← forces_preF hJ, L2.preF_tupleStemF]
  have h : ∀ i, L2.preBits (piB (γ := γ) hJ) ((x i).bits (Pair.repB γ J₀).atom) =
      codeBits (x i) := by
    intro i
    rw [L2.preBits_bits]
    funext n b
    exact Set.iUnion₂_congr fun w hw => pre_atom_eq hJ fun m hm =>
      hx i (Set.mem_iUnion₂.2 ⟨w, ⟨n, b, hw⟩, hm⟩)
  simp only [h]

end Base

/-! ## One witness -/

/-- The property of `W` read in `C_γ * S_γ`, from the property used in `QuotValid`: a pair
`(c, b ∪ a)` forcing `φ` gives `(c, b) ⊩ a ∈ G → φ`. -/
theorem forces_himp_of_merge {γ : Th} {c : Cond} {b a : Word} {φ : RO (PG spec γ)}
    (hpair : (c, b) ∈ PSet spec (cliqueVal spec) γ γ) (h : ForcesP γ c (b.merge a) φ) :
    (⟨(c, b), hpair⟩ : PG spec γ) ⊩ ((BForm.meets (wordAtom a : Set (PG spec γ))).val ⇨ φ) := by
  obtain ⟨hm, hf⟩ := h
  refine forces_himp.2 fun e he hea => forces_of_dense fun e' he' => ?_
  have h1 := hea.mono he'
  rw [BForm.val_meets] at h1
  obtain ⟨e'', he'', a', ha', he''a⟩ := forces_biSup_ι.1 h1 e' le_rfl
  refine ⟨e'', he'', hf.mono ?_⟩
  have h2 : e'' ≤ ⟨(c, b), hpair⟩ := he''.trans (he'.trans he)
  refine ⟨h2.1, fun i => ?_, fun r => ?_⟩
  · rw [Fac.merge_str]
    split_ifs
    · exact h2.2.1 i
    · exact (he''a.2.trans ha').1 i
  · rw [Fac.merge_fin]
    exact Finset.union_subset (h2.2.2 r) ((he''a.2.trans ha').2 r)

/-- Below every condition of `C_γ` there is a code on `J₀` of the points forced by `a` into `F`. -/
theorem exists_quot_witness {γ : Th} (h0 : ¬ γ.IsZero) {J₀ : Set Node} (hJ : DownClosed J₀)
    (F : CCode) {a : Word} (ha : a ∈ extraWords F J₀) (q : C γ) :
    ∃ q' ≤ q, ∃ W, CodeOK W J₀ F.dim ∧ QuotValid γ J₀ F a W q'.val := by
  set d := F.dim with hd
  let R := Pair.repB γ J₀
  let ψ : Stem → RO (PG spec γ) := fun σ =>
    (BForm.meets (wordAtom a : Set (PG spec γ))).val ⇨ (meetsF wordAtom F σ).val
  let N : Stem → RO (Pair.PB γ J₀) := fun σ => RO.reg {b | (b.val : PG spec γ) ⊩ ψ σ}
  have hπ := piB_isProj (γ := γ) hJ
  have hN1 : ∀ (z : PG spec γ) σ, piB hJ z ⊩ N σ → z ⊩ ψ σ := by
    intro z σ hz
    refine forces_of_dense fun z' hz' => ?_
    obtain ⟨b, hb, t, ht, hbt⟩ := RO.mem_reg.1 hz (piB hJ z') (hπ.mono hz')
    obtain ⟨z'', hz'', hz''b⟩ := hπ.lift z' b hb
    refine ⟨z'', hz'', ?_⟩
    have h1 : z'' ≤ (piB hJ z'').val := (Fac.projP_isRes le_rfl hJ).le_proj z''
    have h2 : (piB hJ z'').val ≤ t.val := hz''b.trans hbt
    exact (show (t.val : PG spec γ) ⊩ ψ σ from ht).mono (h1.trans h2)
  have hN2 : ∀ (b : Pair.PB γ J₀) σ, (b.val : PG spec γ) ⊩ ψ σ → b ⊩ N σ :=
    fun _ _ h => RO.subset_reg h
  have hN : ∀ σ τ, Crossing d σ τ → N σ ⊓ N τ = ⊥ := by
    intro σ τ hcr
    refine le_bot_iff.1 (le_iff_forall_forces.2 fun b' hb' => ?_)
    obtain ⟨h1, h2⟩ := forces_inf.1 hb'
    have hz1 := hN1 b'.val _ (by rw [piB_of_mem]; exact h1)
    have hz2 := hN1 b'.val _ (by rw [piB_of_mem]; exact h2)
    obtain ⟨e', he', hea⟩ := cohen_free h0 hJ ha b'.val b'.prop
    have hea' : e' ⊩ (BForm.meets (wordAtom a : Set (PG spec γ))).val := by
      rw [BForm.val_meets]
      exact forces_biSup_ι.2 fun q hq => ⟨q, le_rfl, e', hea, hq⟩
    have hm1 := forces_himp.1 hz1 e' he' hea'
    have hm2 := forces_himp.1 hz2 e' he' hea'
    exact absurd ((forces_inf.2 ⟨hm1, hm2⟩).of_le (meetsF_crossing_bot wordAtom F hcr).le)
      (not_forces_bot e')
  obtain ⟨p', hp', T, hTc, hTw, hT⟩ := Pair.exists_tree_code R (countablyClosed_C γ)
    (Pair.LJ_iccc (prop_ccc (γ : WithTop Th)) hJ) d N hN q ⊤
  let W : CCode := ColorCode.tree d T
  have hWw : ∀ w ∈ W.words, w.Fin ∧ w.supp ⊆ J₀ := by
    rintro w ⟨σ, hσ⟩
    obtain ⟨h1, -⟩ := hTw _ hσ
    obtain ⟨r, -, t, ht, -⟩ := RO.mem_reg.1 h1 p' le_rfl
    exact ⟨ht.1.1, ht.2⟩
  have hWn : W.nodes ⊆ J₀ := by
    intro m hm
    obtain ⟨w, hw, hmw⟩ := Set.mem_iUnion₂.1 hm
    exact (hWw w hw).2 hmw
  refine ⟨p', hp', W, ⟨hWn, rfl, hTc, fun w hw => (hWw w hw).1⟩, ?_⟩
  intro c' hc' b hb x hx hpair hforce
  refine ⟨hpair, ?_⟩
  let z : PG spec γ := ⟨(c', b), hpair⟩
  let zB : Pair.PB γ J₀ := ⟨z, hb⟩
  have hz := forces_himp_of_merge hpair hforce
  have hzB : zB ⊩ Pair.memB d N (fun i => (x i).bits R.atom) := by
    refine forces_iInf.2 fun m => ?_
    refine forces_of_dense fun b₁ hb₁ => ?_
    obtain ⟨b₂, hb₂, ρ, hρ⟩ := forces_iSup.1
      (show b₁ ⊩ ⨆ ρ : LevelStem d m, (tupleStemF (fun i => (x i).bits R.atom) d m ρ).val by
        rw [Pair.tupleStemF_cover]; exact forces_top b₁) b₁ le_rfl
    refine ⟨b₂, hb₂, forces_iSup_of ρ (forces_inf.2 ⟨hρ, hN2 b₂ _ ?_⟩)⟩
    have h1 : (b₂.val : PG spec γ) ⊩ (tupleStemF (fun i => codeBits (x i)) d m ρ).val :=
      (forces_tupleStemF_iff_B hJ hx d m ρ b₂.val).2 (by rw [piB_of_mem]; exact hρ)
    have h2 : (b₂.val : PG spec γ) ≤ z := hb₂.trans hb₁
    refine forces_himp.2 fun y hy hya => ?_
    have h3 := forces_himp.1 (hz.mono h2) y hy hya
    exact (forces_inf.2 ⟨h3, h1.mono hy⟩).of_le (memF_inf_tupleStemF_le wordAtom F _ m ρ)
  have hzW : zB ⊩ (memF R.atom W (fun i => (x i).bits R.atom)).val := by
    have h1 := hT zB hc'.2.2 le_top (fun i => (x i).bits R.atom)
    rw [forces_iff_ι_le] at hzB ⊢
    have h2 : ι zB ≤ ι zB ⊓ Pair.memB d N (fun i => (x i).bits R.atom) := le_inf le_rfl hzB
    rw [← h1] at h2
    exact h2.trans inf_le_right
  have hzz : piB hJ z = zB := piB_of_mem hJ zB
  exact (forces_memF_iff_B hJ hWn hx z).2 (by rw [hzz]; exact hzW)

/-! ## All witnesses -/

/-- **§6.1**: the witnesses of the first kind are decided densely. -/
theorem quotDense : QuotDense := by
  intro γ h0 J₀ hJ _ F hF hFw _ q hq
  have hEc := extraWords_countable hF hFw J₀
  obtain ⟨e, he⟩ := hEc.exists_eq_range ⟨Word.empty, empty_mem_extraWords F J₀⟩
  have heE : ∀ n, e n ∈ extraWords F J₀ := fun n => by rw [he]; exact ⟨n, rfl⟩
  obtain ⟨r, hr, hall⟩ := countably_closed_meet (countablyClosed_C γ) (⟨q, hq⟩ : C γ)
    (fun n => {r : C γ | ∃ W, CodeOK W J₀ F.dim ∧ QuotValid γ J₀ F (e n) W r.val})
    (fun n r _ => exists_quot_witness h0 hJ F (heE n) r)
    (fun n r r' hr' hD => by
      obtain ⟨W, hW1, hW2⟩ := hD
      exact ⟨W, hW1, hW2.mono ⟨r'.mem, r.mem, hr'⟩⟩)
  choose Wn hWn using hall
  let Wf : Word → CCode := fun a =>
    if h : ∃ n, e n = a then Wn (Nat.find h) else ColorCode.tree ∅ ∅
  refine ⟨r.val, Wf, ⟨r.mem, hq, hr⟩, ⟨r.mem, fun a ha => ?_⟩, hEc.image _⟩
  have h : ∃ n, e n = a := by
    rw [he] at ha
    exact ha
  have hWf : Wf a = Wn (Nat.find h) := dite_eq_left h
  rw [hWf]
  have := hWn (Nat.find h)
  rw [Nat.find_spec h] at this
  exact this

end

end Comp

end OCA
