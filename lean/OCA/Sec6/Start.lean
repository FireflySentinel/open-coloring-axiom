import OCA.Sec6.Mix
import OCA.Forcing.TwoStep
import OCA.Lemma1
import OCA.L2.Defs

/-!
# PROOF.md §6: the beginning of the proof of Lemma 7

「由 (14)、强迫的最大原则及 `S[I]` 的 ccc，有一个 `S[I]` 点码 `x`，被 `1_{S[I]}` 迫使属于
`X(𝒴)` 且避开全部这些颜色。该码是地面的可数数据。」

Below a condition `q` of `C_γ` and for countably many unary colors `E_j` supported by `I`:

* (14) says that the pairs `(p', s')` with `s'` supported by `I`, below an entry `(p₀, s₀, y)` of
  the table and forcing `y ∉ ⋃ E_j`, are dense among the pairs whose word is supported by `I`;
* `S[I]` (the words supported by `I`, `LI γ I`) is ccc in `V[H_γ]` (Lemma 2 and Lemma 1), so a
  countable maximal antichain `(a_k)` of such words is decided below some `p' ≤ q`
  (`TwoStep.PairRep.exists_good_anti`);
* the point code `x = mixCode a y` reads as `y_k` below `a_k` (`OCA/Sec6/Mix.lean`).
-/

namespace OCA

open Classical

noncomputable section

namespace Sec6

/-- `Word.empty` is the largest word. -/
@[reducible] def wordOrderTop : OrderTop Word where
  top := Word.empty
  le_top _ := Word.le_def.2 ⟨fun _ => List.nil_prefix, fun _ _ => Finset.empty_subset _⟩

attribute [local instance] wordOrderTop

variable {γ : Th} {I : Set Node}

/-- `⟦w ∈ S[I]⟧` in `C_γ`: `w` is legal and supported by `I`. -/
def legI (γ : Th) (I : Set Node) (w : Word) : RO (C γ) :=
  RO.reg {p : C γ | p.val ∈ Sok γ w ∧ w.supp ⊆ I}

theorem empty_supp_subset (J : Set Node) : Word.empty.supp ⊆ J := by
  rintro n (⟨i, -, hi⟩ | ⟨k, hk⟩)
  · exact absurd rfl hi
  · exact absurd rfl hk

theorem legI_top : legI γ I Word.empty = ⊤ :=
  eq_top_iff.2 fun p _ => RO.subset_reg ⟨L2.Sok_empty _ _, empty_supp_subset I⟩

/-- `S[I]` over `C_γ`, as a two-step iteration given by legality values. -/
def LI (γ : Th) (I : Set Node) : TwoStep.LegalData (C γ) Word := ⟨legI γ I, legI_top⟩

theorem supp_of_forces_legI {p : C γ} {w : Word} (h : p ⊩ legI γ I w) : w.supp ⊆ I := by
  obtain ⟨_, -, t, ht, -⟩ := RO.mem_reg.1 h p le_rfl
  exact ht.2

theorem exists_sok_of_forces_legI {p : C γ} {w : Word} (h : p ⊩ legI γ I w) :
    ∀ q ≤ p, ∃ r ≤ q, r.val ∈ Sok γ w := by
  intro q hq
  obtain ⟨r, hr, t, ht, hrt⟩ := RO.mem_reg.1 h q hq
  exact ⟨r, hr, L2.Sok_mono le_rfl ⟨r.mem, t.mem, hrt⟩ ht.1⟩

theorem forces_legI_restrict (hI : I ⊆ Dlt γ) (hId : DownClosed I) (p : C γ) {w : Word}
    (hw : p.val ∈ Sok γ w) : p ⊩ legI γ I (w.restrict I) :=
  RO.subset_reg ⟨lemma1_restrict hI hId p.mem hw, L1.supp_restrict_subset w I⟩

/-- `S[I]` is ccc in `V[H_γ]` (from `S_γ` ccc in `V[H_γ]`, Lemma 2, through Lemma 1). -/
theorem iccc (h2 : CCCin (γ : WithTop Th) (γ : WithTop Th)) (hI : I ⊆ Dlt γ)
    (hId : DownClosed I) : (LI γ I).ICCC := by
  intro A
  refine le_trans ?_ (h2 A)
  rw [le_iff_forall_forces]
  intro q hq
  obtain ⟨hs, ha⟩ := forces_inf.1 hq
  have hsub : ∀ w, ∀ r ≤ q, r ⊩ A w → r ⊩ legI γ I w := SName.forces_subset.1 hs
  refine forces_inf.2 ⟨SName.forces_subset.2 fun w r hr hA => ?_, ?_⟩
  · have h1 := hsub w r hr hA
    refine RO.mem_reg.2 fun r' hr' => ?_
    obtain ⟨r'', hr'', t, ht, hrt⟩ := RO.mem_reg.1 h1 r' hr'
    exact ⟨r'', hr'', t, ht.1, hrt⟩
  · unfold antiRO
    refine forces_iInf.2 fun v => forces_iInf.2 fun w => forces_iInf.2 fun hvw =>
      forces_himp.2 fun r hr hAvw => forces_compl.2 fun r' hr' hc => ?_
    obtain ⟨hAv, hAw⟩ := forces_inf.1 hAvw
    have hvI := supp_of_forces_legI (hsub v r hr hAv)
    have hwI := supp_of_forces_legI (hsub w r hr hAw)
    -- compatibility in `S_γ` gives compatibility in `S[I]`
    have hcI : r' ⊩ (LI γ I).compat v w := by
      refine forces_of_dense fun r1 hr1 => ?_
      obtain ⟨r2, hr2, u, hu⟩ := forces_iSup.1 (hc.mono hr1) r1 le_rfl
      obtain ⟨r3, hr3, huv, hu'⟩ := forces_iSup.1 hu r2 le_rfl
      obtain ⟨r4, hr4, huw, hleg⟩ := forces_iSup.1 hu' r3 le_rfl
      obtain ⟨r5, hr5, t, ht, hrt⟩ := RO.mem_reg.1 hleg r4 le_rfl
      have hr5u : r5.val ∈ Sok γ u := L2.Sok_mono le_rfl ⟨r5.mem, t.mem, hrt⟩ ht
      refine ⟨r5, hr5.trans (hr4.trans (hr3.trans hr2)), ?_⟩
      refine forces_iSup_of (u.restrict I) (forces_iSup_of (L1.restrict_le_of_supp huv hvI)
        (forces_iSup_of (L1.restrict_le_of_supp huw hwI) ?_))
      exact forces_legI_restrict hI hId r5 hr5u
    have hanti := forces_iInf.1 (forces_iInf.1 (forces_iInf.1 ha v) w) hvw
    exact hcI.not_compl (forces_himp.1 hanti r' (hr'.trans hr) (hAvw.mono hr'))

/-! ## The point code -/

/-- (14) for the table `τ.tab` (the body of `OCA.Cond14`). -/
def Sel14 (γ : Th) (I : Set Node) (τ : TypeData) : Prop :=
  ∀ p ∈ Cs γ, ∀ s : Word, s.supp ⊆ I → p ∈ Sok γ s →
  ∀ E : ℕ → CCode, (∀ j, (∃ i, (E j).dim = {i}) ∧ (E j).Ctbl ∧ (∀ w ∈ (E j).words, w.Fin) ∧
      (E j).nodes ⊆ I) →
    ∃ (p' : Cond) (s' : Word) (x : Cond × Word × PCode)
      (h : (p', s') ∈ PSet spec (cliqueVal spec) γ γ),
      Cle γ p' p ∧ s' ≤ s ∧ s'.supp ⊆ I ∧ x ∈ τ.tab ∧ Cle γ p' x.1 ∧ s' ≤ x.2.1 ∧
      (⟨(p', s'), h⟩ : PG spec γ) ⊩ ⨅ j, (memF wordAtom (E j) (fun _ => codeBits x.2.2)).valᶜ

/-- The beginning of the proof of Lemma 7. -/
theorem start_of (h2 : CCCin (γ : WithTop Th) (γ : WithTop Th)) (hI : I ⊆ Dlt γ)
    (hId : DownClosed I) {τ : TypeData}
    (htab : ∀ x ∈ τ.tab, x.2.2.Ctbl ∧ (∀ w ∈ x.2.2.words, w.Fin) ∧ x.2.2.nodes ⊆ I)
    (h14 : Sel14 γ I τ) (q : Cond) (hq : q ∈ Cs γ) (E : ℕ → CCode)
    (hE : ∀ j, (∃ i, (E j).dim = {i}) ∧ (E j).Ctbl ∧ (∀ w ∈ (E j).words, w.Fin) ∧
      (E j).nodes ⊆ I) :
    ∃ q', Cle γ q' q ∧ ∃ y : PCode, y.Ctbl ∧ (∀ w ∈ y.words, w.Fin) ∧ y.nodes ⊆ I ∧
      q' ∈ forcedOne spec γ (inXRO spec γ τ (codeBits y) ⊓
        ⨅ j, (memF wordAtom (E j) (fun _ => codeBits y)).valᶜ) := by
  let L := LI γ I
  let R := L.condRep
  have hcc : CountablyClosed (C γ) := countablyClosed_C γ
  have hccc : L.ICCC := iccc h2 hI hId
  -- the dense set given by (14)
  let D : Set L.Cond := {z | z.c.val ∈ Sok γ z.w ∧ ∃ ent ∈ τ.tab, Cle γ z.c.val ent.1 ∧
    z.w ≤ ent.2.1 ∧ ∀ h : (z.c.val, z.w) ∈ PSet spec (cliqueVal spec) γ γ,
      (⟨_, h⟩ : PG spec γ) ⊩ ⨅ j, (memF wordAtom (E j) (fun _ => codeBits ent.2.2)).valᶜ}
  have hD : ∀ y : L.Cond, R.c y ≤ ⟨q, hq⟩ → R.w y ≤ ⊤ → ∃ z ≤ y, z ∈ D := by
    intro y _ _
    obtain ⟨r, hr, hrs⟩ := exists_sok_of_forces_legI y.ok y.c le_rfl
    have hyI := supp_of_forces_legI y.ok
    obtain ⟨p', s', ent, h, hp'r, hs', hs'I, hent, hp'ent, hs'ent, hf⟩ :=
      h14 r.val r.mem y.w hyI hrs E hE
    obtain ⟨_, _, hle⟩ := hp'r
    refine ⟨⟨⟨p', h.1⟩, s', RO.subset_reg ⟨h.2, hs'I⟩⟩, ⟨hle.trans hr, hs'⟩, h.2, ent, hent,
      hp'ent, hs'ent, fun _ => hf⟩
  obtain ⟨p', hp', Q, hgood, hanti⟩ := R.exists_good_anti hcc hccc ⟨q, hq⟩ ⊤ D hD
  have hQne : Q.Nonempty := by
    obtain ⟨w, hw, -⟩ := hgood.2.2 (L.emb p') le_rfl le_rfl
    exact ⟨w, hw⟩
  obtain ⟨a, ha⟩ := hgood.1.exists_eq_range hQne
  have haQ : ∀ k, a k ∈ Q := fun k => by rw [ha]; exact ⟨k, rfl⟩
  -- the data attached to the words of `Q`
  have hdat : ∀ w ∈ Q, ∃ d ∈ D, p' ≤ d.c ∧ w ≤ d.w := fun w hw => (hgood.2.1 w hw).2.2
  haveI : Nonempty L.Cond := ⟨L.emb p'⟩
  choose! dW hdD hdc hdw using hdat
  have hentW : ∀ w ∈ Q, ∃ ent ∈ τ.tab, Cle γ (dW w).c.val ent.1 ∧ (dW w).w ≤ ent.2.1 ∧
      ∀ h : ((dW w).c.val, (dW w).w) ∈ PSet spec (cliqueVal spec) γ γ,
        (⟨_, h⟩ : PG spec γ) ⊩ ⨅ j, (memF wordAtom (E j) (fun _ => codeBits ent.2.2)).valᶜ :=
    fun w hw => (hdD w hw).2
  haveI : Nonempty (Cond × Word × PCode) := ⟨(Cond.one, Word.empty, ⟨∅⟩)⟩
  choose! entW hentT hent1 hent2 hentF using hentW
  let ent : ℕ → Cond × Word × PCode := fun k => entW (a k)
  have haI : ∀ k, (a k).supp ⊆ I := fun k => supp_of_forces_legI (hgood.2.1 (a k) (haQ k)).1
  -- set-level legality of all `a k` below one condition
  obtain ⟨p'', hp'', hp''S⟩ := countably_closed_meet hcc p'
    (fun k => {r : C γ | r.val ∈ Sok γ (a k)})
    (fun k r hr => exists_sok_of_forces_legI (hgood.2.1 (a k) (haQ k)).1 r hr)
    (fun k r r' hr' hr => L2.Sok_mono le_rfl ⟨r'.mem, r.mem, hr'⟩ hr)
  have hq0 : (p''.val, Word.empty) ∈ PSet spec (cliqueVal spec) γ γ := ⟨p''.mem, L2.Sok_empty _ _⟩
  have hak : ∀ k, (p''.val, a k) ∈ PSet spec (cliqueVal spec) γ γ := fun k => ⟨p''.mem, hp''S k⟩
  have hp''p' : p'' ≤ p' := hp''
  -- pairwise incompatibility
  have hinc : ∀ k l, a l ≠ a k →
      ¬ Compat (⟨(p''.val, a k), hak k⟩ : PG spec γ) ⟨(p''.val, a l), hak l⟩ := by
    rintro k l hlk ⟨z, hzk, hzl⟩
    have hA := hanti (a k) (haQ k) (a l) (haQ l) (Ne.symm hlk)
    let z' : C γ := ⟨z.val.1, z.mem.1⟩
    have hz' : z' ≤ p' := hzk.1.trans hp''p'
    have hc : z' ⊩ L.compat (a k) (a l) :=
      forces_iSup_of (z.val.2.restrict I) (forces_iSup_of
        (L1.restrict_le_of_supp hzk.2 (haI k)) (forces_iSup_of
          (L1.restrict_le_of_supp hzl.2 (haI l)) (forces_legI_restrict hI hId z' z.mem.2)))
    exact hc.not_compl (hA.mono hz')
  -- predensity in `C_γ * S_γ`
  have hpre : (⟨(p''.val, Word.empty), hq0⟩ : PG spec γ) ⊩
      ⨆ k, (BForm.meets (wordAtom (a k) : Set (PG spec γ))).val := by
    refine forces_iSup.2 fun c hc => ?_
    let c' : C γ := ⟨c.val.1, c.mem.1⟩
    have hc' : c' ≤ p' := hc.1.trans hp''p'
    let y : L.Cond := ⟨c', c.val.2.restrict I, forces_legI_restrict hI hId c' c.mem.2⟩
    obtain ⟨w, hwQ, z, hzy, hzc, hzw⟩ := hgood.2.2 y hc' le_top
    obtain ⟨k, rfl⟩ : w ∈ Set.range a := by rw [← ha]; exact hwQ
    obtain ⟨r, hr, hrz⟩ := exists_sok_of_forces_legI z.ok z.c le_rfl
    have hzI := supp_of_forces_legI z.ok
    have hrc : r ≤ c' := hr.trans hzy.1
    have hrS : r.val ∈ Sok γ c.val.2 := L2.Sok_mono le_rfl ⟨r.mem, c'.mem, hrc⟩ c.mem.2
    obtain ⟨hm, hm1, hm2⟩ := lemma1_reduction hI hId r.mem hrS hrz hzI hzy.2
    let e : PG spec γ := ⟨(r.val, z.w.merge c.val.2), r.mem, hm⟩
    refine ⟨e, ⟨hrc, hm2⟩, k, forces_meets_of_mem ?_⟩
    show z.w.merge c.val.2 ≤ a k
    exact hm1.trans hzw
  -- the entries
  have hle1 : ∀ k, Cle γ p''.val (ent k).1 := by
    intro k
    obtain ⟨h1, h2, h3⟩ := hent1 (a k) (haQ k)
    exact ⟨p''.mem, h2, le_trans (hp''p'.trans (hdc (a k) (haQ k))) h3⟩
  have hle2 : ∀ k, a k ≤ (ent k).2.1 := fun k => (hdw (a k) (haQ k)).trans (hent2 (a k) (haQ k))
  have havoid : ∀ k, (⟨(p''.val, a k), hak k⟩ : PG spec γ) ⊩
      ⨅ j, (memF wordAtom (E j) (fun _ => codeBits (ent k).2.2)).valᶜ := by
    intro k
    have hdk := hdD (a k) (haQ k)
    have hf := hentF (a k) (haQ k) ⟨(dW (a k)).c.mem, hdk.1⟩
    exact hf.mono ⟨hp''p'.trans (hdc (a k) (haQ k)), hdw (a k) (haQ k)⟩
  have hmix := forcedOne_mix hq0 hak hinc (fun k l hkl => by simp only [ent, hkl]) hpre
    (fun k => hentT (a k) (haQ k)) hle1 hle2 havoid
  refine ⟨p''.val, ⟨p''.mem, hq, hp''p'.trans hp'⟩, mixCode a fun k => (ent k).2.2, ?_, ?_, ?_,
    hmix⟩
  · exact mixCode_ctbl fun k => (htab _ (hentT (a k) (haQ k))).1
  · exact mixCode_words_fin (fun k => (hp''S k).1) fun k => (htab _ (hentT (a k) (haQ k))).2.1
  · exact mixCode_nodes haI fun k => (htab _ (hentT (a k) (haQ k))).2.2

end Sec6

end

end OCA
