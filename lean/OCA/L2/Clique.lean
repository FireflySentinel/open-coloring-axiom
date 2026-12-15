import OCA.L2.RStep

/-!
# Lemma 2, second part: the generic cliques of the factors `(r, n)`

* `genClique_adj`: two points of a generic clique of `(r, n)` are adjacent (the legality of the
  words at the `R` layer, transferred from `C_{ρ+1} * S_ρ` to the final forcing);
* `genClique_mem`: the points of a generic clique lie in `X_t` (the legality of the stems at the
  `T` layer, transferred from `C_γ * S_γ`);
* `genClique_unbounded`: some generic clique is unbounded (every `A_r` keeps unboundedly many
  filled slots, a slot can be added to an unused copy, and `ω₁` is preserved).
-/

namespace OCA

noncomputable section

open Classical

set_option linter.unusedSectionVars false

/-- The generic clique of the factor `(r, n)` in the final forcing. -/
def genClique (r : Node) (n : ℕ) : SName Om1 PP :=
  fun ξ => (BForm.meets {x : PP | ξ ∈ x.val.2.fin r n}).val

/-- `[x ∈ X_t]` in `C_α * S_β` (formula (3), for the type of the parent `t`). -/
def inXtGen (α β : WithTop Th) (t : Node) (x : Bits (Pt α β)) : RO (Pt α β) :=
  match typeOf t with
  | some τ => ⨆ e ∈ τ.tab, (BForm.meets (condAtom e.1 : Set (Pt α β))).val ⊓
      (BForm.meets (wordAtom e.2.1 : Set (Pt α β))).val ⊓ (eqF x (codeBits e.2.2)).val
  | none => ⊥

namespace L2

/-! ## Interfaces -/

namespace I

/-- (oca-e1) The order on conditions supported below `η`. -/
theorem Cle_of_restrict {α : WithTop Th} {η : Th} (hη : (η : WithTop Th) ≤ α) {p q : Cond}
    (hp : p ∈ Cs α) (hq : q ∈ Cs η) (h : Cle η (p.restrict η) q) : Cle α p q :=
  (CLe_iff_restrict hη hp hq).2 h

/-- (oca-names, TwoStep) `ω₁` is preserved by the final forcing: a countable subset of `ω₁` is
bounded. -/
theorem omega1 (h : CCCin ⊤ ⊤) (B : SName Om1 PP) :
    SName.countable B ≤ ⨆ β : Om1, ⨅ (ξ : Om1) (_ : β < ξ), (B ξ)ᶜ := by
  letI := wordTop
  exact TwoStep.PairRep.countable_bounded_om1 (pairRep (α := ⊤) (β := ⊤) le_rfl)
    (countablyClosed_C ⊤) (iccc_of h) B

/-- (oca-layers) PROOF.md §2.4: every `A_r` keeps unboundedly many filled slots. -/
theorem filled_unbounded {γ : Th} (hγ : γ.IsT) {r : Node} (hr : r ∈ D γ.succ) (p : C ⊤)
    (β : Om1) : ∃ p' ≤ p, ∃ ξ : Om1, β < ξ ∧ r ∈ (p'.val γ.succ).r.nodes ∧
      ξ < (p'.val γ.succ).r.height ∧ (p'.val γ.succ).r.str r ξ = true ∧
      (p'.val γ).t.stem r.par ξ ≠ none :=
  Layers.R.filled_unbounded hγ hr p β

end I

/-! ## Transfer of the slot statements to the final forcing -/

section Transfer

theorem forces_of_proj {P Q : Type} [Preorder P] [Preorder Q] {π : P → Q} (h : IsProj π)
    {φ : BForm Q} {φ' : BForm P} (hφ : preF π φ = φ') {z : P} (hz : π z ⊩ φ.val) :
    z ⊩ φ'.val := by
  rw [← hφ, val_preF h, forces_pull]
  exact hz

variable {γ : Th}

/-- The projection of the final forcing to `C_{ρ+1} * S_ρ`, `ρ = γ+1`, in two steps. -/
theorem forces_adj_final (hγ : γ.IsT) {z : PP} (t : Node) (ξ ξ' : Om1)
    (h : resC (α := ⊤) (β := (γ.succ : WithTop Th)) (α' := γ.succ.succ) le_top
      (Th.coe_le_coe.2 (Th.lt_succ _).le)
      (cutW (α := ⊤) (β := ⊤) (η := γ.succ) le_top z) ⊩
        (adjF (slotBits γ t ξ : Bits (Pt γ.succ.succ γ.succ)) (slotBits γ t ξ')).val) :
    z ⊩ (adjF (slotBits γ t ξ : Bits PP) (slotBits γ t ξ')).val := by
  have hlt : γ < γ.succ.succ := (Th.lt_succ γ).trans (Th.lt_succ _)
  have h1 : cutW (α := ⊤) (β := ⊤) (η := γ.succ) le_top z ⊩
      (adjF (slotBits γ t ξ : Bits (Pt ⊤ γ.succ)) (slotBits γ t ξ')).val := by
    refine forces_of_proj (isProj_resC le_top (Th.coe_le_coe.2 (Th.lt_succ _).le)) ?_ h
    rw [preF_adjF, preBits_resC_slotBits _ _ hγ hlt, preBits_resC_slotBits _ _ hγ hlt]
  refine forces_of_proj (isProj_cutW le_rfl (lt_of_le_of_lt (Th.zero_le γ) (Th.lt_succ γ))
    le_top) ?_ h1
  rw [preF_adjF, preBits_cutW_slotBits _ hγ (WithTop.coe_lt_top γ) (Th.lt_succ γ).le,
    preBits_cutW_slotBits _ hγ (WithTop.coe_lt_top γ) (Th.lt_succ γ).le]

end Transfer

/-! ## Points of a generic clique -/

/-- Densely below a condition forcing `ξ` into the generic clique of `(r, n)`, the word lists `ξ`
at `(r, n)`. -/
theorem genClique_dense {r : Node} {n : ℕ} {ξ : Om1} {z : PP} (h : z ⊩ genClique r n ξ) :
    ∀ z' ≤ z, ∃ z'' ≤ z', ξ ∈ z''.val.2.fin r n := by
  intro z' hz'
  unfold genClique at h
  rw [BForm.val_meets] at h
  obtain ⟨z'', hz'', a, ha, hza⟩ := forces_iSup_ι.1 h z' hz'
  exact ⟨z'', hz'', (Pt.le_iff.1 hza).2.2 r n ha⟩

/-- The clique statement at the `R` layer of the node `r` for the word of a pair of the final
forcing. -/
theorem final_clq {γ : Th} (hγ : γ.IsT) {r : Node} (hrl : r.layer = γ.succ) {n : ℕ} {z : PP}
    (hne : z.val.2.fin r n ≠ ∅) :
    resC (α := ⊤) (β := (γ.succ : WithTop Th)) (α' := γ.succ.succ) le_top
      (Th.coe_le_coe.2 (Th.lt_succ _).le)
      (cutW (α := ⊤) (β := ⊤) (η := γ.succ) le_top z) ⊩ clqF γ.succ z.val.2 := by
  have hR : γ.succ.IsR := Th.isR_succ hγ
  have hat : z.val.2.atLayer γ.succ ≠ Word.empty :=
    (W.atLayer_ne_empty (Th.ne_zero_of_isR hR)).2 ⟨r, n, hrl, hne⟩
  have hok : z.val.1 ∈ Sok ⊤ z.val.2 := z.mem.2
  obtain ⟨hmem, hf⟩ := (mem_cliqueVal hR).1
    ((Sok_def.1 hok).2.2.2 γ.succ hR (WithTop.coe_lt_top _) hat)
  rw [← cliqueRO_eq_clqF]
  exact (forces_congr_val rfl).1 hf

/-- Two points of a generic clique are adjacent. -/
theorem genClique_adj {γ : Th} (hγ : γ.IsT) {r : Node} (hrl : r.layer = γ.succ) (n : ℕ)
    {ξ ξ' : Om1} (hne : ξ ≠ ξ') :
    genClique r n ξ ⊓ genClique r n ξ' ≤
      (adjF (slotBits γ r.par ξ : Bits PP) (slotBits γ r.par ξ')).val := by
  rw [le_iff_forall_forces]
  intro z hz
  obtain ⟨h1, h2⟩ := forces_inf.1 hz
  refine forces_of_dense fun z1 hz1 => ?_
  obtain ⟨z2, hz2, hξ⟩ := genClique_dense h1 z1 hz1
  obtain ⟨z3, hz3, hξ'⟩ := genClique_dense h2 z2 (hz2.trans hz1)
  have hξ3 : ξ ∈ z3.val.2.fin r n := (Pt.le_iff.1 hz3).2.2 r n hξ
  refine ⟨z3, hz3.trans hz2, forces_adj_final hγ r.par ξ ξ' ?_⟩
  have := clqF_adj (final_clq hγ hrl (Finset.ne_empty_of_mem hξ3)) hrl hξ3 hξ' hne
  rwa [pred_succ' hγ] at this

/-! ## Points of a generic clique lie in `X_t` -/

theorem IsProj.comp {P Q R : Type} [Preorder P] [Preorder Q] [Preorder R] {π₁ : P → Q}
    {π₂ : Q → R} (h₁ : IsProj π₁) (h₂ : IsProj π₂) : IsProj (π₂ ∘ π₁) where
  mono _ _ h := h₂.mono (h₁.mono h)
  lift z y hy := by
    obtain ⟨w, hw, hwy⟩ := h₂.lift (π₁ z) y hy
    obtain ⟨z', hz', hz'w⟩ := h₁.lift z w hw
    exact ⟨z', hz', (h₂.mono hz'w).trans hwy⟩

/-- The projection of the final forcing to `C_γ * S_γ`. -/
def toPG (γ : Th) : PP → Pt γ γ := fun z =>
  resC (α := ⊤) (β := (γ : WithTop Th)) (α' := γ) le_top le_rfl
    (cutW (α := ⊤) (β := ⊤) (η := γ) le_top z)

theorem isProj_toPG {γ : Th} (h0 : Th.zero < γ) : IsProj (toPG γ) :=
  (isProj_cutW le_rfl h0 le_top).comp (isProj_resC le_top le_rfl)

theorem toPG_val (γ : Th) (z : PP) : (toPG γ z).val = (z.val.1.restrict γ, z.val.2.below γ) := rfl

theorem pre_toPG_word {γ : Th} {w : Word} (hw : w.supp ⊆ Dlt γ) :
    pre (toPG γ) (wordAtom w : Set (Pt γ γ)) = (wordAtom w : Set PP) := by
  ext z
  constructor
  · rintro ⟨a, ha, hza⟩
    have h1 : z.val.2.below γ ≤ w := (Pt.le_iff.1 hza).2.trans ha
    have h2 : w.below γ = w := W.below_eq_self le_rfl hw
    exact (W.le_below z.val.2 γ).trans h1
  · intro hz
    refine ⟨toPG γ z, ?_, le_rfl⟩
    show z.val.2.below γ ≤ w
    rw [← W.below_eq_self le_rfl hw]
    exact W.below_mono hz γ

theorem pre_toPG_cond {γ : Th} {p : Cond} (hp : p ∈ Cs γ) :
    pre (toPG γ) (condAtom p : Set (Pt γ γ)) ⊆ (condAtom p : Set PP) := by
  rintro z ⟨a, ha, hza⟩
  have h1 : Cle γ (z.val.1.restrict γ) p := CLe.trans (Pt.le_iff.1 hza).1 ha
  exact I.Cle_of_restrict le_top z.mem.1 hp h1

theorem bits_congr {P : Type} {W : Type} {atom atom' : W → Set P} {y : PtCode W}
    (h : ∀ w ∈ y.words, atom w = atom' w) : y.bits atom = y.bits atom' := by
  funext n b
  ext x
  simp only [PtCode.bits, Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
  constructor
  · rintro ⟨w, hw, hx⟩
    exact ⟨w, hw, by rw [← h w ⟨n, b, hw⟩]; exact hx⟩
  · rintro ⟨w, hw, hx⟩
    exact ⟨w, hw, by rw [h w ⟨n, b, hw⟩]; exact hx⟩

theorem preBits_toPG_code {γ : Th} {y : PCode} (hy : ∀ w ∈ y.words, w.supp ⊆ Dlt γ) :
    preBits (toPG γ) (codeBits y : Bits (Pt γ γ)) = (codeBits y : Bits PP) := by
  unfold codeBits
  rw [preBits_bits]
  exact bits_congr fun w hw => pre_toPG_word (hy w hw)

theorem val_eqF_trans {P : Type} [Preorder P] (a b c : Bits P) :
    (eqF a b).val ⊓ (eqF b c).val ≤ (eqF a c).val := by
  rw [← BForm.val_and]
  refine BForm.val_le_of_holds fun G _ _ _ h => ?_
  rw [BForm.holds_and, holds_eqF, holds_eqF] at h
  rw [holds_eqF]
  exact h.1.trans h.2

/-- A filled slot reads the point code of its stem. -/
theorem slot_eq_code {α β : WithTop Th} {γ : Th} (hT : γ.IsT) (hγ : (γ : WithTop Th) < α)
    {z : Pt α β} {t : Node} {ξ : Om1} {y : PCode} (hy : (z.val.1 γ).t.stem t ξ = some y) :
    z ⊩ (eqF (slotBits γ t ξ : Bits (Pt α β)) (codeBits y)).val := by
  rw [BForm.forces_val_iff]
  intro G hG hzG _
  rw [holds_eqF]
  have key : ∀ (nb : ℕ × Bool), (G ∩ (slotBits γ t ξ : Bits (Pt α β)) nb.1 nb.2).Nonempty ↔
      (G ∩ (codeBits y : Bits (Pt α β)) nb.1 nb.2).Nonempty := by
    rintro ⟨n, b⟩
    obtain ⟨hlist, hlt⟩ := stem_listed z.mem.1 (ne_of_eq_of_ne hy (Option.some_ne_none y))
    have hstem : ∀ g ≤ z, (g.val.1 γ).t.stem t ξ = some y := fun g hg => by
      rw [(Cle_T_layer hT hγ (Pt.le_iff.1 hg).1).2.2.1 t hlist ξ hlt, hy]
    constructor
    · rintro ⟨g, hgG, y', hy', w, hw, hgw⟩
      obtain ⟨g', hg'G, hg'g, hg'z⟩ := hG.directed hgG hzG
      have h1 := hstem g' hg'z
      have h2 : (g'.val.1 γ).t.stem t ξ = some y' := by
        rw [(Cle_T_layer hT hγ (Pt.le_iff.1 hg'g).1).2.2.1 t
          (stem_listed g.mem.1 (ne_of_eq_of_ne hy' (Option.some_ne_none y'))).1 ξ
          (stem_listed g.mem.1 (ne_of_eq_of_ne hy' (Option.some_ne_none y'))).2, hy']
      have hyy : y' = y := Option.some_injective _ (h2.symm.trans h1)
      subst hyy
      exact ⟨g', hg'G, Set.mem_biUnion hw ((Pt.le_iff.1 hg'g).2.trans hgw)⟩
    · rintro ⟨g, hgG, hg⟩
      obtain ⟨w, hw, hgw⟩ := Set.mem_iUnion₂.1 hg
      obtain ⟨g', hg'G, hg'g, hg'z⟩ := hG.directed hgG hzG
      exact ⟨g', hg'G, y, hstem g' hg'z, w, hw, (Pt.le_iff.1 hg'g).2.trans hgw⟩
  funext n
  simp only [readBits]
  rw [key (n, false), key (n, true)]

/-- The points of a generic clique lie in `X_t`. -/
theorem genClique_mem {γ : Th} (hγ : γ.IsT) {r : Node} (hrl : r.layer = γ.succ) (n : ℕ)
    (ξ : Om1) : genClique r n ξ ≤ inXtGen ⊤ ⊤ r.par (slotBits γ r.par ξ) := by
  have h0 : Th.zero < γ := zero_lt_of_isT hγ
  have hlt : γ < γ.succ.succ := (Th.lt_succ γ).trans (Th.lt_succ _)
  rw [le_iff_forall_forces]
  intro z hz
  refine forces_of_dense fun z1 hz1 => ?_
  obtain ⟨z3, hz3, hξ⟩ := genClique_dense hz z1 hz1
  -- the slot is filled
  have hf := (forces_inf.1 (clqF_mem (final_clq hγ hrl (Finset.ne_empty_of_mem hξ)) hrl hξ)).2
  rw [pred_succ' hγ] at hf
  have hf1 : cutW (α := ⊤) (β := ⊤) (η := γ.succ) le_top z3 ⊩
      (BForm.meets (filledAtom γ r.par ξ : Set (Pt ⊤ γ.succ))).val := by
    refine forces_of_proj (isProj_resC le_top (Th.coe_le_coe.2 (Th.lt_succ _).le)) ?_ hf
    rw [preF_meets, pre_resC_filledAtom _ _ hγ hlt]
  have hf2 : z3 ⊩ (BForm.meets (filledAtom γ r.par ξ : Set PP)).val := by
    refine forces_of_proj (isProj_cutW le_rfl (lt_of_le_of_lt (Th.zero_le γ) (Th.lt_succ γ))
      le_top) ?_ hf1
    rw [preF_meets, pre_cutW_filledAtom le_rfl (lt_of_le_of_lt (Th.zero_le γ) (Th.lt_succ γ))
      le_top hγ (WithTop.coe_lt_top γ)]
  rw [BForm.val_meets] at hf2
  obtain ⟨z4, hz4, a, ha, hz4a⟩ := forces_iSup_ι.1 hf2 z3 le_rfl
  have hfill : (z4.val.1 γ).t.stem r.par ξ ≠ none :=
    filledAtom_down hγ (WithTop.coe_lt_top γ) r.par ξ a ha z4 hz4a
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hfill
  -- the legality of the stem at the `T` layer
  have hleg := z4.mem.1.2.2 γ (WithTop.coe_lt_top γ)
  rw [spec_legal_T hγ] at hleg
  obtain ⟨-, -, hsm, hpar, hst, -⟩ := hleg
  obtain ⟨hynodes, hyX⟩ := hst r.par ξ y hy
  obtain ⟨hpg, hforce⟩ := hyX
  have htD : r.par ∈ (spec γ).nodes := hpar (hsm.2.2.1 r.par ξ hfill).1
  have hyw : ∀ w ∈ y.words, w.supp ⊆ Dlt γ := stem_words_below hγ z4.mem.1 (WithTop.coe_lt_top γ) hy
  -- pull back to the final forcing
  have hz4X : z4 ⊩ pull (isProj_toPG h0) (inXtRO spec γ r.par (codeBits y)) := by
    rw [forces_pull]
    refine hforce.mono (Pt.le_iff.2 ⟨CLe.refl (restrict_mem_Cset z4.mem.1 le_top), ?_⟩)
    exact W.le_empty _
  have heq := slot_eq_code (β := ⊤) hγ (WithTop.coe_lt_top γ) hy
  rw [spec_nodes_T hγ] at htD
  obtain ⟨j, i, τ, hti, hτ, hinc⟩ := htD
  have htyp : typeOf r.par = some τ := by rw [hti]; exact hτ
  unfold inXtRO at hz4X
  rw [htyp] at hz4X
  unfold inXRO at hz4X
  refine ⟨z4, hz4.trans hz3, ?_⟩
  unfold inXtGen
  rw [htyp]
  simp only [pull_iSup, pull_inf] at hz4X
  refine forces_of_dense fun z5 hz5 => ?_
  obtain ⟨z6, hz6, e, h⟩ := (hz4X.mono hz5).iSup_elim
  obtain ⟨z7, hz7, he, h⟩ := h.iSup_elim
  obtain ⟨h, h3⟩ := forces_inf.1 h
  obtain ⟨h1, h2⟩ := forces_inf.1 h
  obtain ⟨he1, -, he2, he3⟩ := hinc.2.2.2.2.1 e he
  have hrange : Set.range τ.e ⊆ Dlt γ := hinc.2.2.1
  rw [← val_preF (isProj_toPG h0), preF_meets] at h1 h2
  rw [← val_preF (isProj_toPG h0), preF_eqF, preBits_toPG_code hyw,
    preBits_toPG_code (fun w hw => (Set.subset_biUnion_of_mem hw).trans (he3.trans hrange))] at h3
  rw [pre_toPG_word (he2.trans hrange)] at h2
  refine ⟨z7, hz7.trans hz6, forces_iSup_of e (forces_iSup_of he (forces_inf.2
    ⟨forces_inf.2 ⟨?_, h2⟩, ?_⟩))⟩
  · rw [BForm.val_meets] at h1 ⊢
    refine forces_iSup_ι.2 fun q hq => ?_
    obtain ⟨q', hq', b, hb, hq'b⟩ := forces_iSup_ι.1 h1 q hq
    exact ⟨q', hq', b, pre_toPG_cond he1 hb, hq'b⟩
  · exact (forces_inf.2 ⟨heq.mono ((hz7.trans hz6).trans hz5), h3⟩).of_le (val_eqF_trans _ _ _)

/-! ## Some generic clique is unbounded -/

/-- Adding `ξ` to an unused copy `(r, n)`. -/
def addSlot (s : Word) (r : Node) (n : ℕ) (ξ : Om1) : Word :=
  ⟨s.str, fun r' n' => if r' = r ∧ n' = n then {ξ} else s.fin r' n'⟩

theorem addSlot_fin_ne {s : Word} {r r' : Node} {n n' : ℕ} {ξ : Om1} (h : ¬ (r' = r ∧ n' = n)) :
    (addSlot s r n ξ).fin r' n' = s.fin r' n' := if_neg h

theorem addSlot_le {s : Word} {r : Node} {n : ℕ} {ξ : Om1} (h : s.fin r n = ∅) :
    addSlot s r n ξ ≤ s := by
  refine ⟨fun i => List.prefix_refl _, fun r' n' => ?_⟩
  by_cases hrn : r' = r ∧ n' = n
  · obtain ⟨rfl, rfl⟩ := hrn
    rw [h]
    exact Finset.empty_subset _
  · rw [addSlot_fin_ne hrn]

theorem addSlot_legal {γ : Th} (hγ : γ.IsT) {r : Node} (hr : r ∈ D γ.succ) {n : ℕ} {ξ : Om1}
    {p : Cond} (hp : p ∈ Cs ⊤) {s : Word} (hs : p ∈ Sok ⊤ s) (hsn : s.fin r n = ∅)
    (hA : r ∈ (p γ.succ).r.nodes ∧ ξ < (p γ.succ).r.height ∧ (p γ.succ).r.str r ξ = true)
    (hF : (p γ).t.stem r.par ξ ≠ none) : p ∈ Sok ⊤ (addSlot s r n ξ) := by
  have hR : γ.succ.IsR := Th.isR_succ hγ
  obtain ⟨j, i, k, rfl, hpar⟩ := (mem_spec_nodes_succ hγ).1 hr
  have hrl : (Node.rnode γ j i k).layer = γ.succ := rfl
  have hfin : ∀ r' n', r'.layer ≠ γ.succ → (addSlot s (Node.rnode γ j i k) n ξ).fin r' n' =
      s.fin r' n' := fun r' n' h => addSlot_fin_ne fun h' => h (h'.1 ▸ hrl)
  have hle := addSlot_le (ξ := ξ) hsn
  obtain ⟨h1, h2, h0, h3⟩ := (Sok_iff le_rfl hp).1 hs
  refine (Sok_iff le_rfl hp).2 ⟨⟨h1.1, (h1.2.union (Set.finite_singleton
      ((Node.rnode γ j i k), n))).subset fun rn hrn => ?_⟩, ?_, ?_, ?_⟩
  · by_cases h : rn.1 = Node.rnode γ j i k ∧ rn.2 = n
    · exact Or.inr (Prod.ext h.1 h.2)
    · exact Or.inl (by rwa [Set.mem_setOf_eq, addSlot_fin_ne h] at hrn)
  · rintro m (⟨i', rfl, hi'⟩ | ⟨n', hn'⟩)
    · exact h2 (Or.inl ⟨i', rfl, hi'⟩)
    · by_cases h : m = Node.rnode γ j i k ∧ n' = n
      · rw [h.1]
        exact mem_Dlt_iff.2 ⟨WithTop.coe_lt_top _, hr⟩
      · exact h2 (Or.inr ⟨n', by rwa [addSlot_fin_ne h] at hn'⟩)
  · intro r' n' hne
    by_cases h : r' = Node.rnode γ j i k ∧ n' = n
    · rw [h.1]
      exact trivial
    · exact h0 r' n' (by rwa [addSlot_fin_ne h] at hne)
  · intro ρ hρR hρ hne hmem
    by_cases hρs : ρ = γ.succ
    · subst hρs
      rw [cliqueRO_eq_clqF]
      have hdat : ∀ x : Pt γ.succ.succ γ.succ, x.val.1 = p.restrict γ.succ.succ →
          (x.val.1 γ.succ) = p γ.succ ∧ x.val.1 γ = p γ := fun x hx => by
        rw [hx, Cond.restrict_lt' p (Th.lt_succ _),
          Cond.restrict_lt' p ((Th.lt_succ γ).trans (Th.lt_succ _))]
        exact ⟨rfl, rfl⟩
      -- the clique statement of `s` (if used)
      have hold : ∀ r' n', r'.layer = γ.succ → s.fin r' n' ≠ ∅ →
          (⟨(p.restrict γ.succ.succ, (addSlot s (Node.rnode γ j i k) n ξ).below γ.succ), hmem⟩ :
            Pt γ.succ.succ γ.succ) ⊩ clqF γ.succ s := by
        intro r' n' hr' hne'
        have hat : s.atLayer γ.succ ≠ Word.empty :=
          (W.atLayer_ne_empty (Th.ne_zero_of_isR hR)).2 ⟨r', n', hr', hne'⟩
        have hmem' : (p.restrict γ.succ.succ, s.below γ.succ) ∈
            PSet spec (cliqueVal spec) γ.succ.succ γ.succ :=
          ((mem_cliqueVal hR).1 ((Sok_def.1 hs).2.2.2 γ.succ hR hρ hat)).1
        have := h3 γ.succ hR hρ hat hmem'
        rw [cliqueRO_eq_clqF] at this
        exact this.mono ⟨le_rfl, W.below_mono hle _⟩
      set X : Pt γ.succ.succ γ.succ :=
        ⟨(p.restrict γ.succ.succ, (addSlot s (Node.rnode γ j i k) n ξ).below γ.succ), hmem⟩ with hX
      refine clqF_intro (fun r' n' hr' ξ' hξ' => ?_) (fun r' n' hr' ξ' hξ' ξ'' hξ'' hne' => ?_)
      · by_cases h : r' = Node.rnode γ j i k ∧ n' = n
        · obtain ⟨rfl, rfl⟩ := h
          have hξξ : ξ' = ξ := by
            have : ξ' ∈ ({ξ} : Finset Om1) := by
              simpa [addSlot] using hξ'
            exact Finset.mem_singleton.1 this
          rw [hξξ]
          refine forces_inf.2 ⟨?_, ?_⟩
          · rw [BForm.val_meets]
            refine forces_iSup_ι.2 fun q hq => ⟨q, le_rfl, X, ?_, hq⟩
            obtain ⟨hd1, -⟩ := hdat X rfl
            show Node.rnode γ j i k ∈ (X.val.1 γ.succ).r.nodes ∧ ξ < (X.val.1 γ.succ).r.height ∧
              (X.val.1 γ.succ).r.str (Node.rnode γ j i k) ξ = true
            rw [hd1]
            exact hA
          · rw [BForm.val_meets]
            refine forces_iSup_ι.2 fun q hq => ⟨q, le_rfl, X, ?_, hq⟩
            obtain ⟨-, hd2⟩ := hdat X rfl
            show (X.val.1 (Th.pred γ.succ)).t.stem (Node.rnode γ j i k).par ξ ≠ none
            rw [pred_succ' hγ, hd2]
            exact hF
        · rw [addSlot_fin_ne h] at hξ'
          exact clqF_mem (hold r' n' hr' (Finset.ne_empty_of_mem hξ')) hr' hξ'
      · by_cases h : r' = Node.rnode γ j i k ∧ n' = n
        · obtain ⟨rfl, rfl⟩ := h
          have e1 : ξ' ∈ ({ξ} : Finset Om1) := by simpa [addSlot] using hξ'
          have e2 : ξ'' ∈ ({ξ} : Finset Om1) := by simpa [addSlot] using hξ''
          exact absurd ((Finset.mem_singleton.1 e1).trans (Finset.mem_singleton.1 e2).symm) hne'
        · rw [addSlot_fin_ne h] at hξ' hξ''
          exact clqF_adj (hold r' n' hr' (Finset.ne_empty_of_mem hξ')) hr' hξ' hξ'' hne'
    · -- other `R` layers: the sets there are those of `s`
      have hfr : ∀ r' n', r'.layer = ρ → (addSlot s (Node.rnode γ j i k) n ξ).fin r' n' =
          s.fin r' n' := fun r' n' hr' => hfin r' n' (hr' ▸ hρs)
      have hat : s.atLayer ρ ≠ Word.empty := by
        obtain ⟨r', n', hr', hrn'⟩ := (W.atLayer_ne_empty (Th.ne_zero_of_isR hρR)).1 hne
        exact (W.atLayer_ne_empty (Th.ne_zero_of_isR hρR)).2 ⟨r', n', hr', by
          rwa [← hfr r' n' hr']⟩
      have hmem' : (p.restrict ρ.succ, s.below ρ) ∈ PSet spec (cliqueVal spec) ρ.succ ρ :=
        ((mem_cliqueVal hρR).1 ((Sok_def.1 hs).2.2.2 ρ hρR hρ hat)).1
      have := h3 ρ hρR hρ hat hmem'
      rw [cliqueRO_congr hfr]
      exact this.mono ⟨le_rfl, W.below_mono hle _⟩

/-- Some generic clique of a child `r` is unbounded. -/
theorem genClique_unbounded {γ : Th} (hγ : γ.IsT) {r : Node} (hr : r ∈ D γ.succ)
    (hccc : CCCin ⊤ ⊤) :
    (⨆ n, ⨅ β : Om1, ⨆ (ξ : Om1) (_ : β < ξ), genClique r n ξ) = ⊤ := by
  refine eq_top_iff_forall_forces.2 fun z => forces_of_not_exists_compl ?_
  rintro ⟨z1, hz1, hc⟩
  rw [compl_iSup] at hc
  -- every generic clique is bounded, hence countable
  have : Nonempty Om1 := ⟨Om1.zero⟩
  have hcnt : ∀ n, z1 ⊩ SName.countable (genClique r n) := by
    intro n
    have h := forces_iInf.1 hc n
    rw [compl_iInf] at h
    refine forces_of_dense fun z3 hz3 => ?_
    obtain ⟨z4, hz4, β', hβ'⟩ := (h.mono hz3).iSup_elim
    rw [compl_iSup] at hβ'
    have hKc : {ξ : Om1 | ξ ≤ β'}.Countable :=
      ((Om1.countable_Iio' β').insert β').mono fun ξ hξ => by
        rcases eq_or_lt_of_le (show ξ ≤ β' from hξ) with h' | h'
        · exact Or.inl h'
        · exact Or.inr h'
    have hK : z4 ⊩ SName.countable (SName.check {ξ : Om1 | ξ ≤ β'}) := by
      rw [SName.countable_check hKc]
      exact forces_top _
    have hsubK : z4 ⊩ SName.subset (genClique r n) (SName.check {ξ : Om1 | ξ ≤ β'}) := by
      refine SName.forces_subset.2 fun ξ q hq hξ =>
        SName.forces_check.2 (show ξ ≤ β' from not_lt.1 fun hlt => ?_)
      have h5 := forces_iInf.1 hβ' ξ
      rw [compl_iSup] at h5
      exact Forces.not_compl hξ ((forces_iInf.1 h5 hlt).mono hq)
    exact ⟨z4, hz4, (forces_inf.2 ⟨hsubK, hK⟩).of_le SName.countable_mono⟩
  -- their union is countable, hence bounded
  set B : SName Om1 PP := fun ξ => ⨆ n, genClique r n ξ with hB
  have hBc : z1 ⊩ SName.countable B :=
    (forces_inf.2 ⟨forces_iInf.2 hcnt, forces_iInf.2 fun ξ => forces_himp.2 fun q _ hq => hq⟩).of_le
      (SName.countable_iUnion (A := B) (fun n => genClique r n))
  obtain ⟨z2, hz2, β, hβ⟩ := (hBc.of_le (I.omega1 hccc B)).iSup_elim
  -- a filled slot of `A_r` above the bound, added to an unused copy
  obtain ⟨p', hp', ξ, hξβ, hA1, hA2, hA3, hF⟩ := I.filled_unbounded hγ hr (fstC z2) β
  have hfinite : {n' : ℕ | z2.val.2.fin r n' ≠ ∅}.Finite :=
    (Sok.Fin z2.mem.2).2.preimage fun n₁ _ n₂ _ h => (Prod.mk.inj h).2
  obtain ⟨n, hn⟩ := hfinite.infinite_compl.nonempty
  have hsn : z2.val.2.fin r n = ∅ := by
    by_contra h'
    exact hn h'
  have hlegal := addSlot_legal hγ hr p'.mem (Sok_mono le_rfl (Cle.of_le hp') z2.mem.2) hsn
    ⟨hA1, hA2, hA3⟩ hF
  set x' : PP := Pt.mk' p'.val (addSlot z2.val.2 r n ξ) p'.mem hlegal with hx'
  have hx'z : x' ≤ z2 := Pt.le_iff.2 ⟨Cle.of_le hp', addSlot_le hsn⟩
  have hx'G : x' ⊩ genClique r n ξ := by
    unfold genClique
    rw [BForm.val_meets]
    refine forces_iSup_ι.2 fun q hq => ⟨q, le_rfl, x', ?_, hq⟩
    show ξ ∈ (addSlot z2.val.2 r n ξ).fin r n
    simp [addSlot]
  exact Forces.not_compl (forces_iSup_of n hx'G)
    ((forces_iInf.1 (forces_iInf.1 hβ ξ) hξβ).mono hx'z)

end L2

end

end OCA
