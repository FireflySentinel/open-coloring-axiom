import OCA.Sec7.Lemma8
import OCA.Lemma2

/-!
# PROOF.md §7: the main theorem in ground form

By Lemmas 7 and 8, for any injective enumeration `e : μ → D_{<κ}` with image `I`, the type
`(e, 𝒴)` satisfies (4) at the layer `κ`.  Hence the layer `κ` has the corresponding parent nodes
`t`, and by Lemma 2 `X(𝒴)` gets an uncountable clique (a generic clique of a child `r` of `t`).
Every triple active in the subtable is active in the full table, so the clique lies in `X(𝒳)`.

`main_ground_local_of`: if only some condition `c₁` forces that `X(𝒳)` cannot be countably colored,
take the original set below `c₁` and `Z` elsewhere; the argument below `c₁` gives the clique.
-/

namespace OCA

open Cardinal BF

noncomputable section

namespace Sec7

/-- `[p ∈ Ḣ] ∧ [s ∈ Ġ] ≤ [(p, s) ∈ G]`. -/
theorem atoms_le_ι (c : PP) :
    (BForm.meets (condAtom c.val.1 : Set PP)).val ⊓ (BForm.meets (wordAtom c.val.2 : Set PP)).val ≤
      ι c := by
  rw [le_iff_forall_forces]
  intro z hz
  rw [forces_ι_iff]
  intro z' hz'
  obtain ⟨z'', hz''z', a, ha, hz''a⟩ := forces_iSup_ι.1 (forces_inf.1 hz).1 z' hz'
  obtain ⟨z₃, hz₃, b, hb, hz₃b⟩ := forces_iSup_ι.1 (forces_inf.1 hz).2 z'' (hz''z'.trans hz')
  refine ⟨z₃, hz₃.trans hz''z', ?_, le_trans hz₃b.2 hb⟩
  obtain ⟨_, _, ha'⟩ := ha
  exact le_trans (le_trans hz₃.1 hz''a.1) ha'

/-- The activity of the subtable implies that of the full table. -/
theorem inXtGen_le (𝒳 : Set (PP × PCode)) {t : Node} {e : Mu → Node}
    (ht : typeOf t = some ⟨e, tabY 𝒳⟩) (x : Bits PP) :
    inXtGen ⊤ ⊤ t x ≤ tableMem 𝒳 x := by
  simp only [inXtGen, ht]
  refine iSup₂_le fun e' he' => ?_
  obtain ⟨e₀, he₀, rfl⟩ := he'
  have h1 := atoms_le_ι e₀.1
  have h2 : (codeBits (normCode e₀.2) : Bits PP) = codeBits e₀.2 := codeBits_normCode _
  calc _ ≤ ι e₀.1 ⊓ (eqF x (codeBits e₀.2)).val := by
        simp only [toTriple]
        rw [h2]
        exact inf_le_inf_right _ h1
    _ ≤ tableMem 𝒳 x := le_iSup₂ (f := fun e _ => ι e.1 ⊓ (eqF x (codeBits e.2)).val) e₀ he₀.1

section Main

variable {Aut : NodeEquiv → Prop} (H : Inputs Aut)

include H in
/-- The main theorem in ground form, from the statements of `Inputs`. -/
theorem main_ground_of (𝒳 : Set (PP × PCode))
    (h𝒳 : ∀ e ∈ 𝒳, e.2.Ctbl ∧ ∀ w ∈ e.2.words, w.Fin)
    (hX : ∀ c₀ : PP, ∀ E : ℕ → CCode, (∀ j, UnaryColor (E j)) →
      ∃ c ≤ c₀, ∃ e ∈ 𝒳, c ≤ e.1 ∧
        c ⊩ ⨅ j, (memF wordAtom (E j) (fun _ => codeBits e.2)).valᶜ) :
    ∀ c₀ : PP, ∃ c ≤ c₀, ∃ (y : Om1 → Bits PP) (Q : SName Om1 PP),
      c ⊩ (⨅ β : Om1, ⨆ (ξ : Om1) (_ : β < ξ), Q ξ) ∧
      (∀ ξ, Q ξ ≤ tableMem 𝒳 (y ξ)) ∧
      ∀ ξ ξ', ξ ≠ ξ' → Q ξ ⊓ Q ξ' ≤ (adjF (y ξ) (y ξ')).val := by
  -- `κ = W ∩ θ`, `I = W ∩ D_{<θ}`, `𝒴 = 𝒳 ∩ W`
  obtain ⟨κ, hκ, hκT⟩ := exists_kappa h𝒳
  have hIκ := Iset_sub H hκ
  have hId := Iset_down H (𝒳 := 𝒳)
  have hIc := mk_Iset H h𝒳
  -- an injective enumeration `e : μ → D_{<κ}` with image `I`
  obtain ⟨eqv⟩ : Nonempty (Mu ≃ Iset 𝒳) := Cardinal.eq.1 hIc.symm
  let e : Mu → Node := fun x => (eqv x : Node)
  have he : Function.Injective e := fun a b h => eqv.injective (Subtype.ext h)
  have heI : Set.range e = Iset 𝒳 := by
    ext n
    constructor
    · rintro ⟨x, rfl⟩
      exact (eqv x).2
    · intro hn
      exact ⟨eqv.symm ⟨n, hn⟩, by simp [e]⟩
  -- Lemmas 7 and 8: `(e, 𝒴)` satisfies (4) at `κ`
  have hTab := tableOn H hκ h𝒳
  have h𝒴c := mk_tabY_le h𝒳
  have h4 : Cond4 spec κ ⟨e, tabY 𝒳⟩ :=
    lemma7 hIκ hId hIc.le hTab h𝒴c (lemma8 H h𝒳 hX hκ) e he heI
  have hSmall : TypeData.Small ⟨e, tabY 𝒳⟩ :=
    ⟨h𝒴c, fun x hx => ⟨(hTab x hx).2.1, (hTab x hx).2.2.2.1, (hTab x hx).2.2.2.2.2.1,
      (hTab x hx).2.2.2.2.2.2.1⟩⟩
  have hIncl : Included spec κ ⟨e, tabY 𝒳⟩ := by
    refine ⟨hSmall, he, ?_, ?_, fun x hx => ?_, h4⟩
    · show Set.range e ⊆ Dlt κ
      rw [heI]
      exact hIκ
    · show DownClosed (Set.range e)
      rw [heI]
      exact hId
    · show x.1 ∈ Cs κ ∧ x.1.nodes ⊆ Set.range e ∧ x.2.1.supp ⊆ Set.range e ∧
        x.2.2.nodes ⊆ Set.range e
      rw [heI]
      exact ⟨(hTab x hx).1, (hTab x hx).2.2.1, (hTab x hx).2.2.2.2.1, (hTab x hx).2.2.2.2.2.2.2⟩
  -- the parent node `t` and a child `r`
  let τs : {τ : TypeData // τ.Small} := ⟨⟨e, tabY 𝒳⟩, hSmall⟩
  have hdec : typeDec (typeEnc τs) = some ⟨e, tabY 𝒳⟩ := by
    have hex : ∃ τ, typeEnc τ = typeEnc τs := ⟨τs, rfl⟩
    unfold typeDec
    rw [dif_pos hex]
    exact congrArg (fun τ : {τ : TypeData // τ.Small} => some τ.1)
      (typeEnc.injective (Classical.choose_spec hex))
  let i₀ : Dl := (∅ : Set Th)
  let t : Node := Node.parent κ (typeEnc τs) i₀
  let r : Node := Node.rnode κ (typeEnc τs) i₀ i₀
  have ht : t ∈ D κ := H.D_parent hκT hdec hIncl i₀
  have hr : r ∈ D κ.succ := H.D_rnode hκT ht i₀
  have htype : typeOf t = some ⟨e, tabY 𝒳⟩ := hdec
  -- Lemma 2
  obtain ⟨hU, hQX, hadj⟩ := lemma2_clique hκT ht hr rfl
  intro c₀
  have hc₀ : c₀ ⊩ ⨆ n, ⨅ β : Om1, ⨆ (ξ : Om1) (_ : β < ξ), genClique r n ξ := by
    rw [hU]
    exact forces_top c₀
  obtain ⟨c, hc, n, hcn⟩ := forces_iSup.1 hc₀ c₀ le_rfl
  exact ⟨c, hc, fun ξ => slotBits κ t ξ, genClique r n, hcn,
    fun ξ => (hQX n ξ).trans (inXtGen_le 𝒳 htype _), fun ξ ξ' h => hadj n ξ ξ' h⟩

/-- The table of the localization: `𝒳` below `c₁`, all of `Z` on the conditions incompatible
with `c₁`. -/
def locTab (𝒳 : Set (PP × PCode)) (c₁ : PP) : Set (PP × PCode) :=
  {e' | ∃ e ∈ 𝒳, e'.1 ≤ c₁ ∧ e'.1 ≤ e.1 ∧ e'.2 = e.2} ∪
    {e' | ¬ Compat e'.1 c₁ ∧ e'.2.Ctbl ∧ ∀ w ∈ e'.2.words, w.Fin}

theorem locTab_small {𝒳 : Set (PP × PCode)} (h𝒳 : ∀ e ∈ 𝒳, e.2.Ctbl ∧ ∀ w ∈ e.2.words, w.Fin)
    (c₁ : PP) : ∀ e ∈ locTab 𝒳 c₁, e.2.Ctbl ∧ ∀ w ∈ e.2.words, w.Fin := by
  rintro e' (⟨e, he, -, -, h⟩ | ⟨-, h1, h2⟩)
  · rw [h]
    exact h𝒳 e he
  · exact ⟨h1, h2⟩

theorem locTab_X {𝒳 : Set (PP × PCode)} {c₁ : PP}
    (hX : ∀ c₀ ≤ c₁, ∀ E : ℕ → CCode, (∀ j, UnaryColor (E j)) →
      ∃ c ≤ c₀, ∃ e ∈ 𝒳, c ≤ e.1 ∧
        c ⊩ ⨅ j, (memF wordAtom (E j) (fun _ => (codeBits e.2 : Bits PP))).valᶜ)
    (hZ : ∀ c₀ : PP, ∀ E : ℕ → CCode, (∀ j, UnaryColor (E j)) →
      ∃ c ≤ c₀, ∃ y : PCode, y.Ctbl ∧ (∀ w ∈ y.words, w.Fin) ∧
        c ⊩ ⨅ j, (memF wordAtom (E j) (fun _ => (codeBits y : Bits PP))).valᶜ) :
    ∀ c₀ : PP, ∀ E : ℕ → CCode, (∀ j, UnaryColor (E j)) →
      ∃ c ≤ c₀, ∃ e ∈ locTab 𝒳 c₁, c ≤ e.1 ∧
        c ⊩ ⨅ j, (memF wordAtom (E j) (fun _ => (codeBits e.2 : Bits PP))).valᶜ := by
  intro c₀ E hE
  by_cases hcomp : Compat c₀ c₁
  · obtain ⟨d, hd0, hd1⟩ := hcomp
    obtain ⟨c, hc, e, he, hce, hcav⟩ := hX d hd1 E hE
    exact ⟨c, hc.trans hd0, (c, e.2), Or.inl ⟨e, he, hc.trans hd1, hce, rfl⟩, le_rfl, hcav⟩
  · obtain ⟨c, hc, y, hy1, hy2, hcav⟩ := hZ c₀ E hE
    exact ⟨c, hc, (c, y), Or.inr ⟨fun h => hcomp (h.mono hc le_rfl), hy1, hy2⟩, le_rfl, hcav⟩

theorem locTab_le (𝒳 : Set (PP × PCode)) {c₁ c : PP} (hc : c ≤ c₁) (x : Bits PP) :
    tableMem (locTab 𝒳 c₁) x ⊓ ι c ≤ tableMem 𝒳 x := by
  unfold tableMem
  rw [iSup_inf_eq]
  refine iSup_le fun e' => ?_
  rw [iSup_inf_eq]
  refine iSup_le fun he' => ?_
  rcases he' with ⟨e, he, -, he'e, h2⟩ | ⟨hinc, -, -⟩
  · have h3 : ι e'.1 ⊓ (eqF x (codeBits e'.2)).val ⊓ ι c ≤ ι e.1 ⊓ (eqF x (codeBits e.2)).val := by
      rw [h2]
      exact inf_le_left.trans (inf_le_inf_right _ (ι_mono he'e))
    exact h3.trans (le_iSup₂_of_le e he le_rfl)
  · have hbot : ι e'.1 ⊓ ι c = ⊥ := ι_inf_eq_bot_iff.2 fun h => hinc (h.mono le_rfl hc)
    have h3 : ι e'.1 ⊓ (eqF x (codeBits e'.2)).val ⊓ ι c ≤ ⊥ := by
      rw [← hbot]
      exact inf_le_inf_right _ inf_le_left
    exact h3.trans bot_le

theorem unbounded_inf {c : PP} {Q : SName Om1 PP}
    (hcQ : c ⊩ (⨅ β : Om1, ⨆ (ξ : Om1) (_ : β < ξ), Q ξ)) :
    c ⊩ (⨅ β : Om1, ⨆ (ξ : Om1) (_ : β < ξ), Q ξ ⊓ ι c) := by
  rw [forces_iff_ι_le] at hcQ ⊢
  refine le_iInf fun β => ?_
  have h1 : ι c ≤ (⨆ (ξ : Om1) (_ : β < ξ), Q ξ) ⊓ ι c :=
    le_inf ((le_iInf_iff.1 hcQ) β) le_rfl
  simpa only [iSup_inf_eq] using h1

include H in
/-- Localization: if a condition `c₁` forces that `X(𝒳)` cannot be countably colored, then below
`c₁` there is an uncountable clique in `X(𝒳)`.  The table used is `𝒳` below `c₁` and all of `Z`
(given by `hZ`: `Z` cannot be countably colored) on the conditions incompatible with `c₁`. -/
theorem main_ground_local_of (𝒳 : Set (PP × PCode))
    (h𝒳 : ∀ e ∈ 𝒳, e.2.Ctbl ∧ ∀ w ∈ e.2.words, w.Fin) (c₁ : PP)
    (hX : ∀ c₀ ≤ c₁, ∀ E : ℕ → CCode, (∀ j, UnaryColor (E j)) →
      ∃ c ≤ c₀, ∃ e ∈ 𝒳, c ≤ e.1 ∧
        c ⊩ ⨅ j, (memF wordAtom (E j) (fun _ => (codeBits e.2 : Bits PP))).valᶜ)
    (hZ : ∀ c₀ : PP, ∀ E : ℕ → CCode, (∀ j, UnaryColor (E j)) →
      ∃ c ≤ c₀, ∃ y : PCode, y.Ctbl ∧ (∀ w ∈ y.words, w.Fin) ∧
        c ⊩ ⨅ j, (memF wordAtom (E j) (fun _ => (codeBits y : Bits PP))).valᶜ) :
    ∀ c₀ ≤ c₁, ∃ c ≤ c₀, ∃ (y : Om1 → Bits PP) (Q : SName Om1 PP),
      c ⊩ (⨅ β : Om1, ⨆ (ξ : Om1) (_ : β < ξ), Q ξ) ∧
      (∀ ξ, Q ξ ≤ tableMem 𝒳 (y ξ)) ∧
      ∀ ξ ξ', ξ ≠ ξ' → Q ξ ⊓ Q ξ' ≤ (adjF (y ξ) (y ξ')).val := by
  intro c₀ hc₀
  obtain ⟨c, hc, y, Q, hcQ, hQ, hadj⟩ :=
    main_ground_of H (locTab 𝒳 c₁) (locTab_small h𝒳 c₁) (locTab_X hX hZ) c₀
  refine ⟨c, hc, y, fun ξ => Q ξ ⊓ ι c, unbounded_inf hcQ, fun ξ => ?_, fun ξ ξ' h => ?_⟩
  · exact (inf_le_inf_right _ (hQ ξ)).trans (locTab_le 𝒳 (hc.trans hc₀) (y ξ))
  · exact (inf_le_inf inf_le_left inf_le_left).trans (hadj ξ ξ' h)

end Main

end Sec7

end

end OCA
