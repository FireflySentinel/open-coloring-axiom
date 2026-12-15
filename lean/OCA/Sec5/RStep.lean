import OCA.Sec5.StepT
import OCA.Sec5.Merge
import OCA.Sec5.Witness
import OCA.Sec6.RTrans

/-!
# PROOF.md §5.3–§5.5 in ground form: the step at an `R` layer

Below a condition `q ≤ h^β` at an `R` layer `β`, the new nodes are sent by `ρ` to fresh nodes of
their fibers whose strings copy `h` below `η`, copy the old brother from `η` on (forced: `h^{β+1}`
lists siblings at the height `η`), and for the free parents are contained in all reference strings
and avoid the forbidden positions.  At a later `T` layer `γ` the references are the images of the
new nodes under a completion `π_γ` of `h|γ` (Lemma 6 for the shorter environment); for each new slot
tuple of the condition, Lemma 4 gives the forbidden positions (after pulling back along `π_γ`), and
§5.5 (`OCA.Sec6.transferR`) shows that the moved side items are avoided.  The slots of the condition
are handled by an `ω`-sequence of strengthenings.  Only the slot tuples actually present are needed
(the ground form of the generic criterion, `OCA.Sec5.merge`).

This file: the retention sets read in a condition, the witnesses of the second and third kind at a
level `γ ≤ α`, and fresh images of the new nodes of an `R` layer.
-/

namespace OCA

open Classical Transport Cardinal

noncomputable section

namespace Sec5

attribute [local instance] Sec6.wordOrderTop

/-! ## Retention sets read in a condition -/

section RNames

variable {α : WithTop Th} {β : Th}

/-- If, in `p`, the string of `n` is contained in that of a sibling `n'` (below the height of `p`),
every condition below `p` forces `A_n ⊆ A_{n'}` (above the height siblings agree). -/
theorem forces_AName_imp_of_str (hβR : β.IsR) (hβα : (β : WithTop Th) < α) {p d : Cond}
    (hd : Cle α d p) (hdm : d ∈ Cs α) {n n' : Node} (hnl : n.layer = β) (hn'l : n'.layer = β)
    (hn : n ∈ (p β).r.nodes) (hn' : n' ∈ (p β).r.nodes) (hpar : n.par = n'.par)
    (hstr : ∀ ζ < (p β).r.height, (p β).r.str n ζ = true → (p β).r.str n' ζ = true)
    (ξ : Om1) : (⟨d, hdm⟩ : C α) ⊩ (AName α n ξ ⇨ AName α n' ξ) := by
  refine forces_himp.2 fun e he hA => ?_
  unfold AName at hA ⊢
  rw [hnl] at hA
  rw [hn'l]
  refine RO.mem_reg.2 fun e₁ he₁ => ?_
  obtain ⟨e₂, he₂, t, ht, he₂t⟩ := RO.mem_reg.1 hA e₁ he₁
  have he₂d : Cle α e₂.val d := ⟨e₂.mem, hdm, he₂.trans (he₁.trans he)⟩
  have he₂p : Cle α e₂.val p := CLe.trans he₂d hd
  obtain ⟨t1, t2, t3⟩ := L2.Cle_R_layer hβR hβα (show Cle α e₂.val t.val from
    ⟨e₂.mem, t.mem, he₂t⟩)
  obtain ⟨p1, p2, p3⟩ := L2.Cle_R_layer hβR hβα he₂p
  have hstr2 : (e₂.val β).r.str n ξ = true := by rw [t3 n ht.1 ξ ht.2.1]; exact ht.2.2
  have hξ2 : ξ < (e₂.val β).r.height := lt_of_lt_of_le ht.2.1 t2
  refine ⟨e₂, he₂, e₂, ⟨p1 hn', hξ2, ?_⟩, le_rfl⟩
  by_cases hξ : ξ < (p β).r.height
  · rw [p3 n' hn' ξ hξ]
    apply hstr ξ hξ
    rw [← p3 n hn ξ hξ]
    exact hstr2
  · rw [← Layers.R.agree_after hβR hβα he₂p hn hn' hpar (not_lt.1 hξ) hξ2]
    exact hstr2

/-- If, in `p`, the string of `n` is `0` at `ξ` (below the height of `p`), every condition below
`p` forces `ξ ∉ A_n`. -/
theorem forces_AName_compl_of_str (hβR : β.IsR) (hβα : (β : WithTop Th) < α) {p d : Cond}
    (hd : Cle α d p) (hdm : d ∈ Cs α) {n : Node} (hnl : n.layer = β)
    (hn : n ∈ (p β).r.nodes) {ξ : Om1} (hξ : ξ < (p β).r.height)
    (hstr : (p β).r.str n ξ = false) : (⟨d, hdm⟩ : C α) ⊩ (AName α n ξ)ᶜ := by
  refine forces_compl.2 fun e he hA => ?_
  unfold AName at hA
  rw [hnl] at hA
  obtain ⟨e₂, he₂, t, ht, he₂t⟩ := RO.mem_reg.1 hA e le_rfl
  have he₂p : Cle α e₂.val p := CLe.trans ⟨e₂.mem, hdm, he₂.trans he⟩ hd
  obtain ⟨-, -, t3⟩ := L2.Cle_R_layer hβR hβα (show Cle α e₂.val t.val from
    ⟨e₂.mem, t.mem, he₂t⟩)
  obtain ⟨-, -, p3⟩ := L2.Cle_R_layer hβR hβα he₂p
  have h1 := p3 n hn ξ hξ
  rw [t3 n ht.1 ξ ht.2.1, ht.2.2, hstr] at h1
  exact Bool.noConfusion h1

end RNames

/-! ## Witnesses at a level `γ ≤ α` -/

namespace Setting

variable {𝒬 : Set QFam} (S : Setting 𝒬)

/-- Witnesses of the second kind at the level `γ`, valid below `h|γ`. -/
theorem anti_witness_lev (hQ : qAntiS ∈ 𝒬) {γ : Th}
    (hγM : Obj.lay (γ : WithTop Th) ∈ S.M.carrier) (hγα : (γ : WithTop Th) ≤ S.α)
    {J : Set Node} (hJM : Obj.nset J ∈ S.M.carrier) {F : CCode} (hFM : F ∈ S.M.codes)
    (hg : Sec6.Good2 γ J (Sec6.cleanR F)) :
    ∃ 𝒜 : Stem → Set (Word × Bool), ∃ g : Cond, Cle γ (S.h.restrict γ) g ∧
      ∀ σ, Sec6.V2 γ (J ∪ Sec6.RK.nw J (Sec6.cleanR F)) (Sec6.cleanR F) σ (𝒜 σ) g := by
  have h2 : CCCin (γ : WithTop Th) (γ : WithTop Th) := fun A => lemma2_ccc (γ : WithTop Th) A
  obtain ⟨i, W, -, hgood⟩ := S.good.meets qAntiS hQ
    [Obj.lay (γ : WithTop Th), Obj.nset J, Obj.ccode F] (S.M.mem3 hγM hJM hFM) hγα
    (Sec6.anti_dense h2 J F)
  have hg' : Cond.res (S.g i) (γ : WithTop Th) ∈ (qAntiBody γ J F).good W := hgood
  refine ⟨W, Cond.res (S.g i) γ, ?_, hg' hg⟩
  rw [Cond.res_coe]
  exact cle_restrict hγα (S.h_le i)

/-- Witnesses of the third kind at the level `γ`, valid below `h|γ`. -/
theorem gam_witness_lev (hQ : qGamS ∈ 𝒬) {γ β : Th}
    (hγM : Obj.lay (γ : WithTop Th) ∈ S.M.carrier) (hγα : (γ : WithTop Th) ≤ S.α)
    (hβM : Obj.lay (β : WithTop Th) ∈ S.M.carrier) {J I : Set Node}
    (hJM : Obj.nset J ∈ S.M.carrier) (hIM : Obj.nset I ∈ S.M.carrier) {F : CCode}
    (hFM : F ∈ S.M.codes) {ζ : Om1} (hζ : ζ ∈ S.M.om) (hg : Sec6.RK.Good γ β J I (Sec6.cleanR F)) :
    ∃ W : Sec4.KC → Sec4.Spec (Sec6.RK.freeN I J (Sec6.cleanR F)) → CCode,
      ∀ p, Sec6.LowLe (Sec6.RK.freeN I J (Sec6.cleanR F)) ζ p → ∀ j, W p j ∈ S.M.codes ∧
        ∀ q, Cle γ q (S.h.restrict γ) → Sec6.GProp hg p j (W p j) q := by
  have h2 : CCCin (γ : WithTop Th) (γ : WithTop Th) := fun A => lemma2_ccc (γ : WithTop Th) A
  obtain ⟨i, W, hobj, hgood⟩ := S.good.meets qGamS hQ
    [Obj.lay (γ : WithTop Th), Obj.lay (β : WithTop Th), Obj.nset J, Obj.nset I, Obj.ccode F,
      Obj.om ζ] (Sec6.mem6 hγM hβM hJM hIM hFM hζ) hγα (Sec6.gam_dense h2 J I F ζ)
  have hg' : Cond.res (S.g i) (γ : WithTop Th) ∈ (qGamBody γ β J I F ζ).good W := hgood
  refine ⟨W, fun p hp j => ⟨hobj ⟨W p j, ⟨p, j, hp, rfl⟩, rfl⟩, fun q hq => ?_⟩⟩
  refine (hg' hg p hp j).mono (CLe.trans hq ?_)
  rw [Cond.res_coe]
  exact cle_restrict hγα (S.h_le i)

end Setting

/-! ## Fresh images of the new nodes of an `R` layer -/

/-- New nodes of an `R` layer can be sent to fresh nodes of their fibers (outside a given countable
set) by an admissible permutation fixing `I ∪ D_{<β}`. -/
theorem exists_relab_fresh_R {I : Set Node} (hI : DownClosed I) (hIc : #I ≤ μc) {β : Th}
    (hβ : β.IsR) {N : Set Node} (hN : N.Countable) (hND : N ⊆ D β) (hNI : ∀ t ∈ N, t ∉ I)
    {A : Set Node} (hA : A.Countable) :
    ∃ ρ : NodeEquiv, Relab ρ ∧ (∀ n ∈ I ∪ Dlt β, ρ.toEquiv n = n) ∧
      ∀ t ∈ N, ρ.toEquiv t ∈ D β ∧ ρ.toEquiv t ∉ A ∧ (ρ.toEquiv t).par = t.par := by
  have hIA : #(I ∪ A : Set Node) ≤ μc :=
    (mk_union_le I A).trans (add_le_of_le aleph0_le_μc hIc
      ((Cardinal.mk_le_aleph0_iff.2 hA.to_subtype).trans aleph0_le_μc))
  let f : Th → Dl → Dl → Dl → Node := fun γ j i k => Node.rnode γ j i k
  have hinj : ∀ γ j i, Function.Injective (f γ j i) := fun γ j i _ _ h => by
    cases h; rfl
  have hemb : ∀ γ j i, Nonempty (f γ j i ⁻¹' N ↪ ((f γ j i ⁻¹' (I ∪ A))ᶜ : Set Dl)) := by
    intro γ j i
    rw [← Cardinal.le_def]
    have hc : #((f γ j i ⁻¹' (I ∪ A))ᶜ : Set Dl) = #Dl :=
      mk_compl_of_infinite _ (lt_of_le_of_lt ((mk_preimage_le (hinj γ j i) _).trans hIA) μc_lt_δ)
    rw [hc]
    exact (Cardinal.mk_le_aleph0_iff.2 (hN.preimage (hinj γ j i)).to_subtype).trans aleph0_le_δ
  let e : ∀ γ j i, f γ j i ⁻¹' N ↪ ((f γ j i ⁻¹' (I ∪ A))ᶜ : Set Dl) :=
    fun γ j i => Classical.choice (hemb γ j i)
  let gk : Th → Dl → Dl → Dl → Dl := fun γ j i k =>
    if h : k ∈ f γ j i ⁻¹' N then (e γ j i ⟨k, h⟩).1 else k
  let g : Node → Node := fun n => match n with
    | .rnode γ j i k => .rnode γ j i (gk γ j i k)
    | n => n
  have hshape : ∀ t ∈ N, ∃ γ j i k, t = Node.rnode γ j i k := fun t ht => by
    obtain ⟨γ, j, i, k, rfl, -⟩ := Layers.mem_D_R hβ (hND ht)
    exact ⟨γ, j, i, k, rfl⟩
  have hgt : ∀ t ∈ N, g t ∉ I ∧ g t ∉ A := by
    intro t ht
    obtain ⟨γ, j, i, k, rfl⟩ := hshape t ht
    have hk : k ∈ f γ j i ⁻¹' N := ht
    have hmem := (e γ j i ⟨k, hk⟩).2
    have hg : g (Node.rnode γ j i k) = Node.rnode γ j i (e γ j i ⟨k, hk⟩).1 := by
      show Node.rnode γ j i (gk γ j i k) = _
      simp only [gk, dif_pos hk]
    rw [hg]
    exact ⟨fun h => hmem (Or.inl h), fun h => hmem (Or.inr h)⟩
  have hfib : ∀ t ∈ N, FiberTarget NodeEquiv.refl t (g t) := by
    intro t ht
    obtain ⟨γ, j, i, k, rfl⟩ := hshape t ht
    exact FiberTarget.rnode_refl
  have hginj : Set.InjOn g N := by
    intro t ht t' ht' h
    obtain ⟨γ, j, i, k, rfl⟩ := hshape t ht
    obtain ⟨γ', j', i', k', rfl⟩ := hshape t' ht'
    have h' : Node.rnode γ j i (gk γ j i k) = Node.rnode γ' j' i' (gk γ' j' i' k') := h
    obtain ⟨rfl, rfl, rfl, hk⟩ := Node.rnode.inj h'
    have hk1 : k ∈ f γ j i ⁻¹' N := ht
    have hk2 : k' ∈ f γ j i ⁻¹' N := ht'
    simp only [gk, dif_pos hk1, dif_pos hk2] at hk
    have := (e γ j i).injective (Subtype.ext hk)
    rw [show k = k' from congrArg Subtype.val this]
  obtain ⟨ρ, hρ, hρfix, hρg⟩ := exists_relab_fix_prescribe hI hIc hN hND hNI hfib
    (fun t ht => (hgt t ht).1) hginj
  refine ⟨ρ, hρ, hρfix, fun t ht => ⟨?_, ?_, ?_⟩⟩
  · exact (hρ.mem_D_iff (WithTop.coe_lt_top β) t).2 (hND ht)
  · rw [hρg t ht]
    exact (hgt t ht).2
  · rw [hρg t ht]
    obtain ⟨γ, j, i, k, rfl⟩ := hshape t ht
    rfl

/-! ## The new nodes at the layer `β` -/

namespace Setting

variable {𝒬 : Set QFam} (S : Setting 𝒬)

theorem New_countable (β : Th) : (S.New β).Countable :=
  (S.M.countable.preimage fun _ _ h => Obj.node.inj h).mono fun _ hr => hr.1

/-- `h^{β+1}` and `h` have the same datum at the `R` layer `β`. -/
theorem hc_succ_R_datum {β : Th} (hβα : (β : WithTop Th) < S.α) :
    ((S.hc (β.succ : WithTop Th)) β).r = (S.h β).r := by
  rw [S.hc_r]
  have hfacts := datum_facts S.h_mem hβα
  have hJ : ∀ n ∈ (S.h β).r.nodes, n ∈ S.J (β.succ : WithTop Th) := fun n hn =>
    Or.inr (D_subset_Dlt_succ β (hfacts.2.1 hn))
  refine RData.ext' ?_ rfl fun r ζ => ?_
  · show (S.h β).r.nodes ∩ S.J (β.succ : WithTop Th) = (S.h β).r.nodes
    exact Set.inter_eq_left.2 fun n hn => hJ n hn
  · show (if r ∈ S.J (β.succ : WithTop Th) then (S.h β).r.str r ζ else false) = (S.h β).r.str r ζ
    split_ifs with hr
    · rfl
    · cases hs : (S.h β).r.str r ζ
      · rfl
      · exact absurd (hJ r (hfacts.2.2 r ζ hs)) hr

/-- **The new nodes at the layer `β`.**  Below `p ≤ h^β`, the images `ρ n` of the new nodes (fresh,
in their fibers) are listed with the strings of `h` below `η`; from `η` on, the new nodes of a
parent with an old brother copy it, and those of a free parent share a string contained in all
the reference strings `Ref n` and avoiding the positions `E`.  The result is compatible with
`ρ h^{β+1}` at the layer `β`. -/
theorem R_put {β : Th} (hβR : β.IsR) (hβα : (β : WithTop Th) < S.α) (hβM : β ∈ S.M.lay)
    {p : Cond} (hp : Cle S.α p (S.hc β)) {ρ : NodeEquiv} (hρJ : Fixes ρ (S.J β))
    (hρN : ∀ n ∈ S.New β, ρ.toEquiv n ∈ D β ∧ ρ.toEquiv n ∉ (p β).r.nodes ∧
      (ρ.toEquiv n).par = n.par)
    (Ref : Node → Set Node) (hRefc : ∀ n ∈ S.New β, (Ref n).Countable)
    (hRef : ∀ n ∈ S.New β, ∀ v ∈ Ref n, v ∈ (p β).r.nodes ∧
      (∀ ξ < S.η, (p β).r.str v ξ = (S.h β).r.str n ξ) ∧
      ∀ o ∈ S.M.nod, o ∈ S.I → o ∈ D β → o.par = n.par →
        ∀ ξ, S.η ≤ ξ → ξ < (p β).r.height → (p β).r.str v ξ = (p β).r.str o ξ)
    (E : Set (Node × Om1)) (hEc : E.Countable) (hEη : ∀ z ∈ E, S.η ≤ z.2) :
    ∃ r, Cle S.α r p ∧ (∀ ξ, ξ ≠ β → r ξ = p ξ) ∧
      Layers.RExt (r β).r ((((S.hc (β.succ : WithTop Th)).map ρ) β).r) ∧
      (∀ n ∈ S.New β, ρ.toEquiv n ∈ (r β).r.nodes) ∧
      (∀ n ∈ S.New β, ∀ v ∈ Ref n, v ∈ (r β).r.nodes ∧
        ∀ ζ < (r β).r.height, (r β).r.str (ρ.toEquiv n) ζ = true → (r β).r.str v ζ = true) ∧
      (∀ n ∈ S.New β, ¬ S.OldBro β n → ∀ ξ, (n.par, ξ) ∈ E →
        ξ < (r β).r.height ∧ (r β).r.str (ρ.toEquiv n) ξ = false) := by
  set x := (p β).r with hx
  set oldH := x.height with hoH
  -- `p` over `h^β` at the layer `β`
  have hext := Layers.R.ext_of_cle hβR hβα hp
  obtain ⟨hhn, hhh, -⟩ := S.h_R hβR hβα hβM
  have hcβ : (S.hc β β).r = (S.h β).r.cut (S.J β) := S.hc_r β β
  have hηH : S.η ≤ oldH := by
    have := hext.height
    rw [hcβ] at this
    show S.η ≤ x.height
    rw [← hhh]
    exact this
  -- the old brothers
  let hasO : Node → Prop := fun t => ∃ o, o ∈ S.M.nod ∧ o ∈ S.I ∧ o ∈ D β ∧ o.par = t
  let oO : Node → Node := fun t => if h : hasO t then Classical.choose h else t
  have hoO : ∀ t, hasO t → (oO t ∈ S.M.nod ∧ oO t ∈ S.I ∧ oO t ∈ D β ∧ (oO t).par = t) :=
    fun t h => by
      have he : oO t = Classical.choose h := dif_pos h
      rw [he]
      exact Classical.choose_spec h
  -- old nodes of `h^β`
  have hold : ∀ o, o ∈ S.M.nod → o ∈ S.I → o ∈ D β → o ∈ (S.hc β β).r.nodes := by
    intro o hoM hoI hoD
    rw [hcβ]
    exact ⟨by rw [hhn]; exact ⟨hoM, hoD⟩, S.I_subset_J β hoI⟩
  have holdx : ∀ o, o ∈ S.M.nod → o ∈ S.I → o ∈ D β → o ∈ x.nodes := fun o h1 h2 h3 =>
    hext.nodes (hold o h1 h2 h3)
  have hsame : ∀ o o', o ∈ S.M.nod → o ∈ S.I → o ∈ D β → o' ∈ S.M.nod → o' ∈ S.I → o' ∈ D β →
      o.par = o'.par → ∀ ζ, S.η ≤ ζ → ζ < oldH → x.str o ζ = x.str o' ζ := by
    intro o o' h1 h2 h3 h1' h2' h3' hpar ζ hζ hζ'
    have hh : (S.hc β β).r.height = S.η := by rw [hcβ]; exact hhh
    exact hext.same o (hold o h1 h2 h3) o' (hold o' h1' h2' h3') hpar ζ (by rw [hh]; exact hζ) hζ'
  -- the new height
  obtain ⟨H, hH⟩ := Om1.exists_gt ((Set.countable_singleton oldH).union (hEc.image Prod.snd))
  have hoHH : oldH ≤ H := (hH oldH (Or.inl rfl)).le
  have hEH : ∀ z ∈ E, z.2 < H := fun z hz => hH z.2 (Or.inr ⟨z, hz, rfl⟩)
  -- the strings
  let oldS : Node → Om1 → Bool := fun v ξ => if ξ < oldH then x.str v ξ else false
  let Rall : Node → Set Node := fun t => {v | ∃ n ∈ S.New β, n.par = t ∧ v ∈ Ref n}
  let newstr : Node → Om1 → Bool := fun t ξ =>
    if hasO t then oldS (oO t) ξ else decide ((∀ v ∈ Rall t, oldS v ξ = true) ∧ (t, ξ) ∉ E)
  let f : Node → Om1 → Bool := fun m ξ =>
    if ξ < S.η then (S.h β).r.str (ρ.toEquiv.symm m) ξ else newstr m.par ξ
  let b : Node → Om1 → Bool := fun _ _ => false
  let N : Set Node := ρ.toEquiv '' S.New β
  have hNc : N.Countable := (S.New_countable β).image _
  have hND : N ⊆ D β := by
    rintro _ ⟨n, hn, rfl⟩
    exact (hρN n hn).1
  obtain ⟨r, hr, hrp, hrβ, hro⟩ := Layers.R.extend hβR hβα hp.fst hNc hND hoHH f b
  have hrnodes : (r β).r.nodes = x.nodes ∪ N := by rw [hrβ]; rfl
  have hrheight : (r β).r.height = H := by rw [hrβ]; rfl
  have hstr_old : ∀ v ∈ x.nodes, ∀ ζ, ζ < H → (r β).r.str v ζ = oldS v ζ := by
    intro v hv ζ hζ
    rw [hrβ]
    by_cases h1 : ζ < oldH
    · rw [Layers.RData.extend_str_old hv h1]
      simp only [oldS, if_pos h1]
    · rw [Layers.RData.extend_str_old_new hv (not_lt.1 h1) hζ]
      simp only [oldS, if_neg h1, b]
  have hstr_new : ∀ n ∈ S.New β, ∀ ζ, ζ < H → (r β).r.str (ρ.toEquiv n) ζ =
      (if ζ < S.η then (S.h β).r.str n ζ else newstr n.par ζ) := by
    intro n hn ζ hζ
    rw [hrβ, Layers.RData.extend_str_new (hρN n hn).2.1 (Set.mem_image_of_mem _ hn) hζ]
    simp only [f, Equiv.symm_apply_apply, (hρN n hn).2.2]
  refine ⟨r, hrp, hro, ?_, fun n hn => by
    rw [hrnodes]; exact Or.inr (Set.mem_image_of_mem _ hn), ?_, ?_⟩
  · -- compatibility with `ρ h^{β+1}`
    rw [Cond.map_apply, LDatum.map_r, S.hc_succ_R_datum hβα]
    -- the nodes of `ρ h` at the layer `β`
    have hun : ∀ a ∈ ((S.h β).r.map ρ).nodes, ∃ m, m ∈ S.M.nod ∧ m ∈ D β ∧ a = ρ.toEquiv m :=
      by
        rintro a ⟨m, hm, rfl⟩
        rw [hhn] at hm
        exact ⟨m, hm.1, hm.2, rfl⟩
    -- every node of `ρ h` at the layer `β` has the canonical string of its parent above `η`
    let canon : Node → Om1 → Bool := fun t ζ => if hasO t then oldS (oO t) ζ else newstr t ζ
    have hcanon : ∀ a ∈ ((S.h β).r.map ρ).nodes, ∀ ζ, S.η ≤ ζ → ζ < H →
        (r β).r.str a ζ = canon a.par ζ := by
      intro a ha ζ hζ hζH
      obtain ⟨m, hmM, hmD, rfl⟩ := hun a ha
      by_cases hmI : m ∈ S.I
      · have hρm : ρ.toEquiv m = m := hρJ m (S.I_subset_J β hmI)
        rw [hρm, hstr_old m (holdx m hmM hmI hmD) ζ hζH]
        have hO : hasO m.par := ⟨m, hmM, hmI, hmD, rfl⟩
        simp only [canon, if_pos hO]
        obtain ⟨h1, h2, h3, h4⟩ := hoO m.par hO
        by_cases hζo : ζ < oldH
        · simp only [oldS, if_pos hζo]
          exact hsame m (oO m.par) hmM hmI hmD h1 h2 h3 h4.symm ζ hζ hζo
        · simp only [oldS, if_neg hζo]
      · have hn : m ∈ S.New β := ⟨hmM, hmD, hmI⟩
        rw [hstr_new m hn ζ hζH, if_neg (not_lt.2 hζ), (hρN m hn).2.2]
        simp only [canon, newstr]
        split_ifs <;> rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨m, hmM, hmD, rfl⟩ := hun a ha
      rw [hrnodes]
      by_cases hmI : m ∈ S.I
      · rw [hρJ m (S.I_subset_J β hmI)]
        exact Or.inl (holdx m hmM hmI hmD)
      · exact Or.inr ⟨m, ⟨hmM, hmD, hmI⟩, rfl⟩
    · rw [RData.map_height, hrheight, hhh]
      exact hηH.trans hoHH
    · intro a ha ζ hζ
      have hζ' : ζ < S.η := by rw [RData.map_height, hhh] at hζ; exact hζ
      obtain ⟨m, hmM, hmD, rfl⟩ := hun a ha
      rw [RData.map_str, Equiv.symm_apply_apply]
      have hζH : ζ < H := lt_of_lt_of_le hζ' (hηH.trans hoHH)
      by_cases hmI : m ∈ S.I
      · rw [hρJ m (S.I_subset_J β hmI), hstr_old m (holdx m hmM hmI hmD) ζ hζH]
        have hζo : ζ < oldH := lt_of_lt_of_le hζ' hηH
        simp only [oldS, if_pos hζo]
        have hζc : ζ < (S.hc β β).r.height := by
          rw [hcβ]
          show ζ < (S.h β).r.height
          rw [hhh]
          exact hζ'
        have h1 := hext.str m (hold m hmM hmI hmD) ζ hζc
        rw [h1, hcβ]
        show (if m ∈ S.J β then (S.h β).r.str m ζ else false) = _
        rw [if_pos (S.I_subset_J β hmI)]
      · have hn : m ∈ S.New β := ⟨hmM, hmD, hmI⟩
        rw [hstr_new m hn ζ hζH, if_pos hζ']
    · intro a ha a' ha' hpar ζ hζ hζ'
      have hζη : S.η ≤ ζ := by rw [RData.map_height, hhh] at hζ; exact hζ
      have hζH : ζ < H := by rw [hrheight] at hζ'; exact hζ'
      rw [hcanon a ha ζ hζη hζH, hcanon a' ha' ζ hζη hζH, hpar]
  · -- the references
    intro n hn v hv
    obtain ⟨hvx, hvlow, hvold⟩ := hRef n hn v hv
    refine ⟨by rw [hrnodes]; exact Or.inl hvx, fun ζ hζ hρs => ?_⟩
    rw [hrheight] at hζ
    rw [hstr_old v hvx ζ hζ]
    rw [hstr_new n hn ζ hζ] at hρs
    by_cases hζη : ζ < S.η
    · rw [if_pos hζη] at hρs
      have hζo : ζ < oldH := lt_of_lt_of_le hζη hηH
      simp only [oldS, if_pos hζo]
      rw [hvlow ζ hζη]
      exact hρs
    · rw [if_neg hζη] at hρs
      simp only [newstr] at hρs
      split_ifs at hρs with hO
      · obtain ⟨h1, h2, h3, h4⟩ := hoO n.par hO
        by_cases hζo : ζ < oldH
        · simp only [oldS, if_pos hζo] at hρs ⊢
          rw [hvold (oO n.par) h1 h2 h3 h4 ζ (not_lt.1 hζη) hζo]
          exact hρs
        · simp only [oldS, if_neg hζo] at hρs
          exact absurd hρs Bool.false_ne_true
      · have := (of_decide_eq_true hρs).1 v ⟨n, hn, rfl, hv⟩
        exact this
  · -- the forbidden positions
    intro n hn hnO ξ hξE
    have hξH : ξ < H := hEH _ hξE
    refine ⟨by rw [hrheight]; exact hξH, ?_⟩
    rw [hstr_new n hn ξ hξH, if_neg (not_lt.2 (hEη _ hξE))]
    have hO : ¬ hasO n.par := fun ⟨o, h1, h2, h3, h4⟩ => hnO ⟨o, h1, h2, h3, h4⟩
    simp only [newstr, if_neg hO]
    exact decide_eq_false fun h => h.2 hξE

end Setting

/-! ## The references at the later `T` layers -/

theorem cle_of_le' {α : WithTop Th} {c c' : C α} (h : c ≤ c') : Cle α c.val c'.val :=
  ⟨c.mem, c'.mem, h⟩

namespace Setting

variable {𝒬 : Set QFam} (S : Setting 𝒬)

/-- The `T` layers checked in the step at the `R` layer `β`. -/
def Gset (β : Th) : Set Th :=
  {γ | γ.IsT ∧ (β : WithTop Th) < γ ∧ (γ : WithTop Th) < S.α ∧ γ ∈ S.M.lay}

theorem Gset_countable (β : Th) : (S.Gset β).Countable :=
  (S.M.countable.preimage (f := fun γ : Th => Obj.lay (γ : WithTop Th))
    fun a b h => WithTop.coe_injective (Obj.lay.inj h)).mono fun _ hγ => hγ.2.2.2

theorem J_mem {ℓ : WithTop Th} (hℓ : S.IsCut ℓ) : Obj.nset (S.J ℓ) ∈ S.M.carrier :=
  S.M.mem_of_sk (f := skNSet) (mem_allSk_basic (by simp [basicSk]))
    (xs := [Obj.nset S.I, Obj.lay ℓ]) (S.M.mem2 S.I_mem hℓ.2) (by simp [skNSet])
    (by simp [skNSet, Setting.J])

theorem J_inter_mem {ℓ : WithTop Th} (hℓ : S.IsCut ℓ) {γ : WithTop Th} (hγ : S.IsCut γ) :
    Obj.nset (S.J ℓ ∩ Dlt γ) ∈ S.M.carrier :=
  S.M.mem_of_sk (f := skNSet) (mem_allSk_basic (by simp [basicSk]))
    (xs := [Obj.nset (S.J ℓ), Obj.lay γ]) (S.M.mem2 (S.J_mem hℓ) hγ.2) (by simp [skNSet])
    (by simp [skNSet])

/-- `π` completes `h|γ` below `c|γ`, fixing `J_β ∩ D_{<γ}` (the reference of §5.3, (11)). -/
def RefOK (β γ : Th) (c : Cond) (π : NodeEquiv) : Prop :=
  Relab π ∧ (∀ n ∈ S.J β ∩ Dlt (γ : WithTop Th), π.toEquiv n = n) ∧
    Cle (γ : WithTop Th) (c.restrict γ) ((S.h.restrict γ).map π)

theorem RefOK.mono {β γ : Th} {c c' : Cond} {π : NodeEquiv} (h : S.RefOK β γ c π)
    (hc : Cle S.α c' c) (hγα : (γ : WithTop Th) ≤ S.α) : S.RefOK β γ c' π :=
  ⟨h.1, h.2.1, CLe.trans (cle_restrict hγα hc) h.2.2⟩

/-- References exist densely (Lemma 6 for the shorter environment `γ`). -/
theorem ref_dense (hS : S.Shorter) {β : Th} (hβ : S.IsCut β) {γ : Th} (hγ : γ ∈ S.Gset β)
    {c : Cond} (hc : Cle S.α c (S.hc β)) : ∃ c', Cle S.α c' c ∧ ∃ π, S.RefOK β γ c' π := by
  obtain ⟨_, hβγ, hγα, hγM⟩ := hγ
  have hγcut : S.IsCut γ := ⟨hγα.le, hγM⟩
  obtain ⟨-, hfwd⟩ := hS γ hγcut hγα
  have hres : Cle (γ : WithTop Th) (c.restrict γ)
      (((S.restrict γ hγcut).hc β).map NodeEquiv.refl) := by
    rw [Cond.map_refl, show (β : WithTop Th) = min (β : WithTop Th) γ from
      (min_eq_left hβγ.le).symm, S.restrict_hc, Cond.res_coe]
    exact cle_restrict hγα.le hc
  obtain ⟨π, hπ, -, hag, c₁, hc₁, hc₁π⟩ := hfwd β ⟨hβγ.le, hβ.2⟩ hβγ.le NodeEquiv.refl
    PRelab.refl (fun _ _ => rfl) (c.restrict γ) hres
  have hctop : (S.restrict γ hγcut).hc γ = S.h.restrict γ := by
    have := (S.restrict γ hγcut).hc_top
    rw [S.restrict_h, Cond.res_coe] at this
    exact this
  rw [hctop] at hc₁π
  have hcm : c ∈ Cs S.α := hc.fst
  have hc₁' : Cle (γ : WithTop Th) c₁ (Cond.res c γ) := by rw [Cond.res_coe]; exact hc₁
  refine ⟨Cond.spliceW c₁ c γ, Cle_spliceW hcm hγα.le hc₁', π, hπ, fun n hn => ?_, ?_⟩
  · have : n ∈ (S.restrict γ hγcut).J β := by
      rcases hn.1 with hI | hD
      · exact Or.inl ⟨hI, hn.2⟩
      · exact Or.inr hD
    exact hag n this
  · have h1 : (Cond.spliceW c₁ c γ).restrict γ = c₁ := by
      rw [← Cond.res_coe]
      exact res_spliceW hc₁.fst
    rw [h1]
    exact hc₁π

/-- One condition with references at all the checked layers. -/
theorem refs_all (hS : S.Shorter) {β : Th} (hβ : S.IsCut β) {q : Cond}
    (hq : Cle S.α q (S.hc β)) :
    ∃ q₁, Cle S.α q₁ q ∧ ∀ γ ∈ S.Gset β, ∃ π, S.RefOK β γ q₁ π := by
  haveI : Nonempty Th := ⟨Th.zero⟩
  obtain ⟨e, he⟩ := Set.countable_iff_exists_subset_range.1 (S.Gset_countable β)
  have hqm : q ∈ Cs S.α := hq.fst
  obtain ⟨q₁, hq₁, hall⟩ := countably_closed_meet (countablyClosed_C S.α) ⟨q, hqm⟩
    (fun n => {c : C S.α | e n ∈ S.Gset β → ∃ π, S.RefOK β (e n) c.val π})
    (fun n c hc => by
      by_cases hn : e n ∈ S.Gset β
      · obtain ⟨c', hc', π, hπ⟩ := S.ref_dense hS hβ hn (CLe.trans (cle_of_le' hc) hq)
        exact ⟨⟨c', hc'.fst⟩, hc'.2.2, fun _ => ⟨π, hπ⟩⟩
      · exact ⟨c, le_rfl, fun h => (hn h).elim⟩)
    (fun n c c' hc' hD hn => by
      obtain ⟨π, hπ⟩ := hD hn
      exact ⟨π, hπ.mono S (cle_of_le' hc') hn.2.2.1.le⟩)
  refine ⟨q₁.val, CLe.trans (cle_of_le' hq₁) (cle_of_le' (le_refl (⟨q, hqm⟩ : C S.α))), ?_⟩
  intro γ hγ
  obtain ⟨n, rfl⟩ := he hγ
  exact hall n hγ

/-! ## The new items and their slot tuples -/

/-- The facts on a side item of `h^{β+1}` at a later `T` layer. -/
theorem item_facts {β γ : Th} (hγT : γ.IsT) (hβγ : (β : WithTop Th) < γ)
    (hγα : (γ : WithTop Th) < S.α) (hγM : γ ∈ S.M.lay) {s : SideItem}
    (hs : s ∈ (S.hc (β.succ : WithTop Th) γ).t.side) :
    s ∈ S.M.items ∧ Allowed γ s ∧ s.In (S.J (β.succ : WithTop Th)) ∧ (∀ i, s.par i ∈ S.I) := by
  rw [S.hc_t] at hs
  obtain ⟨hs₀, hsJ⟩ := hs
  obtain ⟨-, -, hside, -⟩ := S.h_T hγT hγα hγM
  rw [hside] at hs₀
  refine ⟨hs₀.1, hs₀.2, hsJ, fun i => ?_⟩
  have hγβ : γ ≠ β := fun h => by subst h; exact lt_irrefl _ hβγ
  have hD := hs₀.2.2.1 i
  rcases (S.J_succ_iff hγβ hD).1 (hsJ.1 i) with h | h
  · exact h
  · have h1 := layer_lt_of_mem_Dlt h
    rw [layer_of_mem_D hD] at h1
    exact absurd (lt_trans h1 hβγ) (lt_irrefl _)

/-- The point codes of new slots at parents of `I` are supported by `J_β ∩ D_{<γ}`. -/
theorem tuple_nodes {β γ : Th} (hγT : γ.IsT) (hγα : (γ : WithTop Th) < S.α) {c : Cond}
    (hc : c ∈ Cs S.α) {par : ℕ → Node} (hpar : ∀ i, par i ∈ S.I) (ξs : ℕ → Om1) (i : ℕ) :
    (tupleCodes (c γ).t par ξs i).nodes ⊆ S.J β ∩ Dlt (γ : WithTop Th) := by
  intro n hn
  have hf := Layers.tupleCodes_facts hγT (Layers.tLegalFacts hγT (hc.2.2 γ hγα)) par ξs i
  refine ⟨Or.inl ?_, hf.2.2 hn⟩
  simp only [tupleCodes] at hn
  cases hy : (c γ).t.stem (par i) (ξs i) with
  | none =>
    rw [hy] at hn
    simp [PCode.nodes, Layers.PtCode.empty_words] at hn
  | some y =>
    rw [hy] at hn
    have hfq := Layers.tLegalFacts hγT (hc.2.2 γ hγα)
    exact S.I_down _ (hpar i) (imageOf_subset_pred _ (hfq.stemNodes _ _ y hy hn))

/-- Below a condition `c ≤ h^β` with a reference `π` at `γ`, a new slot tuple of `c` avoids the
colors (9) of Lemma 4 for every root with slots below `η` (pulled back along `π`): their codes lie
in `M`, are supported by `J_β ∩ D_{<γ}`, and so appear in `h^β` (rule 1). -/
theorem hav_task (hQG : qGamS ∈ 𝒬) {β : Th} (hβ : S.IsCut β) {γ : Th}
    (hγ : γ ∈ S.Gset β) {c : Cond} (hc : Cle S.α c (S.hc β)) {π : NodeEquiv}
    (hπ : S.RefOK β γ c π) {s₀ : SideItem}
    (hs₀ : s₀ ∈ (S.hc (β.succ : WithTop Th) γ).t.side) {ξs : ℕ → Om1}
    (hN : NewSlots (c γ).t (S.hc β γ).t s₀.d s₀.par ξs)
    (hg : Sec6.RK.Good γ β (S.J β ∩ Dlt (γ : WithTop Th)) (S.I ∩ Dlt (γ : WithTop Th))
      (Sec6.cleanR s₀.F))
    (hm : (c.restrict γ).map π.symm ∈ Cs γ) (x' : ℕ → PCode)
    (hx'd : ∀ i ∈ s₀.d, x' i = tupleCodes (c γ).t s₀.par ξs i)
    (hx'n : ∀ i, (x' i).nodes ⊆ S.J β ∩ Dlt (γ : WithTop Th)) :
    ∀ p, Sec4.LowRoot (Sec6.RK.freeN (S.I ∩ Dlt (γ : WithTop Th)) (S.J β ∩ Dlt (γ : WithTop Th))
        (Sec6.cleanR s₀.F)) S.η p → ∀ j,
      ∀ y : Sec4.PB γ (S.J β ∩ Dlt (γ : WithTop Th)),
        (Sec4.repB γ (S.J β ∩ Dlt (γ : WithTop Th))).c y ≤ ⟨_, hm⟩ →
        ¬ y ⊩ Sec4.memB (Sec6.cleanR s₀.F).dim (Sec6.RK.Gam hg p j)
          (Sec6.RK.xB γ (S.J β ∩ Dlt (γ : WithTop Th)) x') := by
  intro p hp j y hyc hy
  obtain ⟨hγT, hβγ, hγα, hγM⟩ := hγ
  have hγcut : S.IsCut γ := ⟨hγα.le, hγM⟩
  obtain ⟨hItem, hAll, -, hparI⟩ := S.item_facts hγT hβγ hγα hγM hs₀
  have hFM : s₀.F ∈ S.M.codes := S.item_objs_mem hItem (Or.inl (Or.inl (Or.inr rfl)))
  -- a bound for the slots of `p`
  have hfin : ((fun τ : Node × ℕ × Om1 => τ.2.2) '' p.trip).Finite :=
    (Sec4.KC.Fin.trip_finite hp.1).image _
  obtain ⟨ζ, hζT, hζmax⟩ := Set.exists_max_image
    (insert Om1.zero ((fun τ : Node × ℕ × Om1 => τ.2.2) '' p.trip)) id (hfin.insert _)
    ⟨_, Set.mem_insert _ _⟩
  have hζM : ζ ∈ S.M.om := by
    rcases hζT with rfl | ⟨τ, hτ, rfl⟩
    · exact S.zero_mem_om
    · rw [S.om_eq']
      exact hp.2.2 τ hτ
  have hlow : Sec6.LowLe (Sec6.RK.freeN (S.I ∩ Dlt (γ : WithTop Th))
      (S.J β ∩ Dlt (γ : WithTop Th)) (Sec6.cleanR s₀.F)) ζ p :=
    ⟨hp.1, hp.2.1, fun τ hτ => hζmax _ (Set.mem_insert_of_mem _ ⟨τ, hτ, rfl⟩)⟩
  obtain ⟨W, hW⟩ := S.gam_witness_lev hQG hγM hγα.le hβ.2 (S.J_inter_mem hβ hγcut)
    (S.I_inter_mem γ hγcut) hFM hζM hg
  obtain ⟨-, hWp⟩ := hW p hlow j
  have hq_le : Cle (γ : WithTop Th) ((c.restrict γ).map π.symm) (S.h.restrict γ) := by
    have := (relab_cle hπ.1.symm).2 hπ.2.2
    rwa [Cond.map_symm_map] at this
  obtain ⟨-, -, -, hWJ, hWmem⟩ := hWp _ hq_le
  set x : ℕ → PCode := tupleCodes (c γ).t s₀.par ξs with hxdef
  have hx : ∀ i, (x i).nodes ⊆ S.J β ∩ Dlt (γ : WithTop Th) := fun i =>
    S.tuple_nodes hγT hγα hc.fst hparI ξs i
  have hmem' := hWmem y (cle_of_le' hyc) x' hx'n hy
  -- rule 1 for the witness item of `h^β`
  have hWdim : (W p j).dim = s₀.d := by
    rw [(hWp _ hq_le).1, Sec6.cleanR_dim]
    exact hAll.2.2.1
  have hsW : (⟨s₀.d, s₀.par, W p j⟩ : SideItem) ∈ (S.hc β γ).t.side := by
    rw [S.hc_t]
    obtain ⟨-, -, hside, -⟩ := S.h_T hγT hγα hγM
    refine ⟨?_, fun i => Or.inl (hparI i), hWJ.trans Set.inter_subset_left⟩
    rw [hside]
    have hWM : Obj.ccode (W p j) ∈ S.M.carrier := (hW p hlow j).1
    refine ⟨S.M.mem_of_sk (f := skItemMk) (mem_allSk_basic (by simp [basicSk]))
      (xs := [Obj.item s₀, Obj.ccode (W p j)]) (S.M.mem2 hItem hWM) (by simp [skItemMk])
      (by simp [skItemMk]), hAll.1, hAll.2.1, hWdim,
      hWJ.trans Set.inter_subset_right, (hWp _ hq_le).2.1, (hWp _ hq_le).2.2.1⟩
  have hr1 := rule1_of_cle hc hγT hγα hsW hN
  rw [forcedOne_congr (agree_Hs γ), roMap_compl,
    show (memF wordAtom (W p j) (fun i => codeBits (tupleCodes (c γ).t s₀.par ξs i))).val =
      memC γ (W p j) x from rfl, roMap_memC_spec] at hr1
  have hr2 := (PRelab.forcedOne_memF_compl_iff (γ := γ) hπ.1.symm le_top (W p j) x
    (c.restrict γ)).2
  have hfixs : ∀ n ∈ S.J β ∩ Dlt (γ : WithTop Th), π.symm.toEquiv n = n := fun n hn => by
    show π.toEquiv.symm n = n
    rw [Equiv.symm_apply_eq, hπ.2.1 n hn]
  rw [CCode.map_eq_self (π := π.symm) fun n hn => hfixs n (hWJ hn)] at hr2
  have hxe : (fun i => codeBits ((x i).map π.symm) : ℕ → Bits (PG spec γ)) =
      fun i => codeBits (x i) := funext fun i => by
    rw [PCode.map_eq_self (π := π.symm) fun n hn => hfixs n (hx i hn)]
  rw [hxe] at hr2
  obtain ⟨hps, hforce⟩ := hr2 hr1
  have hmem : (y.val : PG spec γ) ⊩ (memF wordAtom (W p j) (fun i => codeBits (x i))).val := by
    rw [Layers.memF_congr wordAtom (W p j) (x' := fun i => codeBits (x i)) (fun i hi => by
      rw [hWdim] at hi
      rw [hx'd i hi])] at hmem'
    exact hmem'
  have hle : y.val ≤ (⟨((c.restrict γ).map π.symm, Word.empty), hps⟩ : PG spec γ) :=
    ⟨hyc, Word.le_def.2 ⟨fun _ => List.nil_prefix, fun _ _ => Finset.empty_subset _⟩⟩
  exact hmem.not_compl (hforce.mono hle)

end Setting

/-! ## The slot tuples, handled one after the other -/

/-- The point codes of a slot tuple, on the coordinates of the item. -/
def taskCodes (c : Cond) (τ : Th × SideItem × (ℕ → Om1)) : ℕ → PCode := fun i =>
  if i ∈ τ.2.1.d then tupleCodes (c τ.1).t τ.2.1.par τ.2.2 i else ⟨∅⟩

theorem mem_Dlt_succ' {β : Th} {n : Node} (h : n ∈ Dlt (β.succ : WithTop Th)) :
    n ∈ Dlt (β : WithTop Th) ∨ n ∈ D β := by
  obtain ⟨hlt, hn⟩ := mem_Dlt_iff.1 h
  have hle : n.layer ≤ β := Th.lt_succ_iff.1 (WithTop.coe_lt_coe.1 hlt)
  rcases eq_or_lt_of_le hle with heq | hlt'
  · right
    rw [← heq]
    exact hn
  · left
    exact mem_Dlt_iff.2 ⟨WithTop.coe_lt_coe.2 hlt', hn⟩

namespace Setting

variable {𝒬 : Set QFam} (S : Setting 𝒬)

/-- A slot tuple to be checked below `c`: a later `T` layer `γ`, an item of `h^{β+1}` there and
new slots of `c` for its parents (normalized outside the coordinates of the item). -/
def Task (β : Th) (c : Cond) (τ : Th × SideItem × (ℕ → Om1)) : Prop :=
  τ.1 ∈ S.Gset β ∧ τ.2.1 ∈ (S.hc (β.succ : WithTop Th) τ.1).t.side ∧
    NewSlots (c τ.1).t (S.hc β τ.1).t τ.2.1.d τ.2.1.par τ.2.2 ∧
    ∀ i ∉ τ.2.1.d, τ.2.2 i = Om1.zero

/-- The forbidden positions `E` of Lemma 4 for the codes `x` of a slot tuple at `γ` are decided
below `c` (pulled back along the reference `π`). -/
def Dec (β γ : Th) (π : NodeEquiv) (c : Cond) (s₀ : SideItem) (x : ℕ → PCode)
    (E : Set (Node × Om1)) : Prop :=
  E.Countable ∧ (∀ z ∈ E, S.η ≤ z.2) ∧
  ∀ hg : Sec6.RK.Good γ β (S.J β ∩ Dlt (γ : WithTop Th)) (S.I ∩ Dlt (γ : WithTop Th))
      (Sec6.cleanR s₀.F),
  ∀ hm : (c.restrict γ).map π.symm ∈ Cs γ,
  ∀ a : Sec4.KC, (∀ τ ∈ (a.restrict (Sec6.RK.freeN (S.I ∩ Dlt (γ : WithTop Th))
      (S.J β ∩ Dlt (γ : WithTop Th)) (Sec6.cleanR s₀.F))).trip, (τ.1.par, τ.2.2) ∉ E) →
  ∀ y : Sec4.PB γ (S.J β ∩ Dlt (γ : WithTop Th)),
    (Sec4.repB γ (S.J β ∩ Dlt (γ : WithTop Th))).c y ≤ ⟨_, hm⟩ →
    y ⊩ ((Sec6.RK.K hg).inK a ⊓ Sec4.inPa (Sec6.RK.K hg) (Sec6.cleanR s₀.F).dim
      (Sec6.RK.Mbox hg) a (Sec6.RK.xB γ (S.J β ∩ Dlt (γ : WithTop Th)) x))ᶜ

theorem Dec.mono {β γ : Th} {π : NodeEquiv} {c c' : Cond} {s₀ : SideItem} {x : ℕ → PCode}
    {E : Set (Node × Om1)} (h : S.Dec β γ π c s₀ x E) (hπ : Relab π) (hc : Cle S.α c' c)
    (hγα : (γ : WithTop Th) ≤ S.α) : S.Dec β γ π c' s₀ x E := by
  refine ⟨h.1, h.2.1, fun hg hm' a ha y hy => ?_⟩
  have hle : Cle (γ : WithTop Th) ((c'.restrict γ).map π.symm) ((c.restrict γ).map π.symm) :=
    (relab_cle hπ.symm).2 (cle_restrict hγα hc)
  exact h.2.2 hg hle.2.1 a ha y (le_trans hy hle.2.2)

theorem task_good {β : Th} (hβR : β.IsR) {c : Cond} {τ : Th × SideItem × (ℕ → Om1)}
    (hτ : S.Task β c τ) :
    Sec6.RK.Good τ.1 β (S.J β ∩ Dlt (τ.1 : WithTop Th)) (S.I ∩ Dlt (τ.1 : WithTop Th))
      (Sec6.cleanR τ.2.1.F) := by
  obtain ⟨⟨hγT, hβγ, hγα, hγM⟩, hs, -, -⟩ := hτ
  obtain ⟨-, hAll, hIn, -⟩ := S.item_facts hγT hβγ hγα hγM hs
  refine ⟨hβR, Th.coe_lt_coe.1 hβγ, fun n hn => ⟨Or.inr hn, Dlt_mono hβγ.le hn⟩,
    Set.inter_subset_right, DownClosed.inter (S.J_down β) (Dlt_downClosed _),
    Set.inter_subset_inter_left _ (S.I_subset_J β), fun n hn => ?_,
    Sec6.cleanR_ctbl hAll.2.2.2.2.1, Sec6.cleanR_words_fin hAll.2.2.2.2.2⟩
  have hnF := Sec6.cleanR_nodes τ.2.1.F hn
  have hnγ : n ∈ Dlt (τ.1 : WithTop Th) := hAll.2.2.2.1 hnF
  rcases hIn.2 hnF with hI | hD
  · exact Or.inl ⟨Or.inl hI, hnγ⟩
  · rcases mem_Dlt_succ' hD with h1 | h1
    · exact Or.inl ⟨Or.inr h1, hnγ⟩
    · exact Or.inr h1

theorem taskCodes_nodes {β : Th} {c : Cond} (hc : c ∈ Cs S.α) {τ : Th × SideItem × (ℕ → Om1)}
    (hτ : S.Task β c τ) (i : ℕ) :
    (taskCodes c τ i).nodes ⊆ S.J β ∩ Dlt (τ.1 : WithTop Th) := by
  obtain ⟨⟨hγT, hβγ, hγα, hγM⟩, hs, -, -⟩ := hτ
  obtain ⟨-, -, -, hparI⟩ := S.item_facts hγT hβγ hγα hγM hs
  unfold taskCodes
  split_ifs
  · exact S.tuple_nodes hγT hγα hc hparI τ.2.2 i
  · intro n hn
    simp [PCode.nodes, Layers.PtCode.empty_words] at hn

/-- Slot tuples stay tasks, with the same codes, below. -/
theorem task_mono {β : Th} {c c' : Cond} (hc : c ∈ Cs S.α) (hcc : Cle S.α c' c)
    {τ : Th × SideItem × (ℕ → Om1)} (hτ : S.Task β c τ) :
    S.Task β c' τ ∧ taskCodes c' τ = taskCodes c τ := by
  obtain ⟨hγ, hs, hN, hz⟩ := hτ
  have hγT : τ.1.IsT := hγ.1
  have hγα : (τ.1 : WithTop Th) < S.α := hγ.2.2.1
  have hext := Layers.T.ext_of_cle hγT hγα hcc
  have hsm := (Layers.tLegalFacts hγT (hc.2.2 τ.1 hγα)).small
  have hstem : ∀ i ∈ τ.2.1.d, (c' τ.1).t.stem (τ.2.1.par i) (τ.2.2 i) =
      (c τ.1).t.stem (τ.2.1.par i) (τ.2.2 i) := fun i hi => by
    have := hsm.2.2.1 _ _ (hN.1 i hi).2.2
    exact hext.stem _ this.1 _ this.2
  refine ⟨⟨hγ, hs, ⟨fun i hi => ⟨(hN.1 i hi).1, lt_of_lt_of_le (hN.1 i hi).2.1 hext.height,
    by rw [hstem i hi]; exact (hN.1 i hi).2.2⟩, hN.2⟩, hz⟩, funext fun i => ?_⟩
  unfold taskCodes tupleCodes
  split_ifs with hi
  · rw [hstem i hi]
  · rfl

theorem tasks_countable {β : Th} {c : Cond} (hc : c ∈ Cs S.α) :
    {τ | S.Task β c τ}.Countable := by
  have hitems : S.M.items.Countable := S.M.countable.preimage fun _ _ h => Obj.item.inj h
  have hΞ : ∀ (γ : Th) (s : SideItem), {ξs : ℕ → Om1 | (∀ i ∈ s.d, ξs i < (c γ).t.height) ∧
      ∀ i ∉ s.d, ξs i = Om1.zero}.Countable := by
    intro γ s
    haveI : Countable ↥(Set.Iio (c γ).t.height) := (Om1.countable_Iio _).to_subtype
    refine (Set.countable_range (fun f : (↥s.d → ↥(Set.Iio (c γ).t.height)) =>
      fun i => if h : i ∈ s.d then (f ⟨i, h⟩).1 else Om1.zero)).mono ?_
    rintro ξs ⟨h1, h2⟩
    refine ⟨fun i => ⟨ξs i.1, h1 i.1 i.2⟩, funext fun i => ?_⟩
    by_cases hi : i ∈ s.d
    · simp [hi]
    · simp [hi, h2 i hi]
  refine ((S.Gset_countable β).biUnion fun γ _ => hitems.biUnion fun s _ =>
    ((hΞ γ s).image fun ξs => (γ, s, ξs))).mono ?_
  rintro τ ⟨hγ, hs, hN, hz⟩
  obtain ⟨hγT, hβγ, hγα, hγM⟩ := hγ
  obtain ⟨hsM, -, -, -⟩ := S.item_facts hγT hβγ hγα hγM hs
  refine Set.mem_biUnion ⟨hγT, hβγ, hγα, hγM⟩ (Set.mem_biUnion hsM ⟨τ.2.2, ⟨fun i hi =>
    (hN.1 i hi).2.1, hz⟩, rfl⟩)

/-- One step: the forbidden positions of all slot tuples of `c` are decided below `c`. -/
theorem step_tasks (hQG : qGamS ∈ 𝒬) {β : Th} (hβR : β.IsR) (hβ : S.IsCut β)
    (πs : Th → NodeEquiv) {q₁ : Cond} (hq₁ : Cle S.α q₁ (S.hc β))
    (hrefs : ∀ γ ∈ S.Gset β, S.RefOK β γ q₁ (πs γ)) {c : Cond} (hc : Cle S.α c q₁) :
    ∃ c', Cle S.α c' c ∧ ∀ τ, S.Task β c τ →
      ∃ E, S.Dec β τ.1 (πs τ.1) c' τ.2.1 (taskCodes c τ) E := by
  have hcm : c ∈ Cs S.α := hc.fst
  haveI : Nonempty (Th × SideItem × (ℕ → Om1)) :=
    ⟨(Th.zero, ⟨∅, fun _ => Node.cohen (Classical.arbitrary Dl), ColorCode.tree ∅ ∅⟩,
      fun _ => Om1.zero)⟩
  obtain ⟨e, he⟩ := Set.countable_iff_exists_subset_range.1 (S.tasks_countable (β := β) hcm)
  obtain ⟨c', hc', hall⟩ := countably_closed_meet (countablyClosed_C S.α) ⟨c, hcm⟩
    (fun n => {c'' : C S.α | S.Task β c (e n) →
      ∃ E, S.Dec β (e n).1 (πs (e n).1) c''.val (e n).2.1 (taskCodes c (e n)) E})
    (fun n c₁ hc₁ => by
      by_cases hτ : S.Task β c (e n)
      · have hc₁c : Cle S.α c₁.val c := cle_of_le' hc₁
        have hc₁q : Cle S.α c₁.val q₁ := CLe.trans hc₁c hc
        obtain ⟨hτ₁, hcodes⟩ := S.task_mono hcm hc₁c hτ
        obtain ⟨hγ, hs, hN, -⟩ := hτ₁
        have hγα : ((e n).1 : WithTop Th) < S.α := hγ.2.2.1
        have href := (hrefs _ hγ).mono S hc₁q hγα.le
        have hm : (c₁.val.restrict (e n).1).map (πs (e n).1).symm ∈ Cs (e n).1 :=
          (relab_mem href.1.symm).2 href.2.2.fst
        have hg := S.task_good hβR hτ
        have hS2 : (Sec4.LS (e n).1).ICCC := fun A => lemma2_ccc (((e n).1 : Th) : WithTop Th) A
        obtain ⟨q', hq', E, hEc, hEη, hE⟩ := Sec6.RK.lemma4R hg hS2 S.η (taskCodes c (e n))
          ⟨_, hm⟩ (S.hav_task hQG hβ hγ (CLe.trans hc₁q hq₁) href hs hN hg hm
            (taskCodes c (e n)) (fun i hi => by
              rw [← hcodes]
              simp only [taskCodes, if_pos hi])
            (S.taskCodes_nodes hcm hτ))
        -- push the decision forward and splice it in
        have hq'π : Cle ((e n).1 : WithTop Th) (q'.val.map (πs (e n).1))
            (c₁.val.restrict (e n).1) := by
          have := (relab_cle href.1).2 (cle_of_le' hq')
          rwa [Cond.map_map_symm] at this
        have hq'res : Cle ((e n).1 : WithTop Th) (q'.val.map (πs (e n).1))
            (Cond.res c₁.val (e n).1) := by
          rw [Cond.res_coe]; exact hq'π
        refine ⟨⟨Cond.spliceW (q'.val.map (πs (e n).1)) c₁.val (e n).1,
          (Cle_spliceW c₁.mem hγα.le hq'res).fst⟩, (Cle_spliceW c₁.mem hγα.le hq'res).2.2,
          fun _ => ⟨E, hEc, hEη, fun hg' hm' a ha y hy => ?_⟩⟩
        have hres : (Cond.spliceW (q'.val.map (πs (e n).1)) c₁.val (e n).1).restrict (e n).1 =
            q'.val.map (πs (e n).1) := by
          rw [← Cond.res_coe]
          exact res_spliceW hq'π.fst
        have hy' : (Sec4.repB (e n).1 (S.J β ∩ Dlt ((e n).1 : WithTop Th))).c y ≤ q' := by
          refine le_trans hy (le_of_eq ?_)
          apply CT.ext_val
          show ((Cond.spliceW (q'.val.map (πs (e n).1)) c₁.val (e n).1).restrict (e n).1).map
            (πs (e n).1).symm = q'.val
          rw [hres, Cond.map_symm_map]
        exact hE a ha y hy'
      · exact ⟨c₁, le_rfl, fun h => (hτ h).elim⟩)
    (fun n c₁ c₂ hc₂ hD hτ => by
      obtain ⟨E, hE⟩ := hD hτ
      exact ⟨E, hE.mono S (hrefs _ hτ.1).1 (cle_of_le' hc₂) hτ.1.2.2.1.le⟩)
  refine ⟨c'.val, cle_of_le' hc', fun τ hτ => ?_⟩
  obtain ⟨n, rfl⟩ := he hτ
  exact hall n hτ

/-- **All slot tuples at once**: an `ω`-sequence of strengthenings, each deciding the forbidden
positions of the slot tuples of the previous condition; the slot tuples of the layerwise union
already occur in some member of the sequence. -/
theorem tasks_all (hQG : qGamS ∈ 𝒬) {β : Th} (hβR : β.IsR) (hβ : S.IsCut β)
    (πs : Th → NodeEquiv) {q₁ : Cond} (hq₁ : Cle S.α q₁ (S.hc β))
    (hrefs : ∀ γ ∈ S.Gset β, S.RefOK β γ q₁ (πs γ)) :
    ∃ qω, Cle S.α qω q₁ ∧ ∀ τ, S.Task β qω τ →
      ∃ E, S.Dec β τ.1 (πs τ.1) qω τ.2.1 (taskCodes qω τ) E := by
  have hq₁m : q₁ ∈ Cs S.α := hq₁.fst
  have hnext : ∀ c : {c : Cond // Cle S.α c q₁}, ∃ c' : {c : Cond // Cle S.α c q₁},
      Cle S.α c'.val c.val ∧ ∀ τ, S.Task β c.val τ →
        ∃ E, S.Dec β τ.1 (πs τ.1) c'.val τ.2.1 (taskCodes c.val τ) E := by
    intro c
    obtain ⟨c', hc', h⟩ := S.step_tasks hQG hβR hβ πs hq₁ hrefs c.2
    exact ⟨⟨c', CLe.trans hc' c.2⟩, hc', h⟩
  choose nx hnx1 hnx2 using hnext
  let s0 : {c : Cond // Cle S.α c q₁} := ⟨q₁, cle_refl hq₁m⟩
  let g : ℕ → Cond := fun n => (nx^[n] s0).val
  have hgs : ∀ n, g (n + 1) = (nx (nx^[n] s0)).val := fun n => by
    show (nx^[n + 1] s0).val = _
    rw [Function.iterate_succ_apply']
  have hgm : ∀ n, g n ∈ Cs S.α := fun n => (nx^[n] s0).2.fst
  have hgd : ∀ n, Cle S.α (g (n + 1)) (g n) := fun n => by rw [hgs]; exact hnx1 _
  have hchain : ∀ n m, n ≤ m → Cle S.α (g m) (g n) := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact cle_refl (hgm n)
    | succ m _ ih => exact CLe.trans (hgd m) ih
  obtain ⟨hωm, hωle⟩ := seqInf_cle hgm hgd
  refine ⟨Cond.seqInf g, hωle 0, fun τ hτ => ?_⟩
  obtain ⟨hγ, hs, hN, hz⟩ := hτ
  have hγT : τ.1.IsT := hγ.1
  have hγα : (τ.1 : WithTop Th) < S.α := hγ.2.2.1
  -- each slot of the tuple is filled in some member of the sequence
  have hex : ∀ i ∈ τ.2.1.d, ∃ n, (g n τ.1).t.stem (τ.2.1.par i) (τ.2.2 i) ≠ none := by
    intro i hi
    have h1 := (hN.1 i hi).2.2
    by_contra hcon
    push Not at hcon
    apply h1
    unfold Cond.seqInf
    split_ifs with hall
    · rfl
    · show (TData.seqInf fun k => (g k τ.1).t).stem _ _ = none
      simp only [TData.seqInf]
      rw [dif_neg]
      push Not
      exact hcon
  choose nf hnf using hex
  let N : ℕ := τ.2.1.d.attach.sup fun i => nf i.1 i.2
  have hNi : ∀ i (hi : i ∈ τ.2.1.d), nf i hi ≤ N := fun i hi =>
    Finset.le_sup (f := fun i : τ.2.1.d => nf i.1 i.2) (Finset.mem_attach _ ⟨i, hi⟩)
  have hgNτ : S.Task β (g N) τ := by
    refine ⟨hγ, hs, ⟨fun i hi => ?_, hN.2⟩, hz⟩
    have hne := hnf i hi
    have hext := Layers.T.ext_of_cle hγT hγα (hchain (nf i hi) N (hNi i hi))
    have hsm := (Layers.tLegalFacts hγT ((hgm (nf i hi)).2.2 τ.1 hγα)).small
    have h2 := hsm.2.2.1 _ _ hne
    have hst : (g N τ.1).t.stem (τ.2.1.par i) (τ.2.2 i) =
        (g (nf i hi) τ.1).t.stem (τ.2.1.par i) (τ.2.2 i) := hext.stem _ h2.1 _ h2.2
    exact ⟨(hN.1 i hi).1, lt_of_lt_of_le h2.2 hext.height, by rw [hst]; exact hne⟩
  obtain ⟨E, hE⟩ := hnx2 (nx^[N] s0) τ hgNτ
  have hcodes := (S.task_mono (hgm N) (hωle N) hgNτ).2
  refine ⟨E, ?_⟩
  rw [hcodes]
  have hle : Cle S.α (Cond.seqInf g) (nx (nx^[N] s0)).val := by
    have := hωle (N + 1)
    rwa [hgs] at this
  exact hE.mono S (hrefs τ.1 hγ).1 hle hγα.le

end Setting

/-! ## Auxiliary facts for the assembly -/

/-- The nodes of a code of `M` lie in `M`. -/
theorem node_mem_of_code' {𝒬 : Set QFam} (M : CModel 𝒬) {F : CCode} (hF : F ∈ M.codes)
    (hFc : F.Ctbl) (hFw : ∀ w ∈ F.words, w.Fin) {n : Node} (hn : n ∈ F.nodes) : n ∈ M.nod := by
  obtain ⟨w, hw, hnw⟩ := Set.mem_iUnion₂.1 hn
  have hco : (ccodeObjs F).Countable :=
    ((Sec6.ccode_words_countable hFc).image _).union (by
      cases F with
      | tree => exact Set.countable_empty
      | dop => exact Set.countable_singleton _
      | sec F' e y => exact (Set.countable_range _).insert _)
  have hwM : Obj.word w ∈ M.carrier :=
    M.mem_of_sk (f := skSyntax) (mem_allSk_basic (by simp [basicSk])) (xs := [Obj.ccode F])
      (M.mem1 hF) (by simp only [skSyntax]; exact ctblPart_countable _)
      (by simp only [skSyntax, ctblPart_eq hco]; exact Or.inl ⟨w, hw, rfl⟩)
  have hwc : (wordObjs w).Countable := by
    refine ((Sec6.word_supp_finite (hFw w hw)).countable.image _).union ?_
    refine ((hFw w hw).2.countable.biUnion fun rn _ =>
      ((w.fin rn.1 rn.2 : Set Om1).toFinite.countable.image Obj.om)).mono ?_
    rintro o ⟨r, k, ζ, hζ, rfl⟩
    refine Set.mem_iUnion₂.2 ⟨(r, k), ?_, ζ, hζ, rfl⟩
    exact Finset.ne_empty_of_mem hζ
  exact M.mem_of_sk (f := skSyntax) (mem_allSk_basic (by simp [basicSk])) (xs := [Obj.word w])
    (M.mem1 hwM) (by simp only [skSyntax]; exact ctblPart_countable _)
    (by simp only [skSyntax, ctblPart_eq hwc]; exact Or.inl ⟨n, hnw, rfl⟩)

theorem isRNode_of_mem_D {β : Th} (hβR : β.IsR) {r : Node} (hr : r ∈ D β) : r.IsRNode := by
  obtain ⟨_, _, _, _, rfl, -⟩ := Layers.mem_D_R hβR hr
  trivial

theorem sideItem_map_eq_self {π : NodeEquiv} {s : SideItem}
    (hpar : ∀ i, π.toEquiv (s.par i) = s.par i) (hF : ∀ n ∈ s.F.nodes, π.toEquiv n = n) :
    s.map π = s :=
  SideItem.ext' rfl (funext fun i => hpar i) (CCode.map_eq_self (π := π) hF)

/-- Removing the never-legal words commutes with the action on the colors read at fixed points. -/
theorem memF_cleanR_map {γ : Th} {π : NodeEquiv} (hπ : Relab π) (F : CCode) {x : ℕ → PCode}
    (hx : ∀ i, (x i).map π = x i) :
    (memF wordAtom ((Sec6.cleanR F).map π) (fun i => codeBits (x i)) : BForm (PG spec γ)).val =
      (memF wordAtom (F.map π) (fun i => codeBits (x i))).val := by
  have c : Ctx spec (cliqueVal spec) π (γ : WithTop Th) (γ : WithTop Th) := hπ.ctx le_top le_top
  have hb : (fun i => mapBits c.ptMap (codeBits (x i) : Bits (PG spec γ))) =
      fun i => codeBits (x i) := funext fun i => by rw [c.codeBits_map, hx i]
  have h1 := c.roMap_memF (Sec6.cleanR F) (fun i => codeBits (x i))
  have h2 := c.roMap_memF F (fun i => codeBits (x i))
  rw [hb] at h1 h2
  rw [← h1, ← h2, Sec6.val_memF_cleanR]

namespace Setting

variable {𝒬 : Set QFam} (S : Setting 𝒬)

/-- A node `σ n` of a condition extending `σ h` at the `R` layer `β` is a reference for `n`: it
copies `h` below `η` and the old brothers of `n` from `η` on. -/
theorem ref_of_ext {β : Th} (hβR : β.IsR) (hβα : (β : WithTop Th) < S.α) (hβM : β ∈ S.M.lay)
    {p : Cond} {σ : NodeEquiv} (hσ : Relab σ)
    (hσJ : ∀ m ∈ S.J β ∩ Dlt (β.succ : WithTop Th), σ.toEquiv m = m)
    (hext : Layers.RExt (p β).r ((S.h β).r.map σ)) {n : Node} (hn : n ∈ S.New β) :
    σ.toEquiv n ∈ (p β).r.nodes ∧
      (∀ ξ < S.η, (p β).r.str (σ.toEquiv n) ξ = (S.h β).r.str n ξ) ∧
      ∀ o ∈ S.M.nod, o ∈ S.I → o ∈ D β → o.par = n.par →
        ∀ ξ, S.η ≤ ξ → ξ < (p β).r.height → (p β).r.str (σ.toEquiv n) ξ = (p β).r.str o ξ := by
  obtain ⟨hhn, hhh, -⟩ := S.h_R hβR hβα hβM
  have hnY : σ.toEquiv n ∈ ((S.h β).r.map σ).nodes :=
    ⟨n, by rw [hhn]; exact ⟨hn.1, hn.2.1⟩, rfl⟩
  have hYh : ((S.h β).r.map σ).height = S.η := by rw [RData.map_height, hhh]
  refine ⟨hext.nodes hnY, fun ξ hξ => ?_, fun o hoM hoI hoD hpar ξ hξ hξ' => ?_⟩
  · rw [hext.str _ hnY ξ (by rw [hYh]; exact hξ), RData.map_str, Equiv.symm_apply_apply]
  · have hσo : σ.toEquiv o = o := hσJ o ⟨S.I_subset_J β hoI, D_subset_Dlt_succ β hoD⟩
    have hoY : o ∈ ((S.h β).r.map σ).nodes := ⟨o, by rw [hhn]; exact ⟨hoM, hoD⟩, hσo⟩
    have hparn : n.par ∈ S.J β ∩ Dlt (β.succ : WithTop Th) := by
      have h1 : n.par ∈ Dlt (β : WithTop Th) :=
        ⟨Th.pred β, Th.coe_lt_coe.2 (Layers.ThL.pred_lt hβR), Layers.par_mem_D hβR hn.2.1⟩
      exact ⟨Or.inr h1, Dlt_mono (Th.coe_le_coe.2 (Th.lt_succ β).le) h1⟩
    have hpar' : (σ.toEquiv n).par = o.par := by
      rw [hσ.shape.par n, hσJ _ hparn, hpar]
    exact hext.same _ hnY o hoY hpar' ξ (by rw [hYh]; exact hξ) hξ'

/-- **§5.5 at a later `T` layer `γ`**: below the merged condition, a slot tuple of a new item
avoids the moved color.  After completing `ρ h^{β+1}` to a realization `v h|γ` (Lemma 6 for the
shorter environment), everything is pulled back along the reference `π_γ`, and `OCA.Sec6.transferR`
applies: the new retention sets `A_{v r} = A_{ρ r}` are contained in the references `A_{π_γ r}` and
avoid the forbidden positions of Lemma 4. -/
theorem rule_new (hS : S.Shorter) (hQA : qAntiS ∈ 𝒬) {β : Th} (hβR : β.IsR)
    (hβ : S.IsCut β) (hβα : (β : WithTop Th) < S.α) {qω r : Cond} (hrω : Cle S.α r qω)
    (πs : Th → NodeEquiv) (hrefs : ∀ γ ∈ S.Gset β, S.RefOK β γ qω (πs γ)) {ρ : NodeEquiv}
    (hρ : Relab ρ) (hρJ : Fixes ρ (S.J β)) (E : Set (Node × Om1))
    (hdec : ∀ τ, S.Task β qω τ → ∃ Eτ ⊆ E, S.Dec β τ.1 (πs τ.1) qω τ.2.1 (taskCodes qω τ) Eτ)
    (hsubr : ∀ n ∈ S.New β, ∀ γ ∈ S.Gset β, (πs γ).toEquiv n ∈ (r β).r.nodes ∧
      ∀ ζ < (r β).r.height, (r β).r.str (ρ.toEquiv n) ζ = true →
        (r β).r.str ((πs γ).toEquiv n) ζ = true)
    (hρn : ∀ n ∈ S.New β, ρ.toEquiv n ∈ (r β).r.nodes)
    (hEr : ∀ n ∈ S.New β, ¬ S.OldBro β n → ∀ ξ, (n.par, ξ) ∈ E →
      ξ < (r β).r.height ∧ (r β).r.str (ρ.toEquiv n) ξ = false)
    {γ : Th} {s₀ : SideItem} {ξs : ℕ → Om1} (hτ : S.Task β qω (γ, s₀, ξs)) {c : Cond}
    (hcr : Cle γ c (r.restrict γ))
    (hcu : Cle γ c (((S.hc (β.succ : WithTop Th)).map ρ).restrict γ)) :
    c ∈ forcedOne spec γ (memF wordAtom (s₀.F.map ρ)
      (fun i => codeBits (taskCodes qω (γ, s₀, ξs) i))).valᶜ := by
  have hγ : γ ∈ S.Gset β := hτ.1
  obtain ⟨hγT, hβγ, hγα, hγM⟩ := hγ
  have hγcut : S.IsCut γ := ⟨hγα.le, hγM⟩
  have hβγ' : β < γ := Th.coe_lt_coe.1 hβγ
  have hs₀ : s₀ ∈ (S.hc (β.succ : WithTop Th) γ).t.side := hτ.2.1
  obtain ⟨hItem, hAll, hIn, hparI⟩ := S.item_facts hγT hβγ hγα hγM hs₀
  have hFM : s₀.F ∈ S.M.codes := S.item_objs_mem hItem (Or.inl (Or.inl (Or.inr rfl)))
  have hg := S.task_good hβR hτ
  set π := πs γ with hπdef
  have hπ := hrefs γ ⟨hγT, hβγ, hγα, hγM⟩
  set x := taskCodes qω (γ, s₀, ξs) with hxdef
  have hqωm : qω ∈ Cs S.α := (CLe.trans hrω (cle_refl hrω.2.1)).2.1
  have hx : ∀ i, (x i).nodes ⊆ S.J β ∩ Dlt (γ : WithTop Th) := S.taskCodes_nodes hqωm hτ
  obtain ⟨Eτ, hEτE, hDec⟩ := hdec (γ, s₀, ξs) hτ
  have hcm : c ∈ Cs γ := hcr.fst
  refine forcedOne_of_dense hcm fun c₁ hc₁ => ?_
  have hc₁' : Cle γ c₁ c := hc₁
  -- the second completion: `v h|γ` realized, `v = ρ` on `J_{β+1} ∩ D_{<γ}`
  obtain ⟨-, hfwd⟩ := hS γ hγcut hγα
  have hβ1γ : (β.succ : WithTop Th) ≤ γ := Th.succ_le_of_coe_lt hβγ
  have hres1 : Cle γ c₁ (((S.restrict γ hγcut).hc (β.succ : WithTop Th)).map ρ) := by
    rw [show (β.succ : WithTop Th) = min (β.succ : WithTop Th) γ from (min_eq_left hβ1γ).symm,
      S.restrict_hc, Cond.res_coe, Cond.restrict_map]
    exact CLe.trans hc₁' hcu
  have hρI' : Fixes ρ (S.restrict γ hγcut).I := fun n hn => hρJ n (Or.inl hn.1)
  obtain ⟨v, hv, -, hag, c₂, hc₂, hc₂v⟩ := hfwd (β.succ : WithTop Th)
    ⟨hβ1γ, (S.succ_cut hβ hβα).2⟩ hβ1γ ρ hρ hρI' c₁ hres1
  have hctop : (S.restrict γ hγcut).hc γ = S.h.restrict γ := by
    have := (S.restrict γ hγcut).hc_top
    rw [S.restrict_h, Cond.res_coe] at this
    exact this
  rw [hctop] at hc₂v
  refine ⟨c₂, hc₂, ?_⟩
  -- `v` agrees with `ρ` on the relevant nodes
  have hvag : ∀ n ∈ S.J (β.succ : WithTop Th) ∩ Dlt (γ : WithTop Th), v.toEquiv n = ρ.toEquiv n := by
    rintro n ⟨hnJ, hnγ⟩
    refine hag n ?_
    rcases hnJ with hI | hD
    · exact Or.inl ⟨hI, hnγ⟩
    · exact Or.inr hD
  have hJsub : S.J β ∩ Dlt (γ : WithTop Th) ⊆ S.J (β.succ : WithTop Th) ∩ Dlt (γ : WithTop Th) :=
    Set.inter_subset_inter_left _ (S.J_mono (Th.coe_le_coe.2 (Th.lt_succ β).le))
  have hvJ : ∀ n ∈ S.J β ∩ Dlt (γ : WithTop Th), v.toEquiv n = n := fun n hn => by
    rw [hvag n (hJsub hn), hρJ n hn.1]
  -- pulled back along `π`
  have hc₂q : Cle γ c₂ (qω.restrict γ) :=
    CLe.trans (CLe.trans (CLe.trans hc₂ hc₁') hcr) (cle_restrict hγα.le hrω)
  have hc₂'m : c₂.map π.symm ∈ Cs γ := (relab_mem hπ.1.symm).2 hc₂.fst
  have hc₂'h : Cle γ (c₂.map π.symm) (S.h.restrict γ) := by
    have := (relab_cle hπ.1.symm).2 (CLe.trans hc₂q hπ.2.2)
    rwa [Cond.map_symm_map] at this
  have hc₂'ω : Cle γ (c₂.map π.symm) ((qω.restrict γ).map π.symm) :=
    (relab_cle hπ.1.symm).2 hc₂q
  set π' := v.trans π.symm with hπ'def
  have hπ' : Relab π' := relab_trans hv hπ.1.symm
  have hπsJ : ∀ n ∈ S.J β ∩ Dlt (γ : WithTop Th), π.symm.toEquiv n = n := fun n hn => by
    show π.toEquiv.symm n = n
    rw [Equiv.symm_apply_eq, hπ.2.1 n hn]
  have hπ'J : ∀ n ∈ S.J β ∩ Dlt (γ : WithTop Th), π'.toEquiv n = n := fun n hn => by
    show π.symm.toEquiv (v.toEquiv n) = n
    rw [hvJ n hn, hπsJ n hn]
  -- the witnesses of the second kind
  have hg2 : Sec6.Good2 γ (S.J β ∩ Dlt (γ : WithTop Th)) (Sec6.cleanR s₀.F) := by
    have h1 := Sec6.RK.hJL hg
    have h2 := Sec6.RK.hJLd hg
    rw [Set.image_id] at h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨𝒜, g, hhg, hV⟩ := S.anti_witness_lev hQA hγM hγα.le (S.J_inter_mem hβ hγcut) hFM hg2
  have hVc := fun σ => (hV σ).mono (CLe.trans hc₂'h hhg)
  have hc₂'g : Cle γ (c₂.map π.symm) (g.map π') := by
    have h1 : Cle γ (c₂.map π.symm) (((S.h.restrict γ).map v).map π.symm) :=
      (relab_cle hπ.1.symm).2 hc₂v
    rw [Cond.map_map] at h1
    exact CLe.trans h1 ((relab_cle hπ').2 hhg)
  have hV'c := fun σ => ((hV σ).map hπ').mono hc₂'g
  -- the new nodes of the code
  have hnw : ∀ r' ∈ Sec6.RK.nw (S.J β ∩ Dlt (γ : WithTop Th)) (Sec6.cleanR s₀.F),
      r' ∈ S.New β := by
    intro r' hr'
    have hD := Sec6.RK.nw_D hg hr'
    refine ⟨node_mem_of_code' S.M hFM hAll.2.2.2.2.1 hAll.2.2.2.2.2 (Sec6.cleanR_nodes _ hr'.1),
      hD, fun hI => hr'.2 ⟨S.I_subset_J β hI, ⟨β, hβγ, hD⟩⟩⟩
  have hβγ'' : (β : WithTop Th) < γ := hβγ
  have hrres : (r.restrict γ) β = r β := L2.Cond.restrict_lt' r hβγ'
  have hπrD : ∀ n ∈ S.New β, π.toEquiv n ∈ D β := fun n hn =>
    (hπ.1.mem_D_iff (WithTop.coe_lt_top β) n).2 hn.2.1
  have hρrD : ∀ n ∈ S.New β, ρ.toEquiv n ∈ D β := fun n hn =>
    (hρ.mem_D_iff (WithTop.coe_lt_top β) n).2 hn.2.1
  have hparJ : ∀ n ∈ S.New β, n.par ∈ S.J β ∩ Dlt (γ : WithTop Th) := fun n hn => by
    have h1 : n.par ∈ Dlt (β : WithTop Th) :=
      ⟨Th.pred β, Th.coe_lt_coe.2 (Layers.ThL.pred_lt hβR), Layers.par_mem_D hβR hn.2.1⟩
    exact ⟨Or.inr h1, Dlt_mono hβγ.le h1⟩
  have hρvn : ∀ n ∈ S.New β, v.toEquiv n = ρ.toEquiv n := fun n hn =>
    hvag n ⟨Or.inr (D_subset_Dlt_succ β hn.2.1), ⟨β, hβγ, hn.2.1⟩⟩
  have hc₂r : Cle γ c₂ (r.restrict γ) := CLe.trans (CLe.trans hc₂ hc₁') hcr
  -- pulling back statements about the names `A_r`
  have hcmap : (hπ.1.symm.cmap (le_top : (γ : WithTop Th) ≤ ⊤)) ⟨c₂, hc₂.fst⟩ =
      ⟨c₂.map π.symm, hc₂'m⟩ := CT.ext_val rfl
  have hsub : ∀ r' ∈ Sec6.RK.nw (S.J β ∩ Dlt (γ : WithTop Th)) (Sec6.cleanR s₀.F), ∀ ξ,
      (⟨c₂.map π.symm, hc₂'m⟩ : C γ) ⊩
        (AName (γ : WithTop Th) (π'.toEquiv r') ξ ⇨ AName (γ : WithTop Th) r' ξ) := by
    intro r' hr' ξ
    have hn := hnw r' hr'
    have h1 := forces_AName_imp_of_str (α := (γ : WithTop Th)) hβR hβγ (p := r.restrict γ)
      hc₂r hc₂.fst (n := ρ.toEquiv r') (n' := π.toEquiv r')
      (layer_of_mem_D (hρrD r' hn)) (layer_of_mem_D (hπrD r' hn))
      (by rw [hrres]; exact hρn r' hn) (by rw [hrres]; exact (hsubr r' hn γ ⟨hγT, hβγ, hγα, hγM⟩).1)
      (by rw [hρ.shape.par, hπ.1.shape.par, hρJ _ (hparJ r' hn).1, hπ.2.1 _ (hparJ r' hn)])
      (by rw [hrres]; exact (hsubr r' hn γ ⟨hγT, hβγ, hγα, hγM⟩).2) ξ
    have h2 := (forces_roMap_apply (hπ.1.symm.cmap (le_top : (γ : WithTop Th) ≤ ⊤)) _
      ⟨c₂, hc₂.fst⟩).2 h1
    rw [hcmap, Sec6.roMap_himp, Sec6.roMap_AName, Sec6.roMap_AName] at h2
    have he1 : π.symm.toEquiv (ρ.toEquiv r') = π'.toEquiv r' := by
      show π.symm.toEquiv (ρ.toEquiv r') = π.symm.toEquiv (v.toEquiv r')
      rw [hρvn r' hn]
    have he2 : π.symm.toEquiv (π.toEquiv r') = r' := by
      show π.toEquiv.symm (π.toEquiv r') = r'
      exact Equiv.symm_apply_apply _ _
    rw [he1, he2] at h2
    exact h2
  have hfreeE : ∀ r' ∈ Sec6.RK.freeN (S.I ∩ Dlt (γ : WithTop Th)) (S.J β ∩ Dlt (γ : WithTop Th))
      (Sec6.cleanR s₀.F), ∀ ξ, (r'.par, ξ) ∈ E →
      (⟨c₂.map π.symm, hc₂'m⟩ : C γ) ⊩ (AName (γ : WithTop Th) (π'.toEquiv r') ξ)ᶜ := by
    intro r' hr' ξ hξ
    have hn := hnw r' hr'.1
    have hnO : ¬ S.OldBro β r' := fun ⟨o, hoM, hoI, hoD, hpar⟩ =>
      hr'.2 ⟨o, ⟨hoI, ⟨β, hβγ, hoD⟩⟩, isRNode_of_mem_D hβR hoD, hpar,
        by rw [layer_of_mem_D hoD, layer_of_mem_D hn.2.1]⟩
    obtain ⟨hξH, hfalse⟩ := hEr r' hn hnO ξ hξ
    have h1 := forces_AName_compl_of_str (α := (γ : WithTop Th)) hβR hβγ (p := r.restrict γ)
      hc₂r hc₂.fst (n := ρ.toEquiv r') (layer_of_mem_D (hρrD r' hn))
      (by rw [hrres]; exact hρn r' hn) (by rw [hrres]; exact hξH) (by rw [hrres]; exact hfalse)
    have h2 := (forces_roMap_apply (hπ.1.symm.cmap (le_top : (γ : WithTop Th) ≤ ⊤)) _
      ⟨c₂, hc₂.fst⟩).2 h1
    rw [hcmap, roMap_compl, Sec6.roMap_AName] at h2
    have he1 : π.symm.toEquiv (ρ.toEquiv r') = π'.toEquiv r' := by
      show π.symm.toEquiv (ρ.toEquiv r') = π.symm.toEquiv (v.toEquiv r')
      rw [hρvn r' hn]
    rw [he1] at h2
    exact h2
  -- Lemma 4 for this slot tuple
  have hE4 : ∀ a : Sec4.KC, (∀ τ' ∈ (a.restrict (Sec6.RK.freeN (S.I ∩ Dlt (γ : WithTop Th))
      (S.J β ∩ Dlt (γ : WithTop Th)) (Sec6.cleanR s₀.F))).trip, (τ'.1.par, τ'.2.2) ∉ E) →
      ∀ y : Sec4.PB γ (S.J β ∩ Dlt (γ : WithTop Th)),
        (Sec4.repB γ (S.J β ∩ Dlt (γ : WithTop Th))).c y ≤ ⟨c₂.map π.symm, hc₂'m⟩ →
        y ⊩ ((Sec6.RK.K hg).inK a ⊓ Sec4.inPa (Sec6.RK.K hg) (Sec6.cleanR s₀.F).dim
          (Sec6.RK.Mbox hg) a (Sec6.RK.xB γ (S.J β ∩ Dlt (γ : WithTop Th)) x))ᶜ := by
    intro a ha y hy
    exact hDec.2.2 hg hc₂'ω.2.1 a (fun τ' hτ' hτ'E => ha τ' hτ' (hEτE hτ'E)) y
      (le_trans hy hc₂'ω.2.2)
  have hT := Sec6.transferR hg hx hπ' hπ'J hc₂'m hVc hV'c hE4 hsub hfreeE
  -- push forward along `π`
  have hT2 := (PRelab.forcedOne_memF_compl_iff (γ := γ) hπ.1 le_top
    ((Sec6.cleanR s₀.F).map π') x (c₂.map π.symm)).2 hT
  rw [Cond.map_map_symm, CCode.map_map] at hT2
  have hxπ : (fun i => codeBits ((x i).map π) : ℕ → Bits (PG spec γ)) = fun i => codeBits (x i) :=
    funext fun i => by rw [PCode.map_eq_self (π := π) fun n hn => hπ.2.1 n (hx i hn)]
  rw [hxπ] at hT2
  have hcodemap : (Sec6.cleanR s₀.F).map (π'.trans π) = (Sec6.cleanR s₀.F).map ρ := by
    refine CCode.map_congr (π'.trans π) ρ fun n hn => ?_
    have hnF := Sec6.cleanR_nodes _ hn
    show π.toEquiv (π.symm.toEquiv (v.toEquiv n)) = ρ.toEquiv n
    rw [show π.toEquiv (π.symm.toEquiv (v.toEquiv n)) = v.toEquiv n from
      Equiv.apply_symm_apply _ _]
    exact hvag n ⟨hIn.2 hnF, hAll.2.2.2.1 hnF⟩
  rw [hcodemap] at hT2
  have hxρ : ∀ i, (x i).map ρ = x i := fun i =>
    PCode.map_eq_self (π := ρ) fun n hn => hρJ n (hx i hn).1
  rw [show (memF wordAtom ((Sec6.cleanR s₀.F).map ρ) (fun i => codeBits (x i)) :
      BForm (PG spec γ)).val = (memF wordAtom (s₀.F.map ρ) (fun i => codeBits (x i))).val from
    memF_cleanR_map hρ s₀.F hxρ] at hT2
  exact hT2

/-- **The step at an `R` layer, ground form** (PROOF.md §5.3–§5.5).  Below `q ≤ h^β` there
are an admissible `ρ` fixing `J_β` and `r ≤ q, ρ h^{β+1}` such that at the layer `β` of `r` the
string of every new image `ρ n` is contained in the strings of the extra references `Vx n` (images
of `n` under completions of `h`), and for the free new nodes avoids the given forbidden positions
`E₀`.

* §5.3, (11) 「由较短环境补全 `h^β|γ`，取固定 `J_β ∩ D_{<γ}` 的 `u`，使 `u(h|γ) ∈ H_γ`」: `refs_all`
  gives a reference `π_γ` at every later `T` layer `γ ∈ M`; the reference retention sets
  `A_{π_γ r}` copy `h` below `η` and the old brothers from `η` on (「其低于 `η` 的部分照 `h`，……有旧兄弟
  时又与该旧兄弟从 `η` 起一致」: `h` lists the nodes of `M` at the height `η`, and siblings listed by
  a condition agree above its height in every stronger condition).
* §5.3–§5.4, Lemma 4 「直接用 (8) 并在 `B` 之前取可数界，得到可数个自由禁位」: each new slot tuple of the
  condition, pulled back along `π_γ`, avoids the colors `Γ(p, F)` (their codes lie in `M`, are
  supported by `J_β` and appear in the side set of `h^β`, so rule 1 applies: `hav_task`), and
  Lemma 4 gives a countable set of forbidden free positions above `η` (`step_tasks`, `tasks_all`).
* §5.5, (5) 「由 (5) 可同时选出所要求的不同节点，保留全部低位串。有旧兄弟时用它的尾部，其余用 `U'_t`」:
  `exists_relab_fresh_R` and `R_put` send the new nodes to fresh nodes of their fibers; the common
  string of the free new nodes of a parent is contained in all reference strings and avoids the
  forbidden positions.
* §5.5, Lemma 5 and (10) 「`vF` 与 `uF` 的各基本盒命中反链在这个编号下相同……由引理 5，若一个 `a ∈ K'` 能
  迫使 `x ∈ vF`，就有 `x ∈ P_a^K(F_*)`，这与 (12) 矛盾」: `rule_new`, through `OCA.Sec6.transferR`, with the
  hitting antichains of the second kind of witness given by the same concrete pairs.

Why the uniform removal (12), with the recursion (13), is not needed here: in the ground form one
only shows that `ρ h^{β+1}` is compatible with the given condition, by the generic criterion at all
layers (`OCA.Sec5.merge`).  It checks the countably many slot tuples present in the condition; the
slots added later are constrained by the side items of the merged condition itself.  So the
forbidden positions are taken tuple by tuple and united (still countable).  The slots added while
deciding them are handled by the `ω`-sequence of `tasks_all`. -/
theorem stepR_ground (hS : S.Shorter) (hQA : qAntiS ∈ 𝒬) (hQG : qGamS ∈ 𝒬)
    {β : Th} (hβR : β.IsR) (hβ : S.IsCut β) (hβα : (β : WithTop Th) < S.α) {q : Cond}
    (hq : Cle S.α q (S.hc β)) (Vx : Node → Set Node)
    (hVx : ∀ n ∈ S.New β, (Vx n).Countable ∧ ∀ v ∈ Vx n, ∃ σ : NodeEquiv, Relab σ ∧
      (∀ m ∈ S.J β ∩ Dlt (β.succ : WithTop Th), σ.toEquiv m = m) ∧ σ.toEquiv n = v ∧
      Layers.RExt (q β).r ((S.h β).r.map σ))
    (E₀ : Set (Node × Om1)) (hE₀c : E₀.Countable) (hE₀η : ∀ z ∈ E₀, S.η ≤ z.2) :
    ∃ ρ : NodeEquiv, Relab ρ ∧ Fixes ρ (S.J β) ∧ ∃ r, Cle S.α r q ∧
      Cle S.α r ((S.hc (β.succ : WithTop Th)).map ρ) ∧
      (∀ n ∈ S.New β, ρ.toEquiv n ∈ (r β).r.nodes) ∧
      (∀ n ∈ S.New β, ∀ v ∈ Vx n, v ∈ (r β).r.nodes ∧
        ∀ ζ < (r β).r.height, (r β).r.str (ρ.toEquiv n) ζ = true → (r β).r.str v ζ = true) ∧
      (∀ n ∈ S.New β, ¬ S.OldBro β n → ∀ ξ, (n.par, ξ) ∈ E₀ →
        ξ < (r β).r.height ∧ (r β).r.str (ρ.toEquiv n) ξ = false) := by
  have hβM : β ∈ S.M.lay := hβ.2
  -- the references
  obtain ⟨q₁, hq₁q, hrefs₁⟩ := S.refs_all hS hβ hq
  have hq₁ : Cle S.α q₁ (S.hc β) := CLe.trans hq₁q hq
  let πs : Th → NodeEquiv := fun γ =>
    if h : ∃ π, S.RefOK β γ q₁ π then Classical.choose h else NodeEquiv.refl
  have hπs : ∀ γ ∈ S.Gset β, S.RefOK β γ q₁ (πs γ) := fun γ hγ => by
    have h := hrefs₁ γ hγ
    simp only [πs, dif_pos h]
    exact Classical.choose_spec h
  -- all slot tuples
  obtain ⟨qω, hqω, htasks⟩ := S.tasks_all hQG hβR hβ πs hq₁ hπs
  have hqωq : Cle S.α qω q := CLe.trans hqω hq₁q
  have hqωh : Cle S.α qω (S.hc β) := CLe.trans hqω hq₁
  have hrefsω : ∀ γ ∈ S.Gset β, S.RefOK β γ qω (πs γ) := fun γ hγ =>
    (hπs γ hγ).mono S hqω hγ.2.2.1.le
  let Eτ : (Th × SideItem × (ℕ → Om1)) → Set (Node × Om1) := fun τ =>
    if h : S.Task β qω τ then Classical.choose (htasks τ h) else ∅
  have hEτ : ∀ τ (h : S.Task β qω τ),
      S.Dec β τ.1 (πs τ.1) qω τ.2.1 (taskCodes qω τ) (Eτ τ) := by
    intro τ h
    simp only [Eτ, dif_pos h]
    exact Classical.choose_spec (htasks τ h)
  let E : Set (Node × Om1) := E₀ ∪ ⋃ τ ∈ {τ | S.Task β qω τ}, Eτ τ
  have hEc : E.Countable :=
    hE₀c.union ((S.tasks_countable hqωh.fst).biUnion fun τ hτ => (hEτ τ hτ).1)
  have hEη : ∀ z ∈ E, S.η ≤ z.2 := by
    rintro z (hz | hz)
    · exact hE₀η z hz
    · obtain ⟨τ, hτ, hz⟩ := Set.mem_iUnion₂.1 hz
      exact (hEτ τ hτ).2.1 z hz
  -- fresh images of the new nodes
  have hqωsm : ((qω β).r.nodes).Countable := by
    have hl := hqωh.fst.2.2 β hβα
    rw [Layers.spec_legal_R hβR] at hl
    exact hl.2.2.1.1
  obtain ⟨ρ, hρ, hρfix, hρN⟩ := exists_relab_fresh_R S.I_down S.I_card hβR (S.New_countable β)
    (fun n hn => hn.2.1) (fun n hn => hn.2.2) hqωsm
  have hρJ : Fixes ρ (S.J β) := hρfix
  -- the references of each new node
  let Ref : Node → Set Node := fun n => Vx n ∪ (fun γ => (πs γ).toEquiv n) '' S.Gset β
  have hRefc : ∀ n ∈ S.New β, (Ref n).Countable := fun n hn =>
    (hVx n hn).1.union ((S.Gset_countable β).image _)
  have hRef : ∀ n ∈ S.New β, ∀ v ∈ Ref n, v ∈ (qω β).r.nodes ∧
      (∀ ξ < S.η, (qω β).r.str v ξ = (S.h β).r.str n ξ) ∧
      ∀ o ∈ S.M.nod, o ∈ S.I → o ∈ D β → o.par = n.par →
        ∀ ξ, S.η ≤ ξ → ξ < (qω β).r.height → (qω β).r.str v ξ = (qω β).r.str o ξ := by
    intro n hn v hv
    rcases hv with hv | ⟨γ, hγ, rfl⟩
    · obtain ⟨σ, hσ, hσJ, rfl, hext⟩ := (hVx n hn).2 v hv
      exact S.ref_of_ext hβR hβα hβM hσ hσJ
        (Layers.RExt.trans (Layers.R.ext_of_cle hβR hβα hqωq) hext) hn
    · have hπ := hrefsω γ hγ
      have hβγ : β < γ := Th.coe_lt_coe.1 hγ.2.1
      have hext := Layers.R.ext_of_cle hβR hγ.2.1 hπ.2.2
      rw [L2.Cond.restrict_lt' _ hβγ, Cond.map_apply, LDatum.map_r,
        L2.Cond.restrict_lt' _ hβγ] at hext
      exact S.ref_of_ext hβR hβα hβM hπ.1 (fun m hm => hπ.2.1 m ⟨hm.1,
        Dlt_mono (Th.succ_le_of_coe_lt hγ.2.1) hm.2⟩) hext hn
  -- the new nodes at the layer `β`
  obtain ⟨r, hrω, hro, hrU, hρn, hsub, hEr⟩ := S.R_put hβR hβα hβM hqωh hρJ
    (fun n hn => ⟨(hρN n hn).1, (hρN n hn).2.1, (hρN n hn).2.2⟩) Ref hRefc hRef E hEc hEη
  have hrh : Cle S.α r (S.hc β) := CLe.trans hrω hqωh
  -- the merge with `ρ h^{β+1}`
  set u := (S.hc (β.succ : WithTop Th)).map ρ with hudef
  have hrm : r ∈ Cs S.α := hrω.fst
  have hum : u ∈ Cs S.α := (relab_mem hρ).2 (S.hc_mem hS (S.succ_cut hβ hβα))
  have hT : ∀ γ : Th, γ.IsT → (γ : WithTop Th) < S.α →
      (u γ).t.parents ⊆ (r γ).t.parents ∧ (u γ).t.height ≤ (r γ).t.height ∧
      ∀ t ∈ (u γ).t.parents, ∀ ζ < (u γ).t.height, (r γ).t.stem t ζ = (u γ).t.stem t ζ := by
    intro γ hγT hγα
    have hγβ : γ ≠ β := fun h => Th.not_isT_of_isR hβR (h ▸ hγT)
    have hfx := S.hc_succ_t_fixed hγβ hγα hρJ
    have hTq := Layers.T.ext_of_cle hγT hγα hqωh
    rw [show u γ = ((S.hc (β.succ : WithTop Th)) γ).map ρ from Cond.map_apply _ _ _, LDatum.map_t,
      hro γ hγβ, hfx.1, hfx.2.2]
    exact ⟨hTq.parents, hTq.height, fun t ht ζ hζ => by rw [hfx.2.1]; exact hTq.stem t ht ζ hζ⟩
  have hR : ∀ ρ' : Th, ρ'.IsR → (ρ' : WithTop Th) < S.α → Layers.RExt (r ρ').r (u ρ').r := by
    intro ρ' hρ'R hρ'α
    by_cases hρ'β : ρ' = β
    · subst hρ'β
      exact hrU
    · rw [show u ρ' = ((S.hc (β.succ : WithTop Th)) ρ').map ρ from Cond.map_apply _ _ _,
        LDatum.map_r, S.hc_succ_r_fixed hρ'β hρ'α hρJ, hro ρ' hρ'β]
      exact Layers.R.ext_of_cle hρ'R hρ'α hqωh
  have hrule : ∀ γ : Th, γ.IsT → (γ : WithTop Th) < S.α → MergeRule r u γ := by
    intro γ hγT hγα c hcr hcu s hs ξs hN
    have hγβ : γ ≠ β := fun h => Th.not_isT_of_isR hβR (h ▸ hγT)
    have hfx := S.hc_succ_t_fixed hγβ hγα hρJ
    have huγ : (u γ).t = ((S.hc (β.succ : WithTop Th)) γ).t.map ρ := by
      rw [show u γ = ((S.hc (β.succ : WithTop Th)) γ).map ρ from Cond.map_apply _ _ _,
        LDatum.map_t]
    have hheight : (u γ).t.height = (S.hc β γ).t.height := by rw [huγ, hfx.2.2]
    rw [huγ, TData.map_side] at hs
    obtain ⟨s₀, hs₀, rfl⟩ := hs
    have hs₀h : s₀ ∈ (S.h γ).t.side := by rw [S.hc_t] at hs₀; exact hs₀.1
    have hne : S.h γ ≠ LDatum.empty := fun he => by rw [he] at hs₀h; exact hs₀h
    have hγM : γ ∈ S.M.lay := (S.h_supp hne).1
    obtain ⟨-, -, hside, -⟩ := S.h_T hγT hγα hγM
    have hAll : Allowed γ s₀ := by rw [hside] at hs₀h; exact hs₀h.2
    by_cases hIn : s₀.In (S.J β)
    · -- an item of `h^β`, fixed by `ρ`
      have hs₀β : s₀ ∈ (S.hc β γ).t.side := by
        rw [S.hc_t]
        exact ⟨hs₀h, hIn⟩
      have hmap : s₀.map ρ = s₀ :=
        sideItem_map_eq_self (fun i => hρJ _ (hIn.1 i)) (fun n hn => hρJ n (hIn.2 hn))
      rw [hmap] at hN ⊢
      have hN0 : NewSlots (r γ).t (S.hc β γ).t s₀.d s₀.par ξs :=
        (newSlots_height_congr hheight).1 hN
      exact forcedOne_of_cle hcr (rule1_of_cle hrh hγT hγα hs₀β hN0)
    · -- a new item: §5.5 at the layer `γ`
      have hβγ : (β : WithTop Th) < γ := by
        rcases lt_or_gt_of_ne hγβ with hlt | hgt
        · exfalso
          apply hIn
          refine ⟨fun i => Or.inr ⟨γ, Th.coe_lt_coe.2 hlt, hAll.2.1 i⟩, fun n hn => Or.inr ?_⟩
          exact Dlt_mono (Th.coe_le_coe.2 hlt.le) (hAll.2.2.2.1 hn)
        · exact Th.coe_lt_coe.2 hgt
      have hγG : γ ∈ S.Gset β := ⟨hγT, hβγ, hγα, hγM⟩
      obtain ⟨-, -, -, hparI⟩ := S.item_facts hγT hβγ hγα hγM hs₀
      have hpar : (s₀.map ρ).par = s₀.par := funext fun i => hρJ _ (S.I_subset_J β (hparI i))
      let ξs' : ℕ → Om1 := fun i => if i ∈ s₀.d then ξs i else Om1.zero
      have hξs' : ∀ i ∈ s₀.d, ξs' i = ξs i := fun i hi => if_pos hi
      have hτ : S.Task β qω (γ, s₀, ξs') := by
        refine ⟨hγG, hs₀, ⟨fun i hi => ?_, fun i hi i' hi' hne => ?_⟩, fun i hi => if_neg hi⟩
        · have h1 := hN.1 i hi
          rw [hpar, hro γ hγβ, hheight] at h1
          show (S.hc β γ).t.height ≤ ξs' i ∧ ξs' i < (qω γ).t.height ∧
            (qω γ).t.stem (s₀.par i) (ξs' i) ≠ none
          rw [hξs' i hi]
          exact h1
        · have h1 := hN.2 i hi i' hi' hne
          rw [hpar] at h1
          show (s₀.par i, ξs' i) ≠ (s₀.par i', ξs' i')
          rw [hξs' i hi, hξs' i' hi']
          exact h1
      have hres := S.rule_new hS hQA hβR hβ hβα hrω πs hrefsω hρ hρJ E
        (fun τ hτ' => ⟨Eτ τ, fun z hz => Or.inr (Set.mem_iUnion₂.2 ⟨τ, hτ', hz⟩), hEτ τ hτ'⟩)
        (fun n hn γ' hγ' => hsub n hn _ (Or.inr ⟨γ', hγ', rfl⟩)) hρn hEr hτ hcr hcu
      rw [forcedOne_congr (agree_Hs γ), roMap_compl,
        show (memF wordAtom (s₀.map ρ).F
          (fun i => codeBits (tupleCodes (r γ).t (s₀.map ρ).par ξs i))).val =
          memC γ (s₀.map ρ).F (fun i => tupleCodes (r γ).t (s₀.map ρ).par ξs i) from rfl,
        roMap_memC_spec]
      have hcong : (memF wordAtom (s₀.map ρ).F
          (fun i => codeBits (tupleCodes (r γ).t (s₀.map ρ).par ξs i)) :
          BForm (PG spec γ)) =
          memF wordAtom (s₀.F.map ρ) (fun i => codeBits (taskCodes qω (γ, s₀, ξs') i)) := by
        refine Layers.memF_congr wordAtom _ fun i hi => ?_
        have hi' : i ∈ s₀.d := by
          rw [SideItem.map_F, CCode.dim_map, hAll.2.2.1] at hi
          exact hi
        simp only [taskCodes, tupleCodes, if_pos hi', hpar, hro γ hγβ, hξs' i hi']
      rw [hcong]
      exact hres
  have hmerge := merge hrm hum hT hR hrule
  have hmβ : mergeC S.α r u β = r β := by
    simp only [mergeC, if_neg (fun h : β.IsT ∧ _ => Th.not_isT_of_isR hβR h.1)]
  refine ⟨ρ, hρ, hρJ, mergeC S.α r u, CLe.trans hmerge.1 (CLe.trans hrω hqωq), hmerge.2, ?_, ?_, ?_⟩
  · intro n hn
    rw [hmβ]
    exact hρn n hn
  · intro n hn v hv
    rw [hmβ]
    exact hsub n hn v (Or.inl hv)
  · intro n hn hnO ξ hξ
    rw [hmβ]
    exact hEr n hn hnO ξ (Or.inl hξ)

end Setting

end Sec5

end

end OCA
