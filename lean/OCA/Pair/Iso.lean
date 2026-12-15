import OCA.Pair.Concrete

/-!
# `B * K ≅ C_γ * S[J ∪ ν L]` for the concrete clique product (Lemma 4.1 (iii), (6))

* `bkcIso : BK (Kc hβγ L ν) ≃o PJ γ γ (J ∪ ν L)`: `((p, b), a) ↦ (p, b ∪ ν a)`, through the
  factorization `bkIso` of `OCA/Factor.lean`.
* `kAtom`: the words of `S[J ∪ ν L]` read in `B * K`; `roMap_memF_kAtom`, `roMap_meetsF_kAtom`:
  codes of `B * K` read in `B * K` are the codes read in `C_γ * S[J ∪ ν L]`; `mapBits_liftBits`:
  point codes of `B` lifted to `B * K` are the same codes read in `C_γ * S[J ∪ ν L]`.
* `val_memF_eq_memB`: membership of a tuple in a color is `memB` with the box values of the color.
* `decidesUnder_of_words`: a deciding family of concrete pairs `(b, a)` of `S[J ∪ ν L]`, below
  `q ∈ H_γ`, gives in the `B`-extension a deciding family of `K` (§6.4: "keep the second
  components of pairs whose first component belongs to the generic").
-/

namespace OCA

noncomputable section

namespace Pair

open Classical

attribute [local instance] wordTop

/-! ## Membership in a color and box values -/

theorem val_memF_eq_memB {P W : Type} [Preorder P] (atom : W → Set P) (F : ColorCode W)
    (x : ℕ → Bits P) :
    (memF atom F x).val = memB F.dim (fun σ => (meetsF atom F σ).val) x := by
  simp only [memF, BF.val_bigAnd, BF.val_bigOr, BF.val_and, memB]

/-! ## The isomorphism -/

section Iso

variable {γ β : Th} {J : Set Node} {hβγ : β < γ} {L : Set Node} {ν : Node → Node}
  (hβ0 : ¬ β.IsZero) (hDJ : Dlt β ⊆ J) (hν : Set.InjOn ν L) (hLD : ν '' L ⊆ D β)

include hβ0 hDJ hν hLD in
/-- `((p, b), a) ↦ (p, b, ν a)`. -/
def bkToL1 (y : BK (Kc (J := J) hβγ L ν)) : _root_.OCA.BK γ β J (ν '' L) :=
  ⟨(y.c.val.val.1, y.c.val.val.2, y.w.relab L ν), by
    have hπ := projR_isProj (J := J) hβγ hDJ
    obtain ⟨hok, hcl⟩ := (forces_Kc_inK hπ hν hLD).1 y.ok
    exact ⟨y.c.val.mem.1, y.c.val.mem.2, y.c.prop, KC.relab_Fin hν hok.1 hok.2,
      KC.relab_supp L ν y.w, KC.relab_isNode hβ0 hLD y.w,
      fun _ => Fac.mem_cliqueVal_of hβ0 (projR hβγ y.c).mem hcl⟩⟩

include hβ0 hDJ hν hLD in
/-- `(p, b, a') ↦ ((p, b), a')` with `a'` labeled by `L`. -/
def bkOfL1 (x : _root_.OCA.BK γ β J (ν '' L)) : BK (Kc (J := J) hβγ L ν) :=
  ⟨⟨⟨(x.val.1, x.val.2.1), x.mem.1, x.mem.2.1⟩, x.mem.2.2.1⟩, KC.unrelab L ν x.val.2.2, by
    have hπ := projR_isProj (J := J) hβγ hDJ
    refine (forces_Kc_inK hπ hν hLD).2
      ⟨⟨KC.unrelab_Fin hν x.mem.2.2.2.1, KC.unrelab_supp⟩, ?_⟩
    have hrel := KC.relab_unrelab (L := L) (ν := ν) hβ0 hLD x.mem.2.2.2.2.1
    have hcong : cliqueRO spec (cliqueVal spec) β x.val.2.2 =
        cliqueRO spec (cliqueVal spec) β ((KC.unrelab L ν x.val.2.2).relab L ν) :=
      Fac.cliqueRO_congr fun r _ => by rw [hrel]
    refine le_of_eq hcong ?_
    by_cases hne : x.val.2.2 = Word.empty
    · have h0 : ∀ r, x.val.2.2.fin r = ∅ := fun r => by rw [hne]; rfl
      exact forces_cliqueRO_of_empty h0
    · obtain ⟨hm, hf⟩ := Fac.exists_of_mem_cliqueVal hβ0 (x.mem.2.2.2.2.2.2 hne)
      exact hf⟩

theorem BKc_ext {y y' : BK (Kc (J := J) hβγ L ν)} (hc : y.c.val.val = y'.c.val.val)
    (hw : y.w = y'.w) : y = y' := by
  obtain ⟨⟨⟨cv, cm⟩, cp⟩, w, ok⟩ := y
  obtain ⟨⟨⟨cv', cm'⟩, cp'⟩, w', ok'⟩ := y'
  dsimp only at hc hw
  subst hc hw
  rfl

/-- `B * Kc ≃ C_γ * (B * K)` of `OCA/Factor.lean`. -/
def bkL1Iso : BK (Kc (J := J) hβγ L ν) ≃o _root_.OCA.BK γ β J (ν '' L) where
  toFun := bkToL1 hβ0 hDJ hν hLD
  invFun := bkOfL1 hβ0 hDJ hν hLD
  left_inv y := BKc_ext rfl (KC.unrelab_relab hν (KData.ok_of_forces y.ok).2)
  right_inv x := _root_.OCA.BK.ext (by
    show (x.val.1, x.val.2.1, (KC.unrelab L ν x.val.2.2).relab L ν) = x.val
    rw [KC.relab_unrelab hβ0 hLD x.mem.2.2.2.2.1])
  map_rel_iff' {y y'} := by
    show bkToL1 hβ0 hDJ hν hLD y ≤ bkToL1 hβ0 hDJ hν hLD y' ↔ y ≤ y'
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h3' : y.w.relab L ν ≤ y'.w.relab L ν := h3
      refine ⟨⟨h1, h2⟩, fun t => ?_⟩
      by_cases ht : t ∈ L
      · have := h3'.2 (ν t)
        rwa [KC.relab_fin_of_mem hν _ ht, KC.relab_fin_of_mem hν _ ht] at this
      · have : y'.w.fin t = ∅ := by
          by_contra hne
          exact ht ((KData.ok_of_forces y'.ok).2 hne)
        rw [this]
        exact Finset.empty_subset _
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, KC.relab_mono h3⟩

/-- **(6) for the concrete clique product**: `B * Kc ≃ C_γ * S[J ∪ ν L]`,
`((p, b), a) ↦ (p, b ∪ ν a)`. -/
def bkcIso (hJd : DownClosed J) (hdisj : Disjoint J (ν '' L)) :
    BK (Kc (J := J) hβγ L ν) ≃o PJ (γ : WithTop Th) γ (J ∪ ν '' L) :=
  (bkL1Iso hβ0 hDJ hν hLD).trans (_root_.OCA.bkIso (Th.coe_lt_coe.2 hβγ) hJd hLD hdisj)

variable (hJd : DownClosed J) (hdisj : Disjoint J (ν '' L))

theorem bkcIso_val (y : BK (Kc (J := J) hβγ L ν)) :
    (bkcIso hβ0 hDJ hν hLD hJd hdisj y).val.val =
      (y.c.val.val.1, y.c.val.val.2.merge (y.w.relab L ν)) := rfl

theorem bkcIso_symm_c (z : PJ (γ : WithTop Th) γ (J ∪ ν '' L)) :
    ((bkcIso (hβγ := hβγ) hβ0 hDJ hν hLD hJd hdisj).symm z).c.val.val =
      (z.val.val.1, z.val.val.2.restrict J) := rfl

theorem bkcIso_symm_w (z : PJ (γ : WithTop Th) γ (J ∪ ν '' L)) :
    ((bkcIso (hβγ := hβγ) hβ0 hDJ hν hLD hJd hdisj).symm z).w =
      KC.unrelab L ν (z.val.val.2.restrict (ν '' L)) := rfl

theorem KC.relab_empty : KC.empty.relab L ν = Word.empty := by
  refine Fac.word_ext (fun i => rfl) fun r => ?_
  show (if h : ∃ t ∈ L, ν t = r then KC.empty.fin (Classical.choose h) else ∅) = ∅
  split_ifs <;> rfl

/-- The base `B` sits in `B * Kc` as `z ↦ (z, 1_K)`, and `bkcIso` maps it to `z` itself. -/
theorem bkcIso_emb (z : PB γ J) :
    (bkcIso (hβγ := hβγ) hβ0 hDJ hν hLD hJd hdisj (BK.emb _ z)).val.val = z.val.val := by
  rw [bkcIso_val]
  show (z.val.val.1, z.val.val.2.merge (KC.empty.relab L ν)) = z.val.val
  rw [KC.relab_empty, Fac.merge_empty_right]

/-- `[w ∈ Ġ]` in `C_γ * S[J']`. -/
def pjAtom {J' : Set Node} (w : Word) : Set (PJ (γ : WithTop Th) γ J') := {z | z.val.val.2 ≤ w}

/-- `[w ∈ Ġ]` in `B * Kc`, for the words of `S[J ∪ ν L]`: codes of `B * K` are read with it. -/
def kAtom (w : Word) : Set (BK (Kc (J := J) hβγ L ν)) :=
  {y | (bkcIso hβ0 hDJ hν hLD hJd hdisj y).val.val.2 ≤ w}

theorem image_kAtom (w : Word) :
    bkcIso (hβγ := hβγ) hβ0 hDJ hν hLD hJd hdisj '' kAtom (hβγ := hβγ) hβ0 hDJ hν hLD hJd hdisj w =
      pjAtom w := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hz
    refine ⟨(bkcIso hβ0 hDJ hν hLD hJd hdisj).symm z, ?_, OrderIso.apply_symm_apply _ _⟩
    show ((bkcIso hβ0 hDJ hν hLD hJd hdisj)
      ((bkcIso hβ0 hDJ hν hLD hJd hdisj).symm z)).val.val.2 ≤ w
    rw [OrderIso.apply_symm_apply]
    exact hz

/-- Codes of `B * K` read in `B * Kc` are the codes read in `C_γ * S[J ∪ ν L]`. -/
theorem roMap_memF_kAtom (F : CCode) (x : ℕ → Bits (BK (Kc (J := J) hβγ L ν))) :
    Transport.roMap (bkcIso hβ0 hDJ hν hLD hJd hdisj)
        (memF (kAtom hβ0 hDJ hν hLD hJd hdisj) F x).val =
      (memF pjAtom F (fun i => Transport.mapBits (bkcIso hβ0 hDJ hν hLD hJd hdisj) (x i))).val := by
  rw [← Transport.val_bmap, Transport.bmap_memF]
  simp only [image_kAtom]

/-- The box statements of a color read in `B * Kc` are those read in `C_γ * S[J ∪ ν L]`. -/
theorem roMap_meetsF_kAtom (F : CCode) (σ : Stem) :
    Transport.roMap (bkcIso (hβγ := hβγ) hβ0 hDJ hν hLD hJd hdisj)
        (meetsF (kAtom (hβγ := hβγ) hβ0 hDJ hν hLD hJd hdisj) F σ).val =
      (meetsF (pjAtom (γ := γ) (J' := J ∪ ν '' L)) F σ).val := by
  rw [← Transport.val_bmap, Transport.bmap_meetsF]
  simp only [image_kAtom]

/-- Point codes of `B` (words supported by `J`) lifted to `B * Kc` are the same point codes read in
`C_γ * S[J ∪ ν L]`. -/
theorem mapBits_liftBits (y : PCode) (hy : ∀ w ∈ y.words, w.supp ⊆ J) (n : ℕ) (b : Bool) :
    Transport.mapBits (bkcIso hβ0 hDJ hν hLD hJd hdisj)
        (liftBits (K := Kc (J := J) hβγ L ν) (y.bits (repB γ J).atom)) n b =
      y.bits pjAtom n b := by
  ext z
  simp only [Transport.mapBits, liftBits, PtCode.bits, Set.mem_image, Set.mem_iUnion,
    Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨Y, ⟨w, hw, hYw⟩, rfl⟩
    refine ⟨w, hw, ?_⟩
    show Y.c.val.val.2.merge (Y.w.relab L ν) ≤ w
    refine le_trans ?_ hYw
    refine ⟨fun i => ?_, fun r => Finset.subset_union_left⟩
    rw [Fac.merge_str, KC.relab_str, ite_eq_left List.nil_prefix]
    exact List.prefix_refl _
  · rintro ⟨w, hw, hzw⟩
    refine ⟨(bkcIso hβ0 hDJ hν hLD hJd hdisj).symm z, ⟨w, hw, ?_⟩,
      OrderIso.apply_symm_apply _ _⟩
    show (z.val.val.2.restrict J) ≤ w
    have hwJ : w.supp ⊆ J := hy w ⟨n, b, hw⟩
    have := Fac.restrict_mono (J := J) (show z.val.val.2 ≤ w from hzw)
    rwa [Fac.restrict_eq_self hwJ] at this

end Iso

/-! ## Deciding families given by concrete pairs -/

section Decides

variable {γ β : Th} {J : Set Node} {hβγ : β < γ} {L : Set Node} {ν : Node → Node}

theorem merge_le_merge {b b₀ a a₀ : Word} (hb : b ≤ b₀) (ha : a ≤ a₀) (has : ∀ i, a.str i = [])
    (ha₀ : ∀ i, a₀.str i = []) : b.merge a ≤ b₀.merge a₀ := by
  refine ⟨fun i => ?_, fun r => ?_⟩
  · rw [Fac.merge_str, Fac.merge_str, has i, ha₀ i, ite_eq_left List.nil_prefix, ite_eq_left List.nil_prefix]
    exact hb.1 i
  · rw [Fac.merge_fin, Fac.merge_fin]
    exact Finset.union_subset_union (hb.2 r) (ha.2 r)

/-- A word `w` of `S[J ∪ ν L]` legal below `q`: every pair of `C_γ * S[J]` below `q` whose word
extends `w|J` forces the clique part of `w` (labeled by `L`) into `K`. -/
theorem forces_inK_of_legal (hβ0 : ¬ β.IsZero) (hDJ : Dlt β ⊆ J) (hν : Set.InjOn ν L)
    (hLD : ν '' L ⊆ D β) (hJd : DownClosed J) {q : Cond} (hq : q ∈ Cs γ) {w : Word}
    (hw : (⟨q, hq⟩ : C γ) ⊩ legJ γ (J ∪ ν '' L) w) {z : PB γ J} (hzc : Cle γ z.val.val.1 q)
    (hzw : z.val.val.2 ≤ w.restrict J) :
    z ⊩ (Kc hβγ L ν).inK (KC.unrelab L ν w) := by
  have hwL : w.supp ⊆ J ∪ ν '' L := supp_of_forces_legJ hw
  refine forces_of_dense fun z₁ hz₁ => ?_
  have hc₁ : (⟨z₁.val.val.1, z₁.val.mem.1⟩ : C γ) ≤ ⟨q, hq⟩ := ((cle_of_le hz₁.1).trans hzc).2.2
  obtain ⟨r, hr, t, ht, hrt⟩ := forces_reg.1 hw _ hc₁
  have hsok : r.val ∈ Sok γ w := inS_mono le_rfl (cle_of_le hrt) ht.1
  let z₂ : PB γ J := ⟨⟨(r.val, z₁.val.val.2), r.mem, inS_mono le_rfl (cle_of_le hr)
    z₁.val.mem.2⟩, z₁.prop⟩
  exact ⟨z₂, ⟨hr, le_rfl⟩, forces_Kc_inK_of_sok hβ0 hJd hDJ hν hLD z₂ hsok hwL
    ((hz₁.2).trans hzw)⟩

/-- In the `B`-extension, the second components (labeled by `L`), with their answers, of the pairs of
`𝒬` whose first component belongs to the generic, below `q ∈ H_γ`. -/
def decFam (γ : Th) (J L : Set Node) (ν : Node → Node) (q : Cond) (𝒬 : Set (Word × Bool)) :
    KC × Bool → RO (PB γ J) := fun at' =>
  ⨆ (w : Word) (_ : (w, at'.2) ∈ 𝒬 ∧ KC.unrelab L ν w = at'.1),
    (BForm.meets {z : PB γ J | Cle γ z.val.val.1 q ∧ z.val.val.2 ≤ w.restrict J}).val

/-- **Deciding families from concrete pairs.**  `𝒬` is a set of words `w` of `S[J ∪ ν L]` with
truth values `t`, each `(q, w)` a condition of `C_γ * S[J ∪ ν L]` deciding `φ = roMap bkcIso M`
with value `t`, and these conditions are predense below `(q, ∅)`.  Then the family
`𝒜 (a, t) = ⨆ {⟦q ∈ H, w|J ∈ G_B⟧ : (w, t) ∈ 𝒬, w|ν L labeled by L = a}` decides `M` in `Kc`
below `⟦q ∈ H⟧` (§6.4: in the `B`-extension keep the second components of pairs whose first
component belongs to the generic). -/
theorem decidesUnder_of_words (hβ0 : ¬ β.IsZero) (hDJ : Dlt β ⊆ J) (hν : Set.InjOn ν L)
    (hLD : ν '' L ⊆ D β) (hJd : DownClosed J) (hdisj : Disjoint J (ν '' L)) {q : Cond}
    (hq : q ∈ Cs γ) (𝒬 : Set (Word × Bool)) (M : RO (BK (Kc (J := J) hβγ L ν)))
    (hleg : ∀ w t, (w, t) ∈ 𝒬 → (⟨q, hq⟩ : C γ) ⊩ legJ γ (J ∪ ν '' L) w)
    (hdec : ∀ w t, (w, t) ∈ 𝒬 → ∀ z : PJ (γ : WithTop Th) γ (J ∪ ν '' L), Cle γ z.val.val.1 q →
      z.val.val.2 ≤ w → z ⊩ cond t (Transport.roMap (bkcIso hβ0 hDJ hν hLD hJd hdisj) M)
        (Transport.roMap (bkcIso hβ0 hDJ hν hLD hJd hdisj) M)ᶜ)
    (hpre : ∀ z : PJ (γ : WithTop Th) γ (J ∪ ν '' L), Cle γ z.val.val.1 q →
      ∃ w t, (w, t) ∈ 𝒬 ∧ ∃ z' ≤ z, Cle γ z'.val.val.1 q ∧ z'.val.val.2 ≤ w) :
    DecidesUnder (Kc (J := J) hβγ L ν) (condIn γ J q) (decFam γ J L ν q 𝒬) M := by
  classical
  set E := bkcIso (hβγ := hβγ) hβ0 hDJ hν hLD hJd hdisj
  have hsup : ∀ (t : Bool) (a : KC) (z : PB γ J),
      z ⊩ (⨆ (w : Word) (_ : (w, t) ∈ 𝒬 ∧ KC.unrelab L ν w = a),
        (BForm.meets {z : PB γ J | Cle γ z.val.val.1 q ∧ z.val.val.2 ≤ w.restrict J}).val) →
      ∀ z₁ ≤ z, ∃ z₂ ≤ z₁, ∃ w, ((w, t) ∈ 𝒬 ∧ KC.unrelab L ν w = a) ∧
        Cle γ z₂.val.val.1 q ∧ z₂.val.val.2 ≤ w.restrict J := by
    intro t a z hz z₁ hz₁
    obtain ⟨z₂, hz₂, w, h2⟩ := forces_iSup.1 hz z₁ hz₁
    obtain ⟨z₃, hz₃, hw, h3⟩ := forces_iSup.1 h2 z₂ le_rfl
    obtain ⟨z₄, hz₄, a', ha', hz₄a⟩ := forces_iSup_ι.1 h3 z₃ le_rfl
    exact ⟨z₄, hz₄.trans (hz₃.trans hz₂), w, hw, (cle_of_le hz₄a.1).trans ha'.1,
      hz₄a.2.trans ha'.2⟩
  -- the image of a pair of `B * Kc` lying below `(q, w)`
  have himg : ∀ (w : Word) (y : BK (Kc (J := J) hβγ L ν)), w.supp ⊆ J ∪ ν '' L →
      Cle γ y.c.val.val.1 q → y.c.val.val.2 ≤ w.restrict J → y.w ≤ KC.unrelab L ν w →
      Cle γ (E y).val.val.1 q ∧ (E y).val.val.2 ≤ w := by
    intro w y hwL hc hb ha
    refine ⟨hc, ?_⟩
    show y.c.val.val.2.merge (y.w.relab L ν) ≤ w
    have h1 := merge_le_merge hb (KC.relab_mono (L := L) (ν := ν) ha) (fun _ => rfl)
      (fun _ => rfl)
    rw [KC.relab_unrelab_restrict hβ0 hLD, Fac.restrict_merge_self hwL hdisj] at h1
    exact h1
  -- `M` or `Mᶜ` from a member of the family
  have hval : ∀ (t : Bool) (a : KC) (q' : PB γ J),
      q' ⊩ (⨆ (w : Word) (_ : (w, t) ∈ 𝒬 ∧ KC.unrelab L ν w = a),
        (BForm.meets {z : PB γ J | Cle γ z.val.val.1 q ∧ z.val.val.2 ≤ w.restrict J}).val) →
      q' ⊩ kForces (Kc hβγ L ν) a (cond t M Mᶜ) := by
    intro t a q' hq' q'' hq'' h
    refine forces_of_dense fun y hy => ?_
    obtain ⟨z₂, hz₂, w, ⟨hw, ha⟩, hc, hb⟩ := hsup t a q' hq' y.c (hy.1.trans hq'')
    let y' : BK (Kc (J := J) hβγ L ν) := ⟨z₂, y.w, y.ok.mono hz₂⟩
    have hwL : w.supp ⊆ J ∪ ν '' L := supp_of_forces_legJ (hleg w t hw)
    obtain ⟨h1, h2⟩ := himg w y' hwL hc hb (ha ▸ hy.2)
    have h3 := hdec w t hw (E y') h1 h2
    refine ⟨y', ⟨hz₂, le_rfl⟩, ?_⟩
    cases t with
    | true => exact (Transport.forces_roMap_apply E M y').1 h3
    | false =>
      rw [Bool.cond_false, ← Transport.roMap_compl] at h3
      exact (Transport.forces_roMap_apply E Mᶜ y').1 h3
  refine ⟨fun a t => ?_, fun x => ?_, fun a => ?_, fun a => ?_⟩
  · -- members lie in `K`
    rw [le_iff_forall_forces]
    intro z hz
    obtain ⟨-, hA⟩ := forces_inf.1 hz
    refine forces_of_dense fun z₁ hz₁ => ?_
    obtain ⟨z₂, hz₂, w, ⟨hw, rfl⟩, hc, hb⟩ := hsup t a z hA z₁ hz₁
    exact ⟨z₂, hz₂, forces_inK_of_legal hβ0 hDJ hν hLD hJd hq (hleg w t hw) hc hb⟩
  · -- maximality
    rw [le_iff_forall_forces]
    intro z hz
    obtain ⟨hc, hx⟩ := forces_inf.1 hz
    refine forces_of_dense fun z₁ hz₁ => ?_
    obtain ⟨z₂, hz₂, hc₂⟩ := forces_condIn.1 hc z₁ hz₁
    let y : BK (Kc (J := J) hβγ L ν) := ⟨z₂, x, hx.mono (hz₂.trans hz₁)⟩
    obtain ⟨w, t, hw, z', hz', hz'c, hz'w⟩ := hpre (E y) hc₂
    let y' := E.symm z'
    have hy'y : y' ≤ y := by
      have := E.symm.monotone hz'
      rwa [OrderIso.symm_apply_apply] at this
    have hy'c : Cle γ y'.c.val.val.1 q := hz'c
    have hy'b : y'.c.val.val.2 ≤ w.restrict J := by
      show z'.val.val.2.restrict J ≤ w.restrict J
      exact Fac.restrict_mono hz'w
    have hy'a : y'.w ≤ KC.unrelab L ν w := by
      show KC.unrelab L ν (z'.val.val.2.restrict (ν '' L)) ≤ KC.unrelab L ν w
      refine KC.unrelab_le_of_fin fun s hs => ?_
      rw [Fac.restrict_fin, ite_eq_left ⟨s, hs, rfl⟩]
      exact hz'w.2 _
    have hA : y'.c ⊩ (⨆ (w' : Word) (_ : (w', t) ∈ 𝒬 ∧ KC.unrelab L ν w' = KC.unrelab L ν w),
        (BForm.meets {z : PB γ J | Cle γ z.val.val.1 q ∧ z.val.val.2 ≤ w'.restrict J}).val) :=
      forces_iSup_of w (forces_iSup_of ⟨hw, rfl⟩ (forces_iSup_ι.2 fun q₁ hq₁ =>
        ⟨q₁, le_rfl, y'.c, ⟨hy'c, hy'b⟩, hq₁⟩))
    have hK : y'.c ⊩ (Kc hβγ L ν).inK (x ∪ KC.unrelab L ν w) :=
      (KData.inK_anti (KC.le_union hy'y.2 hy'a)) y'.ok
    exact ⟨y'.c, hy'y.1.trans hz₂, forces_iSup_of (KC.unrelab L ν w)
      (forces_iSup_of t (forces_inf.2 ⟨hA, hK⟩))⟩
  · -- members with value `true` force `M`
    exact inf_le_right.trans fun q' hq' => hval true a q' hq'
  · -- members with value `false` force `Mᶜ`
    exact inf_le_right.trans fun q' hq' => hval false a q' hq'

end Decides

end Pair

end

end OCA
