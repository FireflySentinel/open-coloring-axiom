import OCA.Pair.Iso
import OCA.Pair.Map
import OCA.Construction.Perm.Spec

/-!
# Renaming the copies in the clique product (§6.4)

Let `u` be an admissible permutation fixing `J` pointwise.  It acts on `C_γ * S[J]` by
`(p, b) ↦ (u p, b)` (`pbMap`).  This automorphism carries

* the clique product `Kc ν` (factors at the nodes `ν t`) to `Kc (u ∘ ν)`
  (`roMap_Kc_inE`, `mapBits_Kc_pt`);
* the box values `boxK ν F` of a color `F` on `J ∪ ν L` to the box values of `uF`, through
  `C_γ * S[J ∪ ν L] ≃ C_γ * S[J ∪ u ν L]` (`forces_boxK_map`);
* hence `Γ(p, F)` to `Γ(p, uF)` and `P_a(F)` to `P_a(uF)` (`roMap_Gamma_Kc`, `roMap_inPa_Kc`),
  while codes on `J` keep their values (`roMap_meetsF_fixed`).

So a `B`-code naming a member of `Γ(p, F)` in `K` below `h` names the same member of `Γ(p, uF)` in
`K^u` below `u h` (`names_Gamma_map`), and avoiding all these codes is the hypothesis of Lemma 5.1
(`avoidGamma_of_codes`).
-/

namespace OCA

noncomputable section

namespace Pair

open Classical Transport

attribute [local instance] wordTop

/-! ## The action on `C_γ * S[J]` -/

section Action

variable {γ : Th} {J₁ J₂ : Set Node} {u : NodeEquiv}

theorem supp_map_subset (hJ : ∀ n, u.toEquiv n ∈ J₂ ↔ n ∈ J₁) {w : Word} (hw : w.supp ⊆ J₁) :
    (w.map u).supp ⊆ J₂ := by
  rw [Word.supp_map]
  rintro _ ⟨n, hn, rfl⟩
  exact (hJ n).2 (hw hn)

theorem supp_map_symm_subset (hJ : ∀ n, u.toEquiv n ∈ J₂ ↔ n ∈ J₁) {w : Word}
    (hw : w.supp ⊆ J₂) : (w.map u.symm).supp ⊆ J₁ := by
  rw [Word.supp_map]
  rintro _ ⟨n, hn, rfl⟩
  refine (hJ _).1 ?_
  show u.toEquiv (u.toEquiv.symm n) ∈ J₂
  rw [Equiv.apply_symm_apply]
  exact hw hn

/-- `C_γ * S[J₁] ≃ C_γ * S[J₂]`, `(p, w) ↦ (u p, u w)`, when `u` maps `J₁` onto `J₂`. -/
def pjMap (γ : Th) (hu : Relab u) (hJ : ∀ n, u.toEquiv n ∈ J₂ ↔ n ∈ J₁) :
    PJ (γ : WithTop Th) γ J₁ ≃o PJ (γ : WithTop Th) γ J₂ where
  toFun z := ⟨hu.pmap le_top le_top z.val, supp_map_subset hJ z.prop⟩
  invFun z := ⟨(hu.pmap le_top le_top).symm z.val, supp_map_symm_subset hJ z.prop⟩
  left_inv z := Subtype.ext ((hu.pmap le_top le_top).symm_apply_apply z.val)
  right_inv z := Subtype.ext ((hu.pmap le_top le_top).apply_symm_apply z.val)
  map_rel_iff' := (hu.pmap le_top le_top).le_iff_le

theorem pjMap_val (hu : Relab u) (hJ : ∀ n, u.toEquiv n ∈ J₂ ↔ n ∈ J₁)
    (z : PJ (γ : WithTop Th) γ J₁) :
    (pjMap γ hu hJ z).val.val = (z.val.val.1.map u, z.val.val.2.map u) := rfl

theorem pjMap_symm_val (hu : Relab u) (hJ : ∀ n, u.toEquiv n ∈ J₂ ↔ n ∈ J₁)
    (z : PJ (γ : WithTop Th) γ J₂) :
    ((pjMap γ hu hJ).symm z).val.val = (z.val.val.1.map u.symm, z.val.val.2.map u.symm) := rfl

theorem image_pjAtom (hu : Relab u) (hJ : ∀ n, u.toEquiv n ∈ J₂ ↔ n ∈ J₁) (w : Word) :
    pjMap γ hu hJ '' (pjAtom w) = pjAtom (w.map u) := by
  rw [OrderIso.image_eq_preimage_symm]
  ext z
  show z.val.val.2.map u.symm ≤ w ↔ z.val.val.2 ≤ w.map u
  rw [← Word.map_le_map u, Word.map_map_symm]

/-- The box statements of `F` are carried to those of `uF`. -/
theorem roMap_meetsF_pj (hu : Relab u) (hJ : ∀ n, u.toEquiv n ∈ J₂ ↔ n ∈ J₁) (F : CCode)
    (σ : Stem) :
    roMap (pjMap γ hu hJ) (meetsF pjAtom F σ).val = (meetsF pjAtom (F.map u) σ).val := by
  rw [← val_bmap, bmap_meetsF]
  show _ = (meetsF pjAtom (ColorCode.map (Word.map u) F) σ).val
  rw [val_meetsF_map]
  exact congrArg (fun f => (meetsF f F σ).val) (funext fun w => image_pjAtom hu hJ w)

variable {J : Set Node}

theorem fix_iff (hJ : ∀ n ∈ J, u.toEquiv n = n) (n : Node) : u.toEquiv n ∈ J ↔ n ∈ J := by
  constructor
  · intro h
    have := u.toEquiv.injective (hJ _ h)
    rwa [this] at h
  · intro h
    rwa [hJ n h]

/-- The automorphism `(p, b) ↦ (u p, b)` of `C_γ * S[J]`, `u` fixing `J` pointwise. -/
def pbMap (γ : Th) (hu : Relab u) (hJ : ∀ n ∈ J, u.toEquiv n = n) : PB γ J ≃o PB γ J :=
  pjMap γ hu (fix_iff hJ)

theorem word_map_fixed (hJ : ∀ n ∈ J, u.toEquiv n = n) {w : Word} (hw : w.supp ⊆ J) :
    w.map u = w := Word.map_eq_self u fun n hn => hJ n (hw hn)

theorem pbMap_val (hu : Relab u) (hJ : ∀ n ∈ J, u.toEquiv n = n) (z : PB γ J) :
    (pbMap γ hu hJ z).val.val = (z.val.val.1.map u, z.val.val.2) := by
  show (z.val.val.1.map u, z.val.val.2.map u) = _
  rw [word_map_fixed hJ z.prop]

/-- `⟦q ∈ H⟧` is carried to `⟦u q ∈ H⟧`. -/
theorem roMap_condIn (hu : Relab u) (hJ : ∀ n ∈ J, u.toEquiv n = n) (q : Cond) :
    roMap (pbMap γ hu hJ) (condIn γ J q) = condIn γ J (q.map u) := by
  rw [condIn, condIn, ← val_bmap, bmap_meets, OrderIso.image_eq_preimage_symm]
  congr 2
  ext z
  show Cle γ (z.val.val.1.map u.symm) q ↔ Cle γ z.val.val.1 (q.map u)
  rw [← hu.Cle_iff le_top, Cond.map_map_symm]

/-- Colors on `J` keep their box values. -/
theorem roMap_meetsF_fixed (hu : Relab u) (hJ : ∀ n ∈ J, u.toEquiv n = n) {W : CCode}
    (hW : W.nodes ⊆ J) (σ : Stem) :
    roMap (pbMap γ hu hJ) (meetsF pjAtom W σ).val = (meetsF pjAtom W σ).val := by
  rw [pbMap, roMap_meetsF_pj, CCode.map_eq_self u fun n hn => hJ n (hW hn)]

/-- Colors on `J` keep their points. -/
theorem roMap_memF_fixed (hu : Relab u) (hJ : ∀ n ∈ J, u.toEquiv n = n) {W : CCode}
    (hW : W.nodes ⊆ J) (x : ℕ → Bits (PB γ J)) :
    roMap (pbMap γ hu hJ) (memF pjAtom W x).val =
      (memF pjAtom W (fun i => mapBits (pbMap γ hu hJ) (x i))).val := by
  rw [val_memF_eq_memB, val_memF_eq_memB, roMap_memB]
  simp only [roMap_meetsF_fixed hu hJ hW]

end Action

/-! ## The clique product -/

section Clique

theorem image_pre {P Q : Type} [Preorder P] [Preorder Q] {π : P → Q} (E : P ≃o P) (E' : Q ≃o Q)
    (h : ∀ x, π (E x) = E' (π x)) (A : Set Q) : E '' L2.pre π A = L2.pre π (E' '' A) := by
  ext x
  constructor
  · rintro ⟨y, ⟨a, ha, hy⟩, rfl⟩
    exact ⟨E' a, ⟨a, ha, rfl⟩, by rw [h]; exact E'.monotone hy⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, hx⟩
    refine ⟨E.symm x, ⟨a, ha, ?_⟩, E.apply_symm_apply x⟩
    rw [← E'.le_iff_le, ← h, E.apply_symm_apply]
    exact hx

variable {γ β : Th} {J L : Set Node} {ν : Node → Node} {u : NodeEquiv} (hβγ : β < γ)

theorem projR_pbMap (hu : Relab u) (hJ : ∀ n ∈ J, u.toEquiv n = n) (z : PB γ J) :
    projR hβγ (pbMap γ hu hJ z) =
      hu.pmap (β := (β.succ : WithTop Th)) (β' := (β : WithTop Th)) le_top le_top
        (projR hβγ z) := by
  apply Fac.PT.ext'
  have hb : (z.val.val.2.below β).supp ⊆ J :=
    ((Fac.supp_restrict _ _).trans Set.inter_subset_left).trans z.prop
  rw [projR_val, pbMap_val]
  show (_, _) = ((z.val.val.1.restrict β.succ).map u, (z.val.val.2.below β).map u)
  rw [word_map_fixed hJ hb, Cond.restrict_map]

theorem roMap_Kc_inE (hu : Relab u) (hJ : ∀ n ∈ J, u.toEquiv n = n) (t : Node) (ξ : Om1) :
    roMap (pbMap γ hu hJ) ((Kc (J := J) hβγ L ν).inE t ξ) =
      (Kc (J := J) hβγ L (fun t => u.toEquiv (ν t))).inE t ξ := by
  show roMap _ (BForm.meets _).val = (BForm.meets _).val
  rw [← val_bmap, bmap_meets, image_pre _ _ (projR_pbMap hβγ hu hJ)]
  exact congrArg (fun A => (BForm.meets (L2.pre (projR hβγ) A)).val)
    (hu.filledAtom_image le_top le_top β (ν t) ξ)

theorem mapBits_Kc_pt (hu : Relab u) (hJ : ∀ n ∈ J, u.toEquiv n = n) (t : Node) (ξ : Om1) :
    mapBits (pbMap γ hu hJ) ((Kc (J := J) hβγ L ν).pt t ξ) =
      (Kc (J := J) hβγ L (fun t => u.toEquiv (ν t))).pt t ξ := by
  funext n b
  show pbMap γ hu hJ '' L2.pre _ _ = L2.pre _ _
  rw [image_pre _ _ (projR_pbMap hβγ hu hJ)]
  exact congrArg (L2.pre (projR hβγ))
    (congrFun (congrFun (hu.slotBits_map le_top le_top β (ν t) ξ) n) b)

/-! ### Box values of colors -/

variable {hβγ}

/-- The box values, in `B * Kc`, of a color `F` on `J ∪ ν L`. -/
def boxK (hβ0 : ¬ β.IsZero) (hDJ : Dlt β ⊆ J) (hν : Set.InjOn ν L) (hLD : ν '' L ⊆ D β)
    (hJd : DownClosed J) (hdisj : Disjoint J (ν '' L)) (F : CCode) (σ : Stem) :
    RO (BK (Kc (J := J) hβγ L ν)) :=
  (meetsF (kAtom (hβγ := hβγ) hβ0 hDJ hν hLD hJd hdisj) F σ).val

theorem forces_boxK (hβ0 : ¬ β.IsZero) (hDJ : Dlt β ⊆ J) (hν : Set.InjOn ν L)
    (hLD : ν '' L ⊆ D β) (hJd : DownClosed J) (hdisj : Disjoint J (ν '' L)) (F : CCode)
    (σ : Stem) (y : BK (Kc (J := J) hβγ L ν)) :
    y ⊩ boxK hβ0 hDJ hν hLD hJd hdisj F σ ↔
      bkcIso hβ0 hDJ hν hLD hJd hdisj y ⊩ (meetsF pjAtom F σ).val := by
  rw [← roMap_meetsF_kAtom (hβγ := hβγ) hβ0 hDJ hν hLD hJd hdisj, forces_roMap_apply]
  rfl

theorem relab_map (hν : Set.InjOn ν L) (a : KC) :
    (a.relab L ν).map u = a.relab L (fun t => u.toEquiv (ν t)) := by
  have hν' : Set.InjOn (fun t => u.toEquiv (ν t)) L := fun s hs t ht h =>
    hν hs ht (u.toEquiv.injective h)
  refine Fac.word_ext (fun i => rfl) fun r => ?_
  show (a.relab L ν).fin (u.toEquiv.symm r) = _
  by_cases h : ∃ t ∈ L, u.toEquiv (ν t) = r
  · obtain ⟨t, ht, rfl⟩ := h
    rw [Equiv.symm_apply_apply, KC.relab_fin_of_mem hν a ht]
    exact (KC.relab_fin_of_mem hν' a ht).symm
  · rw [KC.relab_fin_of_not a h, KC.relab_fin_of_not]
    rintro ⟨t, ht, h'⟩
    exact h ⟨t, ht, by rw [h', Equiv.apply_symm_apply]⟩

theorem injOn_map (hν : Set.InjOn ν L) : Set.InjOn (fun t => u.toEquiv (ν t)) L :=
  fun _ hs _ ht h => hν hs ht (u.toEquiv.injective h)

theorem image_map_subset_D (hu : Relab u) (hLD : ν '' L ⊆ D β) :
    (fun t => u.toEquiv (ν t)) '' L ⊆ D β := by
  rintro _ ⟨t, ht, rfl⟩
  exact (hu.mem_D_iff (WithTop.coe_lt_top β) _).2 (hLD ⟨t, ht, rfl⟩)

theorem disjoint_map (hJ : ∀ n ∈ J, u.toEquiv n = n) (hdisj : Disjoint J (ν '' L)) :
    Disjoint J ((fun t => u.toEquiv (ν t)) '' L) := by
  rw [Set.disjoint_left] at hdisj ⊢
  rintro _ hn ⟨t, ht, rfl⟩
  exact hdisj ((fix_iff hJ _).1 hn) ⟨t, ht, rfl⟩

theorem mem_union_map (hJ : ∀ n ∈ J, u.toEquiv n = n) (n : Node) :
    u.toEquiv n ∈ J ∪ (fun t => u.toEquiv (ν t)) '' L ↔ n ∈ J ∪ ν '' L := by
  refine or_congr (fix_iff hJ n) ⟨?_, ?_⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, u.toEquiv.injective h⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, rfl⟩

variable (hβ0 : ¬ β.IsZero) (hDJ : Dlt β ⊆ J) (hν : Set.InjOn ν L) (hLD : ν '' L ⊆ D β)
  (hJd : DownClosed J) (hdisj : Disjoint J (ν '' L)) (hu : Relab u)
  (hJ : ∀ n ∈ J, u.toEquiv n = n)

/-- The square `B * Kc ν ≃ C_γ * S[J ∪ ν L]`, `B * Kc (u ∘ ν) ≃ C_γ * S[J ∪ u ν L]` commutes with
the action of `u`. -/
theorem pjMap_bkcIso (y : BK (Kc (J := J) hβγ L ν))
    (y' : BK (Kc (J := J) hβγ L (fun t => u.toEquiv (ν t)))) (hc : pbMap γ hu hJ y.c = y'.c)
    (hw : y.w = y'.w) :
    pjMap γ hu (mem_union_map (L := L) (ν := ν) hJ) (bkcIso hβ0 hDJ hν hLD hJd hdisj y) =
      bkcIso hβ0 hDJ (injOn_map hν) (image_map_subset_D hu hLD) hJd (disjoint_map hJ hdisj) y' := by
  apply Subtype.ext
  apply Fac.PT.ext'
  have h1 : (y.c.val.val.1.map u, y.c.val.val.2) = y'.c.val.val := by
    rw [← pbMap_val hu hJ, hc]
  have h2 : y'.c.val.val.1 = y.c.val.val.1.map u := (congrArg Prod.fst h1).symm
  have h3 : y'.c.val.val.2 = y.c.val.val.2 := (congrArg Prod.snd h1).symm
  refine (pjMap_val hu _ _).trans (Eq.trans ?_ (bkcIso_val _ _ _ _ _ _ y').symm)
  rw [bkcIso_val, h2, h3, ← hw]
  dsimp only
  rw [Word.merge_map, relab_map hν, word_map_fixed hJ y.c.prop]

/-- The box values of `F` in `Kc ν` are carried to the box values of `uF` in `Kc (u ∘ ν)`. -/
theorem forces_boxK_map (F : CCode) (σ : Stem) (y : BK (Kc (J := J) hβγ L ν))
    (y' : BK (Kc (J := J) hβγ L (fun t => u.toEquiv (ν t)))) (hc : pbMap γ hu hJ y.c = y'.c)
    (hw : y.w = y'.w) :
    y ⊩ boxK hβ0 hDJ hν hLD hJd hdisj F σ ↔
      y' ⊩ boxK hβ0 hDJ (injOn_map hν) (image_map_subset_D hu hLD) hJd (disjoint_map hJ hdisj)
        (F.map u) σ := by
  refine (forces_boxK hβ0 hDJ hν hLD hJd hdisj F σ y).trans (Iff.trans ?_
    (forces_boxK hβ0 hDJ (injOn_map hν) (image_map_subset_D hu hLD) hJd (disjoint_map hJ hdisj)
      (F.map u) σ y').symm)
  rw [← pjMap_bkcIso hβ0 hDJ hν hLD hJd hdisj hu hJ y y' hc hw,
    ← roMap_meetsF_pj hu (mem_union_map (L := L) (ν := ν) hJ), forces_roMap_apply]

theorem forces_boxK_map' (F : CCode) (σ : Stem)
    (y : BK ((Kc (J := J) hβγ L ν).map (pbMap γ hu hJ)))
    (y' : BK (Kc (J := J) hβγ L (fun t => u.toEquiv (ν t)))) (hc : y.c = y'.c) (hw : y.w = y'.w) :
    y ⊩ roMap (bkMap (pbMap γ hu hJ) (Kc hβγ L ν)) (boxK hβ0 hDJ hν hLD hJd hdisj F σ) ↔
      y' ⊩ boxK hβ0 hDJ (injOn_map hν) (image_map_subset_D hu hLD) hJd (disjoint_map hJ hdisj)
        (F.map u) σ := by
  rw [forces_roMap]
  have h1 := bkMap_symm_c (pbMap γ hu hJ) (Kc (J := J) hβγ L ν) y
  have h2 := bkMap_symm_w (pbMap γ hu hJ) (Kc (J := J) hβγ L ν) y
  generalize (bkMap (pbMap γ hu hJ) (Kc (J := J) hβγ L ν)).symm y = y₀ at h1 h2 ⊢
  refine forces_boxK_map hβ0 hDJ hν hLD hJd hdisj hu hJ F σ y₀ y' ?_ (h2.trans hw)
  rw [h1, OrderIso.apply_symm_apply, hc]

/-- **`Γ(p, F)` in `K` is carried to `Γ(p, uF)` in `K^u`.** -/
theorem roMap_Gamma_Kc (d : Finset ℕ) (F : CCode) (p : KC) (j : Spec L) (σ : Stem) :
    roMap (pbMap γ hu hJ)
        (Gamma (Kc (J := J) hβγ L ν) d (boxK hβ0 hDJ hν hLD hJd hdisj F) p j σ) =
      Gamma (Kc (J := J) hβγ L (fun t => u.toEquiv (ν t))) d
        (boxK hβ0 hDJ (injOn_map hν) (image_map_subset_D hu hLD) hJd (disjoint_map hJ hdisj)
          (F.map u)) p j σ := by
  refine (roMap_Gamma (pbMap γ hu hJ) (Kc (J := J) hβγ L ν) d _ p j σ).trans ?_
  exact congrFun (Gamma_congr (L := L)
    (funext fun t => funext fun ξ => roMap_Kc_inE (L := L) (ν := ν) hβγ hu hJ t ξ)
    (funext fun t => funext fun ξ => mapBits_Kc_pt (L := L) (ν := ν) hβγ hu hJ t ξ) d _ _
    (fun σ y y' hc hw => forces_boxK_map' hβ0 hDJ hν hLD hJd hdisj hu hJ F σ y y' hc hw) p j) σ

/-- **`P_a(F)` in `K` is carried to `P_a(uF)` in `K^u`.** -/
theorem roMap_inPa_Kc (d : Finset ℕ) (F : CCode) (a : KC) (x : ℕ → Bits (PB γ J)) :
    roMap (pbMap γ hu hJ)
        (inPa (Kc (J := J) hβγ L ν) d (boxK hβ0 hDJ hν hLD hJd hdisj F) a x) =
      inPa (Kc (J := J) hβγ L (fun t => u.toEquiv (ν t))) d
        (boxK hβ0 hDJ (injOn_map hν) (image_map_subset_D hu hLD) hJd (disjoint_map hJ hdisj)
          (F.map u)) a (fun i => mapBits (pbMap γ hu hJ) (x i)) := by
  refine (roMap_inPa (pbMap γ hu hJ) (Kc (J := J) hβγ L ν) d _ a x).trans ?_
  exact inPa_congr (L := L)
    (funext fun t => funext fun ξ => roMap_Kc_inE (L := L) (ν := ν) hβγ hu hJ t ξ)
    (funext fun t => funext fun ξ => mapBits_Kc_pt (L := L) (ν := ν) hβγ hu hJ t ξ) d _ _
    (fun σ y y' hc hw => forces_boxK_map' hβ0 hDJ hν hLD hJd hdisj hu hJ F σ y y' hc hw) a _

/-- **The `B`-codes chosen for `Γ(p, F)` name `Γ(p, uF)` in `K^u`** (§6.4): if below `h` the code
`W` on `J` has the same points as the member `j` of `Γ(p, F)` in `Kc ν` (the form in which
`exists_tree_codes` gives codes), then below `u h` it has the same points as the member `j` of
`Γ(p, uF)` in `Kc (u ∘ ν)`. -/
theorem names_Gamma_map {W : CCode} (hW : W.nodes ⊆ J) {h : Cond} {d : Finset ℕ} {F : CCode}
    {p : KC} {j : Spec L}
    (hn : ∀ x : ℕ → Bits (PB γ J), condIn γ J h ⊓ (memF pjAtom W x).val =
      condIn γ J h ⊓ memB d
        (Gamma (Kc (J := J) hβγ L ν) d (boxK hβ0 hDJ hν hLD hJd hdisj F) p j) x)
    (x : ℕ → Bits (PB γ J)) :
    condIn γ J (h.map u) ⊓ (memF pjAtom W x).val =
      condIn γ J (h.map u) ⊓ memB d (Gamma (Kc (J := J) hβγ L (fun t => u.toEquiv (ν t))) d
        (boxK hβ0 hDJ (injOn_map hν) (image_map_subset_D hu hLD) hJd (disjoint_map hJ hdisj)
          (F.map u)) p j) x := by
  have hx : (fun i => mapBits (pbMap γ hu hJ) (mapBits (pbMap γ hu hJ).symm (x i))) = x := by
    funext i n b
    show pbMap γ hu hJ '' ((pbMap γ hu hJ).symm '' x i n b) = x i n b
    ext z
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rwa [OrderIso.apply_symm_apply]
    · exact fun hz => ⟨_, ⟨z, hz, rfl⟩, OrderIso.apply_symm_apply _ z⟩
  have e := congrArg (roMap (pbMap γ hu hJ)) (hn fun i => mapBits (pbMap γ hu hJ).symm (x i))
  rw [roMap_inf, roMap_inf, roMap_condIn, roMap_memF_fixed hu hJ hW, roMap_memB, hx] at e
  refine e.trans (congrArg (fun N => condIn γ J (h.map u) ⊓ memB d N x) (funext fun σ => ?_))
  exact roMap_Gamma_Kc hβ0 hDJ hν hLD hJd hdisj hu hJ d F p j σ

/-- **The translated antichains give the same pairs** (§6.4): the family obtained in `K^u` from the
translation by `u` of the words of `𝒬` is the family obtained in `K` from `𝒬`.  Applied to the
two maps `u`, `ρ` fixing `J`, the deciding families of `K^u` and `K^ρ` are equal, as (10) needs. -/
theorem decFam_map (hJ : ∀ n ∈ J, u.toEquiv n = n) (q : Cond) (𝒬 : Set (Word × Bool)) :
    decFam γ J L (fun t => u.toEquiv (ν t)) q ((fun wt => (wt.1.map u, wt.2)) '' 𝒬) =
      decFam γ J L ν q 𝒬 := by
  have h1 : ∀ w : Word, KC.unrelab L (fun t => u.toEquiv (ν t)) (w.map u) = KC.unrelab L ν w := by
    intro w
    refine KC.ext (funext fun t => ?_)
    show (if t ∈ L then w.fin (u.toEquiv.symm (u.toEquiv (ν t))) else ∅) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have h2 : ∀ w : Word, (w.map u).restrict J = w.restrict J := by
    intro w
    have hi : u.toEquiv '' J = J := by
      ext n
      constructor
      · rintro ⟨m, hm, rfl⟩
        rwa [hJ m hm]
      · exact fun hn => ⟨n, hn, hJ n hn⟩
    have h := Word.restrict_map u w J
    rw [hi, word_map_fixed hJ (Fac.supp_restrict_subset w J)] at h
    exact h.symm
  funext ⟨a, t⟩
  unfold decFam
  apply le_antisymm
  · refine iSup₂_le ?_
    rintro _ ⟨⟨⟨w, t'⟩, hw, he⟩, ha⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [h2]
    exact le_iSup₂_of_le w ⟨hw, (h1 w).symm.trans ha⟩ le_rfl
  · refine iSup₂_le fun w hw => ?_
    refine le_iSup₂_of_le (w.map u) ⟨⟨(w, t), hw.1, rfl⟩, (h1 w).trans hw.2⟩ ?_
    rw [h2]

end Clique

/-! ## The hypothesis of Lemma 5.1 from codes -/

/-- If below `q` the codes `W p j` have the same points as the members of the families `Γ(p, F)`,
`p` with indices below `η`, and `z` forces that the tuple `x` misses each of them, then `z` forces
the hypothesis of Lemma 5.1. -/
theorem avoidGamma_of_codes {γ : Th} {J : Set Node} {K : KData (PB γ J)} {d : Finset ℕ}
    {M : Stem → RO (BK K)} {η : Om1} {x : ℕ → Bits (PB γ J)} {q : Cond}
    (W : KC → Spec K.L → CCode)
    (hn : ∀ p j, LowRoot K.L η p → condIn γ J q ⊓ (memF pjAtom (W p j) x).val =
      condIn γ J q ⊓ memB d (Gamma K d M p j) x)
    {z : PB γ J} (hz : z ⊩ condIn γ J q)
    (hx : ∀ p j, LowRoot K.L η p → z ⊩ (memF pjAtom (W p j) x).valᶜ) :
    z ⊩ avoidGamma K d M η x := by
  refine forces_iInf.2 fun p => forces_iInf.2 fun hp => forces_iInf.2 fun j =>
    forces_compl.2 fun z' hz' hm => ?_
  have h1 : z' ⊩ condIn γ J q ⊓ memB d (Gamma K d M p j) x :=
    forces_inf.2 ⟨hz.mono hz', hm⟩
  rw [← hn p j hp] at h1
  exact forces_compl.1 (hx p j hp) z' hz' (forces_inf.1 h1).2

end Pair

end

end OCA
