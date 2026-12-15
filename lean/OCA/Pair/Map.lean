import OCA.Pair.Basic
import OCA.Construction.Unfold

/-!
# Transport of the clique product along an isomorphism of the base

For `e : Q ≃o Q'` and the data `K` of a clique product over `Q`, `K.map e` is the same data read in
`Q'` (same labels, the names `⟦ξ ∈ E_t⟧` and `w_{t,ξ}` transported).  `bkMap e K` is the induced
isomorphism `B * K ≃ B' * K'`.  All the objects of §5 — `⟦a ∈ K⟧`, `⟦a ⊩_K φ⟧`, `P_a^K(F)`,
`Γ(p, F)` and the hypothesis of Lemma 5.1 — are carried to the corresponding objects.  In §6.4 this
gives "the `B`-codes chosen in §6.1 name the family `Γ(p, uF)` in `K^u`".
-/

namespace OCA

noncomputable section

namespace Pair

open Classical Transport

/-! ## Boolean values -/

section Values

variable {P P' : Type} [Preorder P] [Preorder P'] (e : P ≃o P')

theorem roMap_ofProp (h : Prop) : roMap e (RO.ofProp h : RO P) = RO.ofProp h :=
  RO.ext_forces fun q => by rw [forces_roMap, forces_ofProp, forces_ofProp]

theorem roMap_adjF_val (x x' : Bits P) :
    roMap e (adjF x x').val = (adjF (mapBits e x) (mapBits e x')).val := by
  rw [← val_bmap, bmap_adjF]

theorem roMap_bitF_val (x : Bits P) (n : ℕ) (v : Fin 3) :
    roMap e (bitF x n v).val = (bitF (mapBits e x) n v).val := by
  rw [← val_bmap, bmap_bitF]

theorem roMap_tupleStemF_val (x : ℕ → Bits P) (d : Finset ℕ) (m : ℕ) (ρ : LevelStem d m) :
    roMap e (tupleStemF x d m ρ).val = (tupleStemF (fun i => mapBits e (x i)) d m ρ).val := by
  rw [← val_bmap, bmap_tupleStemF]

theorem roMap_memB (d : Finset ℕ) (N : Stem → RO P) (x : ℕ → Bits P) :
    roMap e (memB d N x) = memB d (fun σ => roMap e (N σ)) (fun i => mapBits e (x i)) := by
  simp only [memB, roMap_iInf, roMap_iSup, roMap_inf, roMap_tupleStemF_val]

theorem roMap_interMeets (d : Finset ℕ) (N₁ N₂ : Stem → RO P) (σ : Stem) :
    roMap e (interMeets d N₁ N₂ σ) =
      interMeets d (fun τ => roMap e (N₁ τ)) (fun τ => roMap e (N₂ τ)) σ := by
  simp only [interMeets, roMap_iInf, roMap_iSup, roMap_inf]

theorem roMap_inBox (y : Bits P) (s : List (Fin 3)) :
    roMap e (inBox y s) = inBox (mapBits e y) s := by
  simp only [inBox, roMap_iInf, roMap_bitF_val]

end Values

/-! ## The transported data -/

variable {Q Q' : Type} [Preorder Q] [Preorder Q'] (e : Q ≃o Q') (K : KData Q)

/-- The data `K` read in `Q'`. -/
def KData.map : KData Q' where
  L := K.L
  inE t ξ := roMap e (K.inE t ξ)
  pt t ξ := mapBits e (K.pt t ξ)

theorem roMap_cliq (a : KC) : roMap e (K.cliq a) = (K.map e).cliq a := by
  simp only [KData.cliq, KData.map, roMap_iInf, roMap_inf, roMap_adjF_val]

theorem roMap_inK (a : KC) : roMap e (K.inK a) = (K.map e).inK a := by
  simp only [KData.inK, roMap_iSup, roMap_cliq]
  rfl

theorem forces_map_inK {q : Q} {a : KC} : e q ⊩ (K.map e).inK a ↔ q ⊩ K.inK a := by
  rw [← roMap_inK, forces_roMap_apply]

theorem BK.ext' {K : KData Q} {x y : BK K} (hc : x.c = y.c) (hw : x.w = y.w) : x = y := by
  obtain ⟨c, w, ok⟩ := x
  obtain ⟨c', w', ok'⟩ := y
  dsimp only at hc hw
  subst hc hw
  rfl

/-- `B * K ≃ B' * K'`, `(q, a) ↦ (e q, a)`. -/
def bkMap : BK K ≃o BK (K.map e) where
  toFun x := ⟨e x.c, x.w, (forces_map_inK e K).2 x.ok⟩
  invFun y := ⟨e.symm y.c, y.w, (forces_map_inK e K).1 (by
    rw [OrderIso.apply_symm_apply]; exact y.ok)⟩
  left_inv x := BK.ext' (e.symm_apply_apply x.c) rfl
  right_inv y := BK.ext' (e.apply_symm_apply y.c) rfl
  map_rel_iff' := ⟨fun h => ⟨e.le_iff_le.1 h.1, h.2⟩, fun h => ⟨e.le_iff_le.2 h.1, h.2⟩⟩

@[simp] theorem bkMap_c (x : BK K) : (bkMap e K x).c = e x.c := rfl

@[simp] theorem bkMap_w (x : BK K) : (bkMap e K x).w = x.w := rfl

@[simp] theorem bkMap_symm_c (y : BK (K.map e)) : ((bkMap e K).symm y).c = e.symm y.c := rfl

@[simp] theorem bkMap_symm_w (y : BK (K.map e)) : ((bkMap e K).symm y).w = y.w := rfl

theorem roMap_kForces (a : KC) (φ : RO (BK K)) :
    roMap e (kForces K a φ) = kForces (K.map e) a (roMap (bkMap e K) φ) := by
  refine RO.ext_forces fun q' => ?_
  rw [forces_roMap, forces_kForces, forces_kForces]
  constructor
  · intro H r hr hrK
    rw [forces_roMap]
    exact H (e.symm r) (e.symm.monotone hr) ((bkMap e K).symm ⟨r, a, hrK⟩).ok
  · intro H q hq hqK
    have hq' : e q ≤ q' := by
      have := e.monotone hq
      rwa [OrderIso.apply_symm_apply] at this
    have h1 := H (e q) hq' ((forces_map_inK e K).2 hqK)
    exact (forces_roMap_apply (bkMap e K) φ ⟨q, a, hqK⟩).1 h1

theorem roMap_inPa (d : Finset ℕ) (M : Stem → RO (BK K)) (a : KC) (x : ℕ → Bits Q) :
    roMap e (inPa K d M a x) =
      inPa (K.map e) d (fun σ => roMap (bkMap e K) (M σ)) a (fun i => mapBits e (x i)) := by
  simp only [inPa, roMap_memB, roMap_kForces]

theorem roMap_conform (a p : KC) (ℓ : PList K.L) :
    roMap e (conform K a p ℓ) = conform (K.map e) a p ℓ := by
  simp only [conform, roMap_iSup, roMap_iInf, roMap_inBox]
  rfl

theorem roMap_conf (p : KC) (j : Spec K.L) (a b : KC) :
    roMap e (conf K p j a b) = conf (K.map e) p j a b := by
  simp only [conf, roMap_iSup, roMap_inf, roMap_inK, roMap_conform]
  rfl

/-- `Γ(p, F)` is carried to `Γ(p, F')`, with the same specifications. -/
theorem roMap_Gamma (d : Finset ℕ) (M : Stem → RO (BK K)) (p : KC) (j : Spec K.L) (σ : Stem) :
    roMap e (Gamma K d M p j σ) =
      Gamma (K.map e) d (fun σ => roMap (bkMap e K) (M σ)) p j σ := by
  simp only [Gamma, roMap_iSup, roMap_inf, roMap_conf, roMap_interMeets, roMap_kForces]

/-- The hypothesis of Lemma 5.1 is carried to the hypothesis for the transported data. -/
theorem roMap_avoidGamma (d : Finset ℕ) (M : Stem → RO (BK K)) (η : Om1) (x : ℕ → Bits Q) :
    roMap e (avoidGamma K d M η x) =
      avoidGamma (K.map e) d (fun σ => roMap (bkMap e K) (M σ)) η (fun i => mapBits e (x i)) := by
  simp only [avoidGamma, roMap_iInf, roMap_compl, roMap_memB, roMap_Gamma]
  rfl

/-! ## Data given by equal names

`K.map e` is often equal, but not by definition, to data given in another way with the same
labels.  Box values over the two products correspond when they are forced by the same pairs. -/

section Congr

variable {L : Set Node} {inE inE' : Node → Om1 → RO Q} {pt pt' : Node → Om1 → Bits Q}

theorem Gamma_congr (hE : inE = inE') (hpt : pt = pt') (d : Finset ℕ)
    (M : Stem → RO (BK (⟨L, inE, pt⟩ : KData Q))) (M' : Stem → RO (BK (⟨L, inE', pt'⟩ : KData Q)))
    (hM : ∀ σ y y', y.c = y'.c → y.w = y'.w → (y ⊩ M σ ↔ y' ⊩ M' σ)) (p : KC) (j : Spec L) :
    Gamma (⟨L, inE, pt⟩ : KData Q) d M p j = Gamma (⟨L, inE', pt'⟩ : KData Q) d M' p j := by
  subst hE hpt
  have : M = M' := funext fun σ => RO.ext_forces fun y => hM σ y y rfl rfl
  rw [this]

theorem inPa_congr (hE : inE = inE') (hpt : pt = pt') (d : Finset ℕ)
    (M : Stem → RO (BK (⟨L, inE, pt⟩ : KData Q))) (M' : Stem → RO (BK (⟨L, inE', pt'⟩ : KData Q)))
    (hM : ∀ σ y y', y.c = y'.c → y.w = y'.w → (y ⊩ M σ ↔ y' ⊩ M' σ)) (a : KC)
    (x : ℕ → Bits Q) :
    inPa (⟨L, inE, pt⟩ : KData Q) d M a x = inPa (⟨L, inE', pt'⟩ : KData Q) d M' a x := by
  subst hE hpt
  have : M = M' := funext fun σ => RO.ext_forces fun y => hM σ y y rfl rfl
  rw [this]

end Congr

end Pair

end

end OCA
