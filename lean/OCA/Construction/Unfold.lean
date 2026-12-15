import OCA.Construction.Stage

/-!
# Unfolding the recursion of §3

The stages `spec ξ` are defined by well-founded recursion: `spec ξ` is `buildLayer` applied to the
history truncated below `ξ`.  This file proves that every derived object (`nodesBelow`, `Cset`,
`Rle`, `inS`, `cliqueVal`, the two-step preorders `PT`, `posLegal`, `posRules`, `posLe` and
`buildLayer` itself) at a stage only depends on the stages below it, and deduces the unfolding
`spec ξ = buildLayer spec ξ` together with explicit descriptions of `(spec ξ).nodes`,
`(spec ξ).legal` and `(spec ξ).le` at stage `0` and at the positive stages, and of the clique
valuation `cliqueVal spec`.

The objects `CT H α` and `PT H cv α β` are types depending on the history `H`; two histories that
agree below `α` give order-isomorphic (not equal) types.  Locality of the forcing statements is
proved by transporting regular open sets and Boolean formulas along such isomorphisms
(`Transport.roMap`, `Transport.bmap`).
-/

namespace OCA

open Classical

noncomputable section

/-! ## Stages -/

namespace Th

theorem rank_lt_rank {ξ η : Th} : ξ.rank < η.rank ↔ ξ < η :=
  Ordinal.typein_lt_typein (α := θc.ord.ToType) (· < ·)

theorem rank_le_rank {ξ η : Th} : ξ.rank ≤ η.rank ↔ ξ ≤ η := by
  rw [← not_lt, ← not_lt, rank_lt_rank]

theorem rank_injective : Function.Injective Th.rank :=
  Ordinal.typein_injective (α := θc.ord.ToType) (· < ·)

theorem rank_ofRank (o : Ordinal.{0}) (h : o < θc.ord) : (Th.ofRank o h).rank = o :=
  Ordinal.typein_enum _ _

theorem rank_zero : Th.zero.rank = 0 := rank_ofRank _ _

theorem rank_succ (γ : Th) : γ.succ.rank = Order.succ γ.rank := rank_ofRank _ _

/-- `γ < γ + 1`. -/
theorem lt_succ (γ : Th) : γ < γ.succ := by
  rw [← rank_lt_rank, rank_succ]
  exact Order.lt_succ _

/-- `η < γ + 1 ↔ η ≤ γ`. -/
theorem lt_succ_iff {η γ : Th} : η < γ.succ ↔ η ≤ γ := by
  rw [← rank_lt_rank, rank_succ, Order.lt_succ_iff, rank_le_rank]

/-- `η < γ → η + 1 ≤ γ`. -/
theorem succ_le_of_lt {η γ : Th} (h : η < γ) : η.succ ≤ γ := by
  rw [← rank_le_rank, rank_succ, Order.succ_le_iff, rank_lt_rank]
  exact h

theorem succ_le_succ_iff {η γ : Th} : η.succ ≤ γ.succ ↔ η ≤ γ := by
  rw [← rank_le_rank, rank_succ, rank_succ, Order.succ_le_succ_iff, rank_le_rank]

theorem succ_injective : Function.Injective Th.succ := fun a b h => by
  apply rank_injective
  have := congrArg Th.rank h
  rw [rank_succ, rank_succ] at this
  exact Order.succ_injective this

theorem zero_le (ξ : Th) : Th.zero ≤ ξ := by
  rw [← rank_le_rank, rank_zero]
  exact _root_.zero_le

theorem succ_ne_zero (γ : Th) : γ.succ ≠ Th.zero := by
  intro h
  have := congrArg Th.rank h
  rw [rank_succ, rank_zero] at this
  exact Order.succ_ne_bot _ this

/-- Stage `0` is the Cohen stage. -/
theorem isZero_zero : Th.zero.IsZero := rfl

theorem isZero_iff {ξ : Th} : ξ.IsZero ↔ ξ = Th.zero := Iff.rfl

/-- Successor stages are positive. -/
theorem not_isZero_succ (γ : Th) : ¬ γ.succ.IsZero := succ_ne_zero γ

/-- A positive stage lies above stage `0`. -/
theorem zero_lt_of_not_isZero {ξ : Th} (h : ¬ ξ.IsZero) : Th.zero < ξ :=
  lt_of_le_of_ne (zero_le ξ) (Ne.symm h)

/-- Stages above another stage are positive. -/
theorem not_isZero_of_lt {η ξ : Th} (h : η < ξ) : ¬ ξ.IsZero := by
  intro h0
  rw [isZero_iff] at h0
  subst h0
  exact absurd (zero_le η) (not_le.2 h)

/-- Coercion to `WithTop`. -/
theorem coe_lt_coe {η ξ : Th} : (η : WithTop Th) < ξ ↔ η < ξ := WithTop.coe_lt_coe

theorem coe_le_coe {η ξ : Th} : (η : WithTop Th) ≤ ξ ↔ η ≤ ξ := WithTop.coe_le_coe

/-- `η < γ + 1` in `WithTop Th`. -/
theorem coe_lt_succ_iff {η γ : Th} : (η : WithTop Th) < (γ.succ : WithTop Th) ↔ η ≤ γ := by
  rw [coe_lt_coe, lt_succ_iff]

/-- `ρ < β → ρ + 1 ≤ β` in `WithTop Th`. -/
theorem succ_le_of_coe_lt {ρ : Th} {β : WithTop Th} (h : (ρ : WithTop Th) < β) :
    (ρ.succ : WithTop Th) ≤ β := by
  cases β with
  | top => exact le_top
  | coe β => exact coe_le_coe.2 (succ_le_of_lt (coe_lt_coe.1 h))

end Th

/-! ## Nodes of a stage -/

/-- The nodes computed at the stage `ξ` lie at the stage `ξ`. -/
theorem mem_layerNodes_layer {H : Th → LayerSpec} {ξ : Th} {n : Node}
    (h : n ∈ layerNodes H ξ) : n.layer = ξ := by
  unfold layerNodes at h
  split_ifs at h with h0
  · obtain ⟨i, rfl⟩ := h
    exact h0.symm
  · obtain ⟨j, i, rfl, -⟩ := h
    rfl

/-- `D(ξ)` as computed by `buildLayer`. -/
theorem buildLayer_nodes (H : Th → LayerSpec) (ξ : Th) :
    (buildLayer H ξ).nodes = layerNodes H ξ := rfl

/-- Legality at the stage `ξ` as computed by `buildLayer`. -/
theorem buildLayer_legal (H : Th → LayerSpec) (ξ : Th) (x : Datum) :
    (buildLayer H ξ).legal x =
      if ξ.IsZero then {p | p ∈ Cset H ξ ∧ x = Datum.empty}
      else posLegal H ξ (layerNodes H ξ) x := rfl

/-- The strengthening relation at the stage `ξ` as computed by `buildLayer`. -/
theorem buildLayer_le (H : Th → LayerSpec) (ξ : Th) (x' x : Datum) :
    (buildLayer H ξ).le x' x = if ξ.IsZero then Cset H ξ else posLe H ξ x' x := rfl

/-- Extensionality of the data of a stage. -/
theorem LayerSpec.ext' {s t : LayerSpec} (h1 : s.nodes = t.nodes) (h2 : s.legal = t.legal)
    (h3 : s.le = t.le) : s = t := by
  cases s
  cases t
  simp only at h1 h2 h3
  subst h1 h2 h3
  rfl

/-! ## Transport along order isomorphisms -/

namespace Transport

section Bmap

variable {P P' : Type}

/-- `BForm` transported along a map: atoms are replaced by their images. -/
def bmap (f : P → P') : BForm P → BForm P'
  | .meets A => .meets (f '' A)
  | .not φ => .not (bmap f φ)
  | .iInf φ => .iInf fun n => bmap f (φ n)
  | .iSup φ => .iSup fun n => bmap f (φ n)

@[simp] theorem bmap_meets (f : P → P') (A : Set P) :
    bmap f (.meets A) = .meets (f '' A) := rfl
@[simp] theorem bmap_not (f : P → P') (φ : BForm P) :
    bmap f (.not φ) = .not (bmap f φ) := rfl
@[simp] theorem bmap_iInf (f : P → P') (φ : ℕ → BForm P) :
    bmap f (.iInf φ) = .iInf fun n => bmap f (φ n) := rfl
@[simp] theorem bmap_iSup (f : P → P') (φ : ℕ → BForm P) :
    bmap f (.iSup φ) = .iSup fun n => bmap f (φ n) := rfl

/-- Transport of bit atoms. -/
def mapBits (f : P → P') (x : Bits P) : Bits P' := fun n b => f '' x n b

end Bmap

variable {P P' : Type} [Preorder P] [Preorder P']

/-- A regular open set transported along an order isomorphism. -/
def roMap (e : P ≃o P') (φ : RO P) : RO P' where
  carrier := e.symm ⁻¹' φ.carrier
  isRegular :=
    { down := fun p q hp hqp => φ.isRegular.down hp (e.symm.monotone hqp)
      dense := fun p hp => φ.isRegular.dense _ fun q hq => by
        obtain ⟨r, hr, hrs⟩ := hp (e q) (by simpa using e.monotone hq)
        refine ⟨e.symm r, ?_, hrs⟩
        have := e.symm.monotone hr
        simpa using this }

theorem forces_roMap (e : P ≃o P') (φ : RO P) (q : P') :
    q ⊩ roMap e φ ↔ e.symm q ⊩ φ := Iff.rfl

theorem forces_roMap_apply (e : P ≃o P') (φ : RO P) (p : P) :
    e p ⊩ roMap e φ ↔ p ⊩ φ := by
  rw [forces_roMap, OrderIso.symm_apply_apply]

/-- `∀ q ≤ p'` in `P'` is `∀ q ≤ e.symm p'` in `P`. -/
theorem forall_le_iff (e : P ≃o P') (p : P') (Q : P' → Prop) :
    (∀ q ≤ p, Q q) ↔ ∀ q ≤ e.symm p, Q (e q) := by
  constructor
  · intro h q hq
    exact h _ (by simpa using e.monotone hq)
  · intro h q hq
    have := h (e.symm q) (e.symm.monotone hq)
    simpa using this

theorem exists_le_iff (e : P ≃o P') (p : P') (Q : P' → Prop) :
    (∃ q ≤ p, Q q) ↔ ∃ q ≤ e.symm p, Q (e q) := by
  constructor
  · rintro ⟨q, hq, hQ⟩
    exact ⟨e.symm q, e.symm.monotone hq, by simpa using hQ⟩
  · rintro ⟨q, hq, hQ⟩
    exact ⟨e q, by simpa using e.monotone hq, hQ⟩

theorem roMap_iInf (e : P ≃o P') {ι : Sort*} (φ : ι → RO P) :
    roMap e (⨅ i, φ i) = ⨅ i, roMap e (φ i) :=
  RO.ext_forces fun q => by simp only [forces_roMap, forces_iInf]

theorem roMap_inf (e : P ≃o P') (φ ψ : RO P) : roMap e (φ ⊓ ψ) = roMap e φ ⊓ roMap e ψ :=
  RO.ext_forces fun q => by simp only [forces_roMap, forces_inf]

theorem roMap_compl (e : P ≃o P') (φ : RO P) : roMap e φᶜ = (roMap e φ)ᶜ :=
  RO.ext_forces fun q => by
    rw [forces_roMap, forces_compl, forces_compl, forall_le_iff e q]
    simp only [forces_roMap, OrderIso.symm_apply_apply]

theorem roMap_iSup (e : P ≃o P') {ι : Sort*} (φ : ι → RO P) :
    roMap e (⨆ i, φ i) = ⨆ i, roMap e (φ i) :=
  RO.ext_forces fun q => by
    rw [forces_roMap, forces_iSup, forces_iSup, forall_le_iff e q]
    refine forall_congr' fun r => imp_congr_right fun _ => ?_
    rw [exists_le_iff e (e r)]
    simp only [forces_roMap, OrderIso.symm_apply_apply]

theorem roMap_bot (e : P ≃o P') : roMap e (⊥ : RO P) = ⊥ :=
  RO.ext_forces fun q => by
    simp only [forces_roMap]
    exact ⟨fun h => (not_forces_bot _ h).elim, fun h => (not_forces_bot _ h).elim⟩

theorem roMap_top (e : P ≃o P') : roMap e (⊤ : RO P) = ⊤ :=
  RO.ext_forces fun q => by simp only [forces_roMap, forces_top]

theorem roMap_reg (e : P ≃o P') (s : Set P) : roMap e (RO.reg s) = RO.reg (e '' s) :=
  RO.ext_forces fun q => by
    rw [forces_roMap, forces_reg, forces_reg, forall_le_iff e q]
    refine forall_congr' fun r => imp_congr_right fun _ => ?_
    rw [exists_le_iff e (e r)]
    simp only [OrderIso.symm_apply_apply]
    constructor
    · rintro ⟨u, hu, t, ht, hut⟩
      exact ⟨u, hu, e t, ⟨t, ht, rfl⟩, e.monotone hut⟩
    · rintro ⟨u, hu, t', ⟨t, ht, rfl⟩, hut⟩
      exact ⟨u, hu, t, ht, by simpa using hut⟩

theorem roMap_ι (e : P ≃o P') (p : P) : roMap e (ι p) = ι (e p) := by
  unfold ι
  rw [roMap_reg]
  congr 1
  ext q
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact e.monotone hq
  · intro hq
    exact ⟨e.symm q, by simpa using e.symm.monotone hq, by simp⟩

/-- The value of a transported formula is the transported value. -/
theorem val_bmap (e : P ≃o P') (φ : BForm P) : (bmap e φ).val = roMap e φ.val := by
  induction φ with
  | meets A =>
    rw [bmap_meets, BForm.val_meets, BForm.val_meets, iSup_image]
    simp only [roMap_iSup, roMap_ι]
  | not φ ih => rw [bmap_not, BForm.val_not, BForm.val_not, ih, roMap_compl]
  | iInf φ ih =>
    rw [bmap_iInf, BForm.val_iInf, BForm.val_iInf, roMap_iInf]
    simp only [ih]
  | iSup φ ih =>
    rw [bmap_iSup, BForm.val_iSup, BForm.val_iSup, roMap_iSup]
    simp only [ih]

/-! ### Naturality of the code statements -/

section Codes

omit [Preorder P] [Preorder P']
variable (f : P → P')

theorem bmap_top : bmap f (BF.top : BForm P) = BF.top := by
  simp [BF.top, bmap]

theorem bmap_bot : bmap f (BF.bot : BForm P) = BF.bot := by
  simp [BF.bot]

theorem bmap_and (φ ψ : BForm P) : bmap f (BF.and φ ψ) = BF.and (bmap f φ) (bmap f ψ) := by
  simp only [BF.and, bmap_iInf]
  congr 1
  funext n
  split_ifs <;> rfl

theorem bmap_or (φ ψ : BForm P) : bmap f (BF.or φ ψ) = BF.or (bmap f φ) (bmap f ψ) := by
  simp only [BF.or, bmap_iSup]
  congr 1
  funext n
  split_ifs <;> rfl

theorem bmap_imp (φ ψ : BForm P) : bmap f (BF.imp φ ψ) = BF.imp (bmap f φ) (bmap f ψ) := by
  simp only [BF.imp, bmap_or, bmap_not]

theorem bmap_iff (φ ψ : BForm P) : bmap f (BF.iff φ ψ) = BF.iff (bmap f φ) (bmap f ψ) := by
  simp only [BF.iff, bmap_and, bmap_imp]

theorem bmap_ofProp (h : Prop) : bmap f (BF.ofProp h : BForm P) = BF.ofProp h := by
  unfold BF.ofProp
  split_ifs
  · exact bmap_top f
  · exact bmap_bot f

theorem bmap_bigAnd {ι : Type} [Countable ι] (g : ι → BForm P) :
    bmap f (BF.bigAnd g) = BF.bigAnd fun i => bmap f (g i) := by
  unfold BF.bigAnd
  rw [bmap_iInf]
  congr 1
  funext n
  split
  · rfl
  · exact bmap_top f

theorem bmap_bigOr {ι : Type} [Countable ι] (g : ι → BForm P) :
    bmap f (BF.bigOr g) = BF.bigOr fun i => bmap f (g i) := by
  unfold BF.bigOr
  rw [bmap_iSup]
  congr 1
  funext n
  split
  · rfl
  · exact bmap_bot f

theorem bmap_bitF (x : Bits P) (n : ℕ) (v : Fin 3) :
    bmap f (bitF x n v) = bitF (mapBits f x) n v := by
  unfold bitF
  split_ifs <;> simp only [bmap_and, bmap_not, bmap_meets, mapBits]

theorem bmap_eqF (x x' : Bits P) : bmap f (eqF x x') = eqF (mapBits f x) (mapBits f x') := by
  simp only [eqF, bmap_iInf, bmap_bigOr, bmap_and, bmap_bitF]

theorem bmap_adjF (x x' : Bits P) : bmap f (adjF x x') = adjF (mapBits f x) (mapBits f x') := by
  simp only [adjF, bmap_iSup, bmap_or, bmap_and, bmap_bitF]

theorem bmap_tupleStemF (x : ℕ → Bits P) (d : Finset ℕ) (m : ℕ) (ρ : LevelStem d m) :
    bmap f (tupleStemF x d m ρ) = tupleStemF (fun i => mapBits f (x i)) d m ρ := by
  simp only [tupleStemF, bmap_bigAnd, bmap_bitF]

variable {W : Type} (atom : W → Set P)

theorem mapBits_bits (y : PtCode W) :
    mapBits f (y.bits atom) = y.bits (fun w => f '' atom w) := by
  funext n b
  simp only [mapBits, PtCode.bits, Set.image_iUnion₂]

theorem bmap_anyIn (S : Set W) : bmap f (anyIn atom S) = anyIn (fun w => f '' atom w) S := by
  simp only [anyIn, bmap_meets, Set.image_iUnion₂]

theorem bmap_indepOf (d : Finset ℕ) (M : Stem → BForm P) :
    bmap f (indepOf d M) = indepOf d fun σ => bmap f (M σ) := by
  unfold indepOf
  rw [bmap_bigAnd]
  congr 1
  funext στ
  split_ifs
  · simp only [bmap_not, bmap_and]
  · exact bmap_top f

theorem bmap_rawTreeMeetsF (d : Finset ℕ) (T : Set (Stem × W)) (σ : Stem) :
    bmap f (rawTreeMeetsF atom d T σ) = rawTreeMeetsF (fun w => f '' atom w) d T σ := by
  simp only [rawTreeMeetsF, bmap_bigAnd, bmap_bigOr, bmap_and, bmap_ofProp, bmap_anyIn]

theorem bmap_meetsF (F : ColorCode W) (σ : Stem) :
    bmap f (meetsF atom F σ) = meetsF (fun w => f '' atom w) F σ := by
  induction F generalizing σ with
  | tree d T =>
    simp only [meetsF, bmap_and, bmap_rawTreeMeetsF, bmap_indepOf]
  | dop F e σ' τ' ih =>
    simp only [meetsF, bmap_bigAnd, bmap_bigOr, bmap_and, bmap_ofProp, ih, bmap_indepOf]
  | sec F e y ih =>
    simp only [meetsF, bmap_and, bmap_bigAnd, bmap_bigOr, bmap_tupleStemF, mapBits_bits, ih,
      bmap_indepOf]

theorem bmap_memF (F : ColorCode W) (x : ℕ → Bits P) :
    bmap f (memF atom F x) = memF (fun w => f '' atom w) F (fun i => mapBits f (x i)) := by
  simp only [memF, bmap_bigAnd, bmap_bigOr, bmap_and, bmap_tupleStemF, bmap_meetsF]

theorem bmap_eqColorF (F F' : ColorCode W) :
    bmap f (eqColorF atom F F') = eqColorF (fun w => f '' atom w) F F' := by
  simp only [eqColorF, bmap_bigAnd, bmap_iff, bmap_meetsF]

end Codes

end Transport

/-! ## Locality: the objects computed at `α` only depend on the stages below `α` -/

section Locality

open Transport

variable {H H' : Th → LayerSpec}

/-- Two histories agree below `α`. -/
def Agree (H H' : Th → LayerSpec) (α : WithTop Th) : Prop :=
  ∀ η : Th, (η : WithTop Th) < α → H η = H' η

/-- A history agrees with itself. -/
theorem Agree.refl (H : Th → LayerSpec) (α : WithTop Th) : Agree H H α := fun _ _ => rfl

/-- Agreement below `α` gives agreement below every `β ≤ α`. -/
theorem Agree.mono {α β : WithTop Th} (h : Agree H H' α) (hβ : β ≤ α) : Agree H H' β :=
  fun η hη => h η (lt_of_lt_of_le hη hβ)

/-- `D_{<α}` only depends on the stages below `α`. -/
theorem nodesBelow_congr {α : WithTop Th} (h : Agree H H' α) :
    nodesBelow H α = nodesBelow H' α := by
  ext n
  constructor
  · rintro ⟨η, hη, hn⟩
    exact ⟨η, hη, by rw [← h η hη]; exact hn⟩
  · rintro ⟨η, hη, hn⟩
    exact ⟨η, hη, by rw [h η hη]; exact hn⟩

/-- The conditions of `C_α` only depend on the stages below `α`. -/
theorem Cset_congr {α : WithTop Th} (h : Agree H H' α) : Cset H α = Cset H' α := by
  ext p
  simp only [Cset, Set.mem_ofPred_eq]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun η => ?_
  exact imp_congr_right fun hη => by rw [h η hη]

/-- Membership in `C_α` only depends on the stages below `α`. -/
theorem mem_Cset_congr {α : WithTop Th} (h : Agree H H' α) {p : Cond} :
    p ∈ Cset H α ↔ p ∈ Cset H' α := by rw [Cset_congr h]

/-- The order relation of `C_α` only depends on the stages below `α`. -/
theorem Rle_congr {α : WithTop Th} (h : Agree H H' α) (p q : Cond) :
    Rle H α p q ↔ Rle H' α p q := by
  unfold Rle
  exact forall_congr' fun η => imp_congr_right fun hη => by rw [h η hη]

/-- The order of `C_α` is the reflexive-transitive closure of `Rle`. -/
theorem CT.le_def {α : WithTop Th} {a b : CT H α} :
    a ≤ b ↔ Relation.ReflTransGen (fun a b : CT H α => Rle H α a.val b.val) a b := Iff.rfl

/-- The order of `C_α` only depends on the stages below `α`. -/
theorem ct_le_congr {α : WithTop Th} (h : Agree H H' α) {p q : Cond} (hp : p ∈ Cset H α)
    (hq : q ∈ Cset H α) (hp' : p ∈ Cset H' α) (hq' : q ∈ Cset H' α) :
    (⟨p, hp⟩ : CT H α) ≤ ⟨q, hq⟩ ↔ (⟨p, hp'⟩ : CT H' α) ≤ ⟨q, hq'⟩ := by
  rw [CT.le_def, CT.le_def]
  constructor
  · intro hpq
    exact Relation.ReflTransGen.lift
      (fun a : CT H α => (⟨a.val, (mem_Cset_congr h).1 a.mem⟩ : CT H' α))
      (fun a b hab => (Rle_congr h a.val b.val).1 hab) _ _ hpq
  · intro hpq
    exact Relation.ReflTransGen.lift
      (fun a : CT H' α => (⟨a.val, (mem_Cset_congr h).2 a.mem⟩ : CT H α))
      (fun a b hab => (Rle_congr h a.val b.val).2 hab) _ _ hpq

/-- `C_α` computed from two histories agreeing below `α`: the identity on conditions. -/
def ctIso {α : WithTop Th} (h : Agree H H' α) : CT H α ≃o CT H' α where
  toFun a := ⟨a.val, (mem_Cset_congr h).1 a.mem⟩
  invFun a := ⟨a.val, (mem_Cset_congr h).2 a.mem⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {a b} := (ct_le_congr h a.mem b.mem _ _).symm

@[simp] theorem ctIso_val {α : WithTop Th} (h : Agree H H' α) (a : CT H α) :
    (ctIso h a).val = a.val := rfl

@[simp] theorem ctIso_symm_val {α : WithTop Th} (h : Agree H H' α) (a : CT H' α) :
    ((ctIso h).symm a).val = a.val := rfl

/-- The order of `C_α` on raw conditions only depends on the stages below `α`. -/
theorem CLe_congr {α : WithTop Th} (h : Agree H H' α) (p q : Cond) :
    CLe H α p q ↔ CLe H' α p q := by
  constructor
  · rintro ⟨hp, hq, hpq⟩
    exact ⟨(mem_Cset_congr h).1 hp, (mem_Cset_congr h).1 hq, (ct_le_congr h hp hq _ _).1 hpq⟩
  · rintro ⟨hp, hq, hpq⟩
    have hp0 := (mem_Cset_congr h).2 hp
    have hq0 := (mem_Cset_congr h).2 hq
    exact ⟨hp0, hq0, (ct_le_congr h hp0 hq0 hp hq).2 hpq⟩

/-- Word legality only depends on the stages below `β` and on the clique valuation at the positive
stages below `β`. -/
theorem inSWith_congr {cv cv' : Th → Word → Set (Cond × Word)} {β : WithTop Th}
    (h : Agree H H' β) (hcv : ∀ ρ : Th, ¬ ρ.IsZero → (ρ : WithTop Th) < β → cv ρ = cv' ρ)
    (w : Word) : inSWith H cv β w = inSWith H' cv' β w := by
  ext p
  simp only [inSWith, Set.mem_ofPred_eq, nodesBelow_congr h]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun ρ => ?_
  refine imp_congr_right fun hR => imp_congr_right fun hρ => ?_
  rw [hcv ρ hR hρ]

/-- The pairs of `C_α * S_β` only depend on the stages below `α` and `β` and on the clique
valuation below `β`. -/
theorem PSet_congr {cv cv' : Th → Word → Set (Cond × Word)} {α β : WithTop Th}
    (hα : Agree H H' α) (hβ : Agree H H' β)
    (hcv : ∀ ρ : Th, ¬ ρ.IsZero → (ρ : WithTop Th) < β → cv ρ = cv' ρ) :
    PSet H cv α β = PSet H' cv' α β := by
  ext x
  simp only [PSet, Set.mem_ofPred_eq, Cset_congr hα, inSWith_congr hβ hcv]

section PtIso

variable {cv cv' : Th → Word → Set (Cond × Word)} {α β : WithTop Th}
  (hα : Agree H H' α) (hβ : Agree H H' β)
  (hcv : ∀ ρ : Th, ¬ ρ.IsZero → (ρ : WithTop Th) < β → cv ρ = cv' ρ)

/-- `C_α * S_β` computed from two histories agreeing below `α` and `β`: the identity on pairs. -/
def ptIso : PT H cv α β ≃o PT H' cv' α β where
  toFun x := ⟨x.val, (PSet_congr hα hβ hcv) ▸ x.mem⟩
  invFun x := ⟨x.val, (PSet_congr hα hβ hcv).symm ▸ x.mem⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    show (_ ∧ _) ↔ (_ ∧ _)
    exact and_congr_left' (ct_le_congr hα x.mem.1 y.mem.1 _ _).symm

@[simp] theorem ptIso_val (x : PT H cv α β) : (ptIso hα hβ hcv x).val = x.val := rfl

@[simp] theorem ptIso_symm_val (x : PT H' cv' α β) :
    ((ptIso hα hβ hcv).symm x).val = x.val := rfl

/-- Atoms that only read the pair are preserved. -/
theorem image_ptIso_setOf (Q : Cond × Word → Prop) :
    ptIso hα hβ hcv '' {x | Q x.val} = {x | Q x.val} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    exact ⟨(ptIso hα hβ hcv).symm y, hy, (ptIso hα hβ hcv).apply_symm_apply y⟩

@[simp] theorem image_wordAtom (w : Word) :
    ptIso hα hβ hcv '' (wordAtom w) = wordAtom w :=
  image_ptIso_setOf hα hβ hcv (fun v => v.2 ≤ w)

@[simp] theorem image_condAtom (p : Cond) :
    ptIso hα hβ hcv '' (condAtom p) = condAtom p := by
  have := image_ptIso_setOf hα hβ hcv (fun v => CLe H α v.1 p)
  refine this.trans ?_
  ext x
  exact CLe_congr hα _ _

@[simp] theorem image_filledAtom (γ : Th) (t : Node) (ξ : Om1) :
    ptIso hα hβ hcv '' (filledAtom γ t ξ) = filledAtom γ t ξ :=
  image_ptIso_setOf hα hβ hcv (fun v => (v.1 γ).seq t ξ ≠ none)

@[simp] theorem mapBits_slotBits (γ : Th) (t : Node) (ξ : Om1) :
    mapBits (ptIso hα hβ hcv) (slotBits γ t ξ) = slotBits γ t ξ := by
  funext n b
  exact image_ptIso_setOf hα hβ hcv
    (fun v => ∃ y : PCode, (v.1 γ).seq t ξ = some y ∧ ∃ w, (n, b, w) ∈ y.entries ∧ v.2 ≤ w)

@[simp] theorem mapBits_codeBits (y : PCode) :
    mapBits (ptIso hα hβ hcv) (codeBits y) = codeBits y := by
  unfold codeBits
  rw [mapBits_bits]
  simp only [image_wordAtom]

/-- The images of the regular open sets under `PT.val` agree. -/
theorem image_val_roMap (φ : RO (PT H cv α β)) :
    PT.val '' (roMap (ptIso hα hβ hcv) φ).carrier = PT.val '' φ.carrier := by
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(ptIso hα hβ hcv).symm x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨ptIso hα hβ hcv x, ?_, rfl⟩
    show (ptIso hα hβ hcv).symm (ptIso hα hβ hcv x) ∈ φ.carrier
    rw [OrderIso.symm_apply_apply]
    exact hx

end PtIso

/-- The pairs `C_{ρ+1} * S_ρ` for two histories agreeing below `ρ + 1`. -/
abbrev ptIsoR {cv cv' : Th → Word → Set (Cond × Word)} {ρ : Th}
    (h : Agree H H' (ρ.succ : WithTop Th))
    (hcv : ∀ ρ' : Th, ¬ ρ'.IsZero → (ρ' : WithTop Th) < ρ → cv ρ' = cv' ρ') :
    PT H cv (ρ.succ : WithTop Th) (ρ : WithTop Th) ≃o PT H' cv' (ρ.succ : WithTop Th) ρ :=
  ptIso h (h.mono (le_of_lt (Th.coe_lt_coe.2 (Th.lt_succ ρ)))) hcv

/-- The clique statement (4) at the stage `ρ` transported along `ptIsoR`: it only uses the
stages up to `ρ`. -/
theorem roMap_cliqueRO {cv cv' : Th → Word → Set (Cond × Word)} {ρ : Th}
    (h : Agree H H' (ρ.succ : WithTop Th))
    (hcv : ∀ ρ' : Th, ¬ ρ'.IsZero → (ρ' : WithTop Th) < ρ → cv ρ' = cv' ρ') (w : Word) :
    roMap (ptIsoR h hcv) (cliqueRO H cv ρ w) = cliqueRO H' cv' ρ w := by
  simp only [cliqueRO, roMap_iInf, roMap_inf, ← val_bmap, bmap_meets, bmap_adjF,
    image_filledAtom, mapBits_slotBits]

/-- The pairs forcing the clique statement at `ρ` only depend on the stages up to `ρ`. -/
theorem cliqueSet_congr {cv cv' : Th → Word → Set (Cond × Word)} {ρ : Th}
    (h : Agree H H' (ρ.succ : WithTop Th))
    (hcv : ∀ ρ' : Th, ¬ ρ'.IsZero → (ρ' : WithTop Th) < ρ → cv ρ' = cv' ρ') (w : Word) :
    PT.val '' (cliqueRO H cv ρ w).carrier = PT.val '' (cliqueRO H' cv' ρ w).carrier := by
  rw [← roMap_cliqueRO h hcv w, image_val_roMap]

/-- The recursion equation of the clique valuation. -/
theorem cliqueVal_fix (H : Th → LayerSpec) (ρ : Th) :
    cliqueVal H ρ = fun w => if ρ.IsZero then Set.univ else
      PT.val '' (cliqueRO H (fun ρ' => if ρ' < ρ then cliqueVal H ρ' else fun _ => ∅) ρ w).carrier := by
  unfold cliqueVal
  exact WellFounded.fix_eq _ _ _

/-- The clique valuation at `ρ` only depends on the stages up to `ρ`. -/
theorem cliqueVal_congr : ∀ ρ : Th, Agree H H' (ρ.succ : WithTop Th) →
    cliqueVal H ρ = cliqueVal H' ρ := by
  intro ρ
  induction ρ using WellFoundedLT.induction with
  | ind ρ ih =>
    intro h
    rw [cliqueVal_fix H ρ, cliqueVal_fix H' ρ]
    funext w
    split_ifs with h0
    · rfl
    · refine cliqueSet_congr h (fun ρ' _ hρ' => ?_) w
      have hlt := Th.coe_lt_coe.1 hρ'
      simp only [ite_eq_left hlt]
      exact ih ρ' hlt (h.mono (Th.coe_le_coe.2 (Th.succ_le_succ_iff.2 hlt.le)))

/-- The unfolding of the clique valuation. -/
theorem cliqueVal_eq (H : Th → LayerSpec) (ρ : Th) (w : Word) :
    cliqueVal H ρ w =
      if ρ.IsZero then Set.univ else PT.val '' (cliqueRO H (cliqueVal H) ρ w).carrier := by
  rw [cliqueVal_fix H ρ]
  beta_reduce
  split_ifs with h0
  · rfl
  · refine cliqueSet_congr (Agree.refl H _) (fun ρ' _ hρ' => ?_) w
    simp only [ite_eq_left (Th.coe_lt_coe.1 hρ')]

/-- At a positive stage the clique valuation is given by `cliqueRO`. -/
theorem cliqueVal_pos (H : Th → LayerSpec) {ρ : Th} (h0 : ¬ ρ.IsZero) (w : Word) :
    cliqueVal H ρ w = PT.val '' (cliqueRO H (cliqueVal H) ρ w).carrier := by
  rw [cliqueVal_eq, ite_eq_right h0]

/-- `p ⊩ w ∈ S_β` only depends on the stages below `β`. -/
theorem inS_congr {β : WithTop Th} (h : Agree H H' β) (w : Word) : inS H β w = inS H' β w :=
  inSWith_congr h (fun ρ _ hρ => cliqueVal_congr ρ (h.mono (Th.succ_le_of_coe_lt hρ))) w

/-- `C_α * S_β` for two histories agreeing below `α` and `β`. -/
abbrev ptmIso {α β : WithTop Th} (hα : Agree H H' α) (hβ : Agree H H' β) :
    PTm H α β ≃o PTm H' α β :=
  ptIso hα hβ (fun ρ _ hρ => cliqueVal_congr ρ (hβ.mono (Th.succ_le_of_coe_lt hρ)))

/-- `P_γ` for two histories agreeing below `γ`. -/
abbrev pgIso {γ : Th} (h : Agree H H' (γ : WithTop Th)) : PG H γ ≃o PG H' γ := ptmIso h h

/-- `p ⊩_{C_γ} (1_{S_γ} ⊩ φ)` only depends on the stages below `γ`. -/
theorem forcedOne_congr {γ : Th} (h : Agree H H' (γ : WithTop Th)) (φ : RO (PG H γ)) :
    forcedOne H γ φ = forcedOne H' γ (roMap (pgIso h) φ) := by
  ext p
  simp only [forcedOne, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hp, hφ⟩
    exact ⟨((pgIso h) ⟨_, hp⟩).mem, hφ⟩
  · rintro ⟨hp, hφ⟩
    exact ⟨((pgIso h).symm ⟨_, hp⟩).mem, hφ⟩

/-- `forcedOneRO` commutes with the transport between histories agreeing below `γ`. -/
theorem roMap_forcedOneRO {γ : Th} (h : Agree H H' (γ : WithTop Th)) (φ : RO (PG H γ)) :
    roMap (ctIso h) (forcedOneRO H γ φ) = forcedOneRO H' γ (roMap (pgIso h) φ) := by
  unfold forcedOneRO
  rw [roMap_reg]
  congr 1
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    show q.val ∈ forcedOne H' γ _
    rw [← forcedOne_congr h]
    exact hq
  · intro hp
    refine ⟨(ctIso h).symm p, ?_, (ctIso h).apply_symm_apply p⟩
    show p.val ∈ forcedOne H γ φ
    rw [forcedOne_congr h]
    exact hp

/-- `[x ∈ F]` for a point tuple of codes only depends on the stages below `γ`. -/
theorem roMap_memF_codes {γ : Th} (h : Agree H H' (γ : WithTop Th)) (F : CCode) (y : ℕ → PCode) :
    roMap (pgIso h) (memF wordAtom F (fun i => codeBits (y i))).val =
      (memF wordAtom F (fun i => codeBits (y i))).val := by
  rw [← val_bmap, bmap_memF]
  simp only [image_wordAtom, mapBits_codeBits]

/-- `p ⊩_{C_γ} (1_{S_γ} ⊩ y ∉ F)` only depends on the stages below `γ`. -/
theorem forcedOne_notMemF_congr {γ : Th} (h : Agree H H' (γ : WithTop Th)) (F : CCode)
    (y : ℕ → PCode) :
    forcedOne H γ (memF wordAtom F (fun i => codeBits (y i))).valᶜ =
      forcedOne H' γ (memF wordAtom F (fun i => codeBits (y i))).valᶜ := by
  rw [forcedOne_congr h, roMap_compl, roMap_memF_codes h]

/-- Rule (ii) of §3.2 (formula (2)) only depends on the stages below `γ`. -/
theorem roMap_posRules {γ : Th} (h : Agree H H' (γ : WithTop Th)) (x' x : Datum) :
    roMap (ctIso h) (posRules H γ x' x) = posRules H' γ x' x := by
  simp only [posRules, roMap_iInf, roMap_forcedOneRO h, roMap_compl, roMap_memF_codes h]

/-- Legality at a positive stage only depends on the stages below it. -/
theorem posLegal_congr {γ : Th} (h : Agree H H' (γ : WithTop Th)) (D : Set Node) (x : Datum) :
    posLegal H γ D x = posLegal H' γ D x := by
  ext p
  simp only [posLegal, Set.mem_ofPred_eq, Cset_congr h, nodesBelow_congr h]

/-- The strengthening relation at a positive stage only depends on the stages below it. -/
theorem posLe_congr {γ : Th} (h : Agree H H' (γ : WithTop Th)) (x' x : Datum) :
    posLe H γ x' x = posLe H' γ x' x := by
  ext p
  constructor
  · rintro ⟨hp, h1, h2, h3, h4, h5, h6⟩
    refine ⟨(mem_Cset_congr h).1 hp, h1, h2, h3, h4, h5, ?_⟩
    rw [← roMap_posRules h]
    exact (forces_roMap_apply (ctIso h) _ ⟨p, hp⟩).2 h6
  · rintro ⟨hp, h1, h2, h3, h4, h5, h6⟩
    have hp0 := (mem_Cset_congr h).2 hp
    refine ⟨hp0, h1, h2, h3, h4, h5, ?_⟩
    rw [← roMap_posRules h] at h6
    exact (forces_roMap_apply (ctIso h) _ ⟨p, hp0⟩).1 h6

/-- `D(ξ)` only depends on the stages below `ξ`. -/
theorem layerNodes_congr {ξ : Th} (h : Agree H H' (ξ : WithTop Th)) :
    layerNodes H ξ = layerNodes H' ξ := by
  unfold layerNodes
  rw [nodesBelow_congr h]

/-- `buildLayer H ξ` only depends on the stages of `H` below `ξ`. -/
theorem buildLayer_congr {ξ : Th} (h : Agree H H' (ξ : WithTop Th)) :
    buildLayer H ξ = buildLayer H' ξ := by
  apply LayerSpec.ext'
  · exact layerNodes_congr h
  · funext x
    rw [buildLayer_legal, buildLayer_legal, layerNodes_congr h, posLegal_congr h, Cset_congr h]
  · funext x' x
    rw [buildLayer_le, buildLayer_le, posLe_congr h, Cset_congr h]

end Locality

/-! ## Unfolding `spec` -/

/-- The recursion equation of `spec`. -/
theorem spec_fix (ξ : Th) :
    spec ξ = buildLayer (fun η => if η < ξ then spec η else default) ξ := by
  unfold spec
  exact WellFounded.fix_eq _ _ _

/-- Each stage is computed from the stages below it. -/
theorem spec_eq (ξ : Th) : spec ξ = buildLayer spec ξ := by
  rw [spec_fix ξ]
  apply buildLayer_congr
  intro η hη
  simp only [ite_eq_left (Th.coe_lt_coe.1 hη)]

/-- A history that agrees with `spec` below `ξ` computes the stage `ξ` of the construction. -/
theorem buildLayer_eq_spec {H : Th → LayerSpec} {ξ : Th} (h : ∀ η < ξ, H η = spec η) :
    buildLayer H ξ = spec ξ :=
  (buildLayer_congr fun η hη => h η (Th.coe_lt_coe.1 hη)).trans (spec_eq ξ).symm

/-- A history that agrees with `spec` below `α` has the same `C_α`. -/
theorem Cset_eq_spec {H : Th → LayerSpec} {α : WithTop Th}
    (h : ∀ η : Th, (η : WithTop Th) < α → H η = spec η) : Cset H α = Cset spec α :=
  Cset_congr h

/-- `D(ξ)`. -/
theorem spec_nodes (ξ : Th) : (spec ξ).nodes = layerNodes spec ξ := by
  rw [spec_eq ξ]
  rfl

/-- Legality at the stage `ξ` of the construction (§3.2): only the empty entry at stage `0`,
`posLegal` at the positive stages. -/
theorem spec_legal (ξ : Th) (x : Datum) :
    (spec ξ).legal x =
      if ξ.IsZero then {p | p ∈ Cset spec ξ ∧ x = Datum.empty}
      else posLegal spec ξ (spec ξ).nodes x := by
  rw [spec_nodes, spec_eq ξ]
  rfl

/-- The strengthening relation at the stage `ξ` of the construction (§3.2). -/
theorem spec_le (ξ : Th) (x' x : Datum) :
    (spec ξ).le x' x = if ξ.IsZero then Cset spec ξ else posLe spec ξ x' x := by
  rw [spec_eq ξ]
  rfl

/-! ### Stage `0` and the positive stages -/

/-- The Cohen stage has the `δ` Cohen nodes. -/
theorem spec_nodes_zero : (spec Th.zero).nodes = {n | ∃ i, n = Node.cohen i} := by
  rw [spec_nodes]
  unfold layerNodes
  rw [ite_eq_left Th.isZero_zero]

/-- The nodes of a positive stage `ξ`: the copies `node ξ j i` over the downward closed
`A ⊆ D_{<ξ}` of size at most `μ` coded by `j`. -/
theorem spec_nodes_pos {ξ : Th} (h0 : ¬ ξ.IsZero) :
    (spec ξ).nodes = {n | ∃ j i, n = Node.node ξ j i ∧ j ∈ Set.range predEnc ∧
      predDec j ⊆ nodesBelow spec ξ ∧ DownClosed (predDec j)} := by
  rw [spec_nodes]
  unfold layerNodes
  rw [ite_eq_right h0]

/-- Membership of a positive-stage node in `D(ξ)`. -/
theorem node_mem_spec_nodes {ξ γ : Th} {j : Dl} {i : Om1} :
    Node.node γ j i ∈ (spec ξ).nodes ↔ γ = ξ ∧ ¬ ξ.IsZero ∧ j ∈ Set.range predEnc ∧
      predDec j ⊆ nodesBelow spec ξ ∧ DownClosed (predDec j) := by
  by_cases h0 : ξ.IsZero
  · rw [Th.isZero_iff] at h0
    subst h0
    rw [spec_nodes_zero]
    simp only [Set.mem_ofPred_eq, reduceCtorEq, exists_false, false_iff, not_and]
    intro _ h
    exact absurd Th.isZero_zero h
  · rw [spec_nodes_pos h0]
    constructor
    · rintro ⟨j', i', he, hj⟩
      cases he
      exact ⟨rfl, h0, hj⟩
    · rintro ⟨rfl, -, hj⟩
      exact ⟨j, i, rfl, hj⟩

/-- Cohen nodes are exactly the nodes of stage `0`. -/
theorem cohen_mem_spec_nodes {ξ : Th} {i : Dl} :
    Node.cohen i ∈ (spec ξ).nodes ↔ ξ.IsZero := by
  by_cases h0 : ξ.IsZero
  · refine iff_of_true ?_ h0
    rw [Th.isZero_iff] at h0
    subst h0
    rw [spec_nodes_zero]
    exact ⟨i, rfl⟩
  · refine iff_of_false ?_ h0
    rw [spec_nodes_pos h0]
    rintro ⟨j, i', he, -⟩
    cases he

/-- The nodes of the stage `ξ` lie at the stage `ξ`. -/
theorem layer_of_mem_spec_nodes {ξ : Th} {n : Node} (h : n ∈ (spec ξ).nodes) : n.layer = ξ := by
  rw [spec_nodes] at h
  exact mem_layerNodes_layer h

/-- `n ∈ D_{<β}` iff the stage of `n` is below `β` and `n ∈ D(stage n)`. -/
theorem mem_nodesBelow_spec {β : WithTop Th} {n : Node} :
    n ∈ nodesBelow spec β ↔ (n.layer : WithTop Th) < β ∧ n ∈ (spec n.layer).nodes := by
  constructor
  · rintro ⟨η, hη, hn⟩
    rw [layer_of_mem_spec_nodes hn]
    exact ⟨hη, hn⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, h1, h2⟩

/-- The predecessors of a node of `D(ξ)` lie in `D_{<ξ}`. -/
theorem pred_subset_of_mem_spec_nodes {ξ : Th} {n : Node} (h : n ∈ (spec ξ).nodes) :
    n.pred ⊆ nodesBelow spec ξ := by
  cases n with
  | cohen i =>
    intro m hm
    exact absurd hm (Set.notMem_empty m)
  | node γ j i =>
    exact (node_mem_spec_nodes.1 h).2.2.2.1

/-- The predecessors of a node of `D(ξ)` form a downward closed set. -/
theorem downClosed_pred_of_mem_spec_nodes {ξ : Th} {n : Node} (h : n ∈ (spec ξ).nodes) :
    DownClosed n.pred := by
  cases n with
  | cohen i =>
    intro m hm
    exact absurd hm (Set.notMem_empty m)
  | node γ j i =>
    exact (node_mem_spec_nodes.1 h).2.2.2.2

/-- The predecessors of a node of `D(ξ)` form a set of at most `μ` nodes. -/
theorem mk_pred_le_of_mem_spec_nodes {ξ : Th} {n : Node} (h : n ∈ (spec ξ).nodes) :
    Cardinal.mk n.pred ≤ μc := by
  cases n with
  | cohen i =>
    show Cardinal.mk (∅ : Set Node) ≤ μc
    exact (Cardinal.mk_eq_zero _).trans_le zero_le
  | node γ j i =>
    obtain ⟨A, hA⟩ := (node_mem_spec_nodes.1 h).2.2.1
    show Cardinal.mk (predDec j) ≤ μc
    rw [← hA, predDec_predEnc]
    exact A.2

/-- `D_{<α}` is downward closed. -/
theorem downClosed_nodesBelow_spec (α : WithTop Th) : DownClosed (nodesBelow spec α) := by
  intro n hn m hm
  obtain ⟨η, hη, hnη⟩ := hn
  obtain ⟨ζ, hζ, hm'⟩ := pred_subset_of_mem_spec_nodes hnη hm
  exact ⟨ζ, lt_trans hζ hη, hm'⟩

/-- Legality at stage `0`: only the empty entry. -/
theorem spec_legal_zero (x : Datum) :
    (spec Th.zero).legal x = {p | p ∈ Cset spec Th.zero ∧ x = Datum.empty} := by
  rw [spec_legal, ite_eq_left Th.isZero_zero]

/-- Legality at a positive stage (§3.2). -/
theorem spec_legal_pos {ξ : Th} (h0 : ¬ ξ.IsZero) (x : Datum) :
    (spec ξ).legal x = posLegal spec ξ (spec ξ).nodes x := by
  rw [spec_legal, ite_eq_right h0]

/-- The strengthening relation at stage `0` only asks that the prefix lies in `C_0`. -/
theorem spec_le_zero (x' x : Datum) : (spec Th.zero).le x' x = Cset spec Th.zero := by
  rw [spec_le, ite_eq_left Th.isZero_zero]

/-- The strengthening relation at a positive stage (§3.2). -/
theorem spec_le_pos {ξ : Th} (h0 : ¬ ξ.IsZero) (x' x : Datum) :
    (spec ξ).le x' x = posLe spec ξ x' x := by
  rw [spec_le, ite_eq_right h0]

/-- The clique valuation of the construction. -/
theorem cliqueVal_spec (ρ : Th) (w : Word) :
    cliqueVal spec ρ w =
      if ρ.IsZero then Set.univ else PT.val '' (cliqueRO spec (cliqueVal spec) ρ w).carrier :=
  cliqueVal_eq spec ρ w

/-- The clique valuation of the construction at a positive stage. -/
theorem cliqueVal_spec_pos {ρ : Th} (h0 : ¬ ρ.IsZero) (w : Word) :
    cliqueVal spec ρ w = PT.val '' (cliqueRO spec (cliqueVal spec) ρ w).carrier :=
  cliqueVal_pos spec h0 w

end

end OCA
