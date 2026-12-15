import OCA.Construction.API

/-!
# PROOF.md §2.3: properties of the `T` layers of the preparation

Statements "in the generic" are written as ground statements following the translation
conventions of `BLUEPRINT.md`: "`u ∈ H`" is density below a condition, the "generic criterion" is a
compatibility criterion, and "`1_{S_γ}` forces `φ`" over a prefix `c` of `C_γ` is
`c ⊩ forcedOneRO (Hs γ) γ φ` (or `c ∈ forcedOne (Hs γ) γ φ`).

The layer `γ` is built from the history `Hs γ` (the layers below `γ`); legality and strengthening
at `γ` are `tLegal (Hs γ) γ` and `tLe (Hs γ) γ`.

Main results (all for a `T` layer `γ` inside an environment `C_α`, `γ < α`):

* `T.raise`: the height can be raised arbitrarily, the new slots being empty;
* `T.addSide`: countably many side items can be added without moving the stems, with new parents
  given empty stems, and the side set closed under (1);
* `T.fill`: on any given parent node one more nonempty slot can be filled, above any given height
  (via (4));
* `T.unbounded`, `T.unbounded_RO`: in the generic every parent has unboundedly many nonempty slots;
* `T.cor1_add`, `T.avoid`, `T.section_`: first corollary (a side item put into the side set forces
  all higher pairwise distinct nonempty slot tuples of later conditions to avoid it; countably many
  items get a common bound); `T.avoid` is stated for one step `Rle` of the order, the versions for
  the whole order (`T.avoid_of_cle`, `T.section_of_cle`, `T.cor1`) are in `OCA/Layers/R.lean`, which
  also imports the transitivity of the order;
* `T.criterion`: second corollary (generic criterion), as a compatibility criterion;
* `T.ext_of_cle`: stems, parents, heights and side sets are kept along the order.
-/

namespace OCA

open Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace Layers

/-! ## Layers (copied from `OCA.Construction.Unfold` so that this file only depends on the
definitions) -/

namespace ThL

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

theorem not_isT_zero : ¬ Th.zero.IsT := by
  intro h
  have : Order.IsSuccLimit (0 : Ordinal.{0}) := by
    have h' := h
    unfold Th.IsT at h'
    rwa [rank_zero] at h'
  exact Order.not_isSuccLimit_bot this

theorem not_isT_succ (γ : Th) : ¬ γ.succ.IsT := by
  intro h
  unfold Th.IsT at h
  rw [rank_succ] at h
  exact Order.not_isSuccLimit_succ _ h

theorem succ_ne_zero (γ : Th) : γ.succ ≠ Th.zero := by
  intro h
  have := congrArg Th.rank h
  rw [rank_succ, rank_zero] at this
  exact Order.succ_ne_bot _ this

theorem not_isR_zero : ¬ Th.zero.IsR := by
  rintro ⟨γ, -, h⟩
  exact succ_ne_zero γ h.symm

theorem not_isR_of_isT {ξ : Th} (h : ξ.IsT) : ¬ ξ.IsR := by
  rintro ⟨γ, -, rfl⟩
  exact not_isT_succ γ h

theorem not_isT_of_isR {ξ : Th} (h : ξ.IsR) : ¬ ξ.IsT := fun h' => not_isR_of_isT h' h

theorem ne_zero_of_isT {ξ : Th} (h : ξ.IsT) : ξ ≠ Th.zero := by
  rintro rfl
  exact not_isT_zero h

theorem ne_zero_of_isR {ξ : Th} (h : ξ.IsR) : ξ ≠ Th.zero := by
  rintro rfl
  exact not_isR_zero h

theorem isR_succ {γ : Th} (h : γ.IsT) : γ.succ.IsR := ⟨γ, h, rfl⟩

/-- The predecessor of the `R` layer `γ + 1` is `γ`. -/
theorem pred_succ {γ : Th} (h : γ.IsT) : Th.pred γ.succ = γ := by
  unfold Th.pred
  rw [dif_pos (isR_succ h)]
  have hc := Classical.choose_spec (isR_succ h)
  exact (succ_injective hc.2).symm

theorem isT_pred {ρ : Th} (h : ρ.IsR) : (Th.pred ρ).IsT := by
  obtain ⟨γ, hγ, rfl⟩ := h
  rw [pred_succ hγ]
  exact hγ

theorem succ_pred {ρ : Th} (h : ρ.IsR) : (Th.pred ρ).succ = ρ := by
  obtain ⟨γ, hγ, rfl⟩ := h
  rw [pred_succ hγ]

theorem pred_lt {ρ : Th} (h : ρ.IsR) : Th.pred ρ < ρ := by
  conv_rhs => rw [← succ_pred h]
  exact lt_succ _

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

end ThL

/-! ## Unfolding of the recursion -/

/-- The history used to build the layer `ξ`. -/
def Hs (ξ : Th) : Th → LayerSpec := fun η => if h : η < ξ then spec η else default

theorem Hs_of_lt {ξ η : Th} (h : η < ξ) : Hs ξ η = spec η := dif_pos h

theorem spec_eq (ξ : Th) : spec ξ = buildLayer (Hs ξ) ξ := by
  show WellFounded.fix _ _ ξ = _
  rw [WellFounded.fix_eq]
  rfl

theorem spec_nodes (ξ : Th) : (spec ξ).nodes = layerNodes (Hs ξ) ξ := by
  rw [spec_eq]; rfl

theorem spec_legal (ξ : Th) (x : LDatum) : (spec ξ).legal x =
    if ξ.IsT then tLegal (Hs ξ) ξ (layerNodes (Hs ξ) ξ) x
    else if ξ.IsR then rLegal (Hs ξ) ξ (layerNodes (Hs ξ) ξ) x
    else {p | p ∈ Cset (Hs ξ) ξ ∧ x = LDatum.empty} := by
  rw [spec_eq]; rfl

theorem spec_le (ξ : Th) (x' x : LDatum) : (spec ξ).le x' x =
    if ξ.IsT then tLe (Hs ξ) ξ x' x
    else if ξ.IsR then rLe (Hs ξ) ξ x' x
    else Cset (Hs ξ) ξ := by
  rw [spec_eq]; rfl

theorem spec_legal_T {γ : Th} (hγ : γ.IsT) (x : LDatum) :
    (spec γ).legal x = tLegal (Hs γ) γ (D γ) x := by
  rw [spec_legal, if_pos hγ]
  show _ = tLegal (Hs γ) γ (spec γ).nodes x
  rw [spec_nodes]

theorem spec_le_T {γ : Th} (hγ : γ.IsT) (x' x : LDatum) :
    (spec γ).le x' x = tLe (Hs γ) γ x' x := by
  rw [spec_le, if_pos hγ]

theorem spec_legal_R {ρ : Th} (hρ : ρ.IsR) (x : LDatum) :
    (spec ρ).legal x = rLegal (Hs ρ) ρ (D ρ) x := by
  rw [spec_legal, if_neg (ThL.not_isT_of_isR hρ), if_pos hρ]
  show _ = rLegal (Hs ρ) ρ (spec ρ).nodes x
  rw [spec_nodes]

theorem spec_le_R {ρ : Th} (hρ : ρ.IsR) (x' x : LDatum) :
    (spec ρ).le x' x = rLe (Hs ρ) ρ x' x := by
  rw [spec_le, if_neg (ThL.not_isT_of_isR hρ), if_pos hρ]

/-- `D_{<γ}` computed from the history `Hs γ` is `D_{<γ}`. -/
theorem nodesBelow_Hs (γ : Th) : nodesBelow (Hs γ) γ = Dlt γ := by
  ext n
  constructor
  · rintro ⟨η, hη, hn⟩
    rw [Hs_of_lt (ThL.coe_lt_coe.1 hη)] at hn
    exact ⟨η, hη, hn⟩
  · rintro ⟨η, hη, hn⟩
    refine ⟨η, hη, ?_⟩
    rw [Hs_of_lt (ThL.coe_lt_coe.1 hη)]
    exact hn

/-- Nodes of a `T` layer: parents of included types. -/
theorem mem_D_T {γ : Th} (hγ : γ.IsT) {t : Node} (ht : t ∈ D γ) :
    ∃ j i τ, t = Node.parent γ j i ∧ typeDec j = some τ ∧ Included (Hs γ) γ τ := by
  have ht' : t ∈ layerNodes (Hs γ) γ := by rw [← spec_nodes]; exact ht
  unfold layerNodes at ht'
  rw [if_neg (show ¬ γ.IsZero from ThL.ne_zero_of_isT hγ), if_pos hγ] at ht'
  exact ht'

theorem typeOf_parent (γ : Th) (j i : Dl) : typeOf (Node.parent γ j i) = typeDec j := rfl

theorem imageOf_parent {γ : Th} {j i : Dl} {τ : TypeData} (h : typeDec j = some τ) :
    imageOf (Node.parent γ j i) = Set.range τ.e := by
  simp only [imageOf, typeOf_parent, h]

theorem inXtRO_parent {H : Th → LayerSpec} {γ : Th} {j i : Dl} {τ : TypeData}
    (h : typeDec j = some τ) (x : Bits (PG H γ)) :
    inXtRO H γ (Node.parent γ j i) x = inXRO H γ τ x := by
  simp only [inXtRO, typeOf_parent, h]

/-- The image `I_t` of a parent node of the layer `γ` lies below `γ`. -/
theorem imageOf_subset {γ : Th} (hγ : γ.IsT) {t : Node} (ht : t ∈ D γ) :
    imageOf t ⊆ nodesBelow (Hs γ) γ := by
  obtain ⟨j, i, τ, rfl, hτ, hinc⟩ := mem_D_T hγ ht
  rw [imageOf_parent hτ]
  exact hinc.2.2.1

/-! ## Restriction and smallness -/

theorem restrict_lt {p : Cond} {α η : Th} (h : η < α) : p.restrict α η = p η := if_pos h

theorem restrict_not_lt {p : Cond} {α η : Th} (h : ¬ η < α) : p.restrict α η = LDatum.empty :=
  if_neg h

theorem restrict_restrict {p : Cond} {η α : Th} (h : η ≤ α) :
    (p.restrict α).restrict η = p.restrict η := by
  funext ξ
  simp only [Cond.restrict]
  split_ifs with h1 h2
  · rfl
  · exact absurd (lt_of_lt_of_le h1 h) h2
  · rfl

theorem TData.empty_small : TData.empty.Small :=
  ⟨Set.countable_empty, Set.countable_empty, fun _ _ h => absurd rfl h,
    fun _ _ _ h => by simp [TData.empty] at h, fun _ hs => by simp [TData.empty] at hs⟩

theorem RData.empty_small : RData.empty.Small :=
  ⟨Set.countable_empty, fun _ _ h => Bool.noConfusion h⟩

theorem Cond.restrict_small {p : Cond} (hp : p.Small) (α : Th) : (p.restrict α).Small := by
  refine ⟨hp.1.mono fun ξ hξ => ?_, fun ξ => ?_⟩
  · by_contra h
    apply hξ
    by_cases h' : ξ < α
    · exfalso
      apply h
      show p ξ ≠ LDatum.empty
      intro h''
      exact hξ (by rw [restrict_lt h', h''])
    · rw [restrict_not_lt h']
  · by_cases h : ξ < α
    · rw [restrict_lt h]; exact hp.2 ξ
    · rw [restrict_not_lt h]; exact ⟨TData.empty_small, RData.empty_small⟩

/-- A condition of `C_γ` vanishes from `γ` on. -/
theorem Cset_restrict_self {H : Th → LayerSpec} {γ : Th} {c : Cond} (hc : c ∈ Cset H γ) :
    c.restrict γ = c := by
  funext ξ
  by_cases h : ξ < γ
  · rw [restrict_lt h]
  · rw [restrict_not_lt h, hc.2.1 ξ fun h' => h (ThL.coe_lt_coe.1 h')]

theorem mem_Cset_Hs {r : Cond} {ξ : Th} (hs : r.Small)
    (hl : ∀ η < ξ, r.restrict η ∈ (spec η).legal (r η)) : r.restrict ξ ∈ Cset (Hs ξ) ξ := by
  refine ⟨Cond.restrict_small hs ξ, fun η hη => restrict_not_lt ?_, fun η hη => ?_⟩
  · exact fun h => hη (ThL.coe_lt_coe.2 h)
  · have h := ThL.coe_lt_coe.1 hη
    rw [restrict_restrict h.le, restrict_lt h, Hs_of_lt h]
    exact hl η h

/-- The prefix below `ξ < α` of a condition of `C_α` is a condition of `C_ξ` (history `Hs ξ`). -/
theorem restrict_mem {α : WithTop Th} {r : Cond} (hr : r ∈ Cs α) {ξ : Th}
    (hξ : (ξ : WithTop Th) < α) : r.restrict ξ ∈ Cset (Hs ξ) ξ :=
  mem_Cset_Hs hr.1 fun η h => hr.2.2 η (lt_trans (ThL.coe_lt_coe.2 h) hξ)

theorem rle_Hs {r r₀ : Cond} {ξ : Th}
    (h : ∀ η < ξ, r.restrict η ∈ (spec η).le (r η) (r₀ η)) :
    Rle (Hs ξ) ξ (r.restrict ξ) (r₀.restrict ξ) := by
  intro η hη
  have h' := ThL.coe_lt_coe.1 hη
  rw [restrict_restrict h'.le, restrict_lt h', restrict_lt h', Hs_of_lt h']
  exact h η h'

/-- `Cset (Hs γ) γ` and `C_γ` have the same conditions. -/
theorem Cset_Hs_eq (γ : Th) : Cset (Hs γ) γ = Cs γ := by
  ext c
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun η hη => ?_⟩
    have := h3 η hη
    rwa [Hs_of_lt (ThL.coe_lt_coe.1 hη)] at this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun η hη => ?_⟩
    rw [Hs_of_lt (ThL.coe_lt_coe.1 hη)]
    exact h3 η hη

/-! ## The order of `C_α` -/

theorem cle_of_rle {α : WithTop Th} {r r' : Cond} (hr : r ∈ Cs α) (hr' : r' ∈ Cs α)
    (h : Rle spec α r r') : Cle α r r' :=
  ⟨hr, hr', Relation.ReflTransGen.single h⟩

theorem Cle.refl {α : WithTop Th} {p : Cond} (hp : p ∈ Cs α) : Cle α p p :=
  ⟨hp, hp, le_rfl⟩

theorem Cle.trans {α : WithTop Th} {a b c : Cond} (h1 : Cle α a b) (h2 : Cle α b c) : Cle α a c :=
  ⟨h1.1, h2.2.1, le_trans h1.2.2 h2.2.2⟩

theorem Cle.mem_left {α : WithTop Th} {a b : Cond} (h : Cle α a b) : a ∈ Cs α := h.1

theorem Cle.mem_right {α : WithTop Th} {a b : Cond} (h : Cle α a b) : b ∈ Cs α := h.2.1

/-! ## Monotonicity of legality -/

theorem Word.empty_restrict (J : Set Node) : Word.empty.restrict J = Word.empty := by
  simp only [Word.restrict, Word.empty, ite_self]

theorem Word.empty_fin : Word.empty.Fin := by
  constructor <;> simp [Word.empty]

theorem Word.empty_supp : Word.empty.supp = ∅ := by
  ext n
  simp [Word.supp, Word.empty]

/-- `(c, ∅)` is a pair of `C_γ * S_γ`. -/
theorem mem_PSet_empty {H : Th → LayerSpec} {γ : Th} {c : Cond} (hc : c ∈ Cset H γ) :
    (c, Word.empty) ∈ PSet H (cliqueVal H) γ γ :=
  ⟨hc, Word.empty_fin, by rw [Word.empty_supp]; exact Set.empty_subset _,
    fun _ _ h => absurd rfl h, fun ρ _ _ hne => absurd (Word.empty_restrict _) hne⟩

theorem mem_forcedOne_top {H : Th → LayerSpec} {γ : Th} {c : Cond} (hc : c ∈ Cset H γ) :
    c ∈ forcedOne H γ ⊤ :=
  ⟨mem_PSet_empty hc, forces_top _⟩

theorem forcedOne_mono {H : Th → LayerSpec} {γ : Th} {φ : RO (PG H γ)} {p p' : Cond}
    (hp' : p' ∈ Cset H γ) (hp : p ∈ Cset H γ) (hle : (⟨p', hp'⟩ : CT H γ) ≤ ⟨p, hp⟩)
    (h : p ∈ forcedOne H γ φ) : p' ∈ forcedOne H γ φ := by
  obtain ⟨_, hf⟩ := h
  exact ⟨mem_PSet_empty hp', Forces.mono hf ⟨hle, le_rfl⟩⟩

theorem forcedOne_of_le {H : Th → LayerSpec} {γ : Th} {φ ψ : RO (PG H γ)} {p : Cond}
    (h : p ∈ forcedOne H γ φ) (hφψ : φ ≤ ψ) : p ∈ forcedOne H γ ψ :=
  ⟨h.1, Forces.of_le h.2 hφψ⟩

theorem forces_forcedOneRO {H : Th → LayerSpec} {γ : Th} {φ : RO (PG H γ)} {c : CT H γ}
    (h : c.val ∈ forcedOne H γ φ) : c ⊩ forcedOneRO H γ φ :=
  RO.subset_reg h

theorem legal_mono {ξ : Th} {r r₀ : Cond} {x : LDatum} (hr : r ∈ Cset (Hs ξ) ξ)
    (hr₀ : r₀ ∈ Cset (Hs ξ) ξ) (hle : (⟨r, hr⟩ : CT (Hs ξ) ξ) ≤ ⟨r₀, hr₀⟩)
    (h : r₀ ∈ (spec ξ).legal x) : r ∈ (spec ξ).legal x := by
  rw [spec_legal] at h ⊢
  split_ifs at h ⊢
  · obtain ⟨_, h1, h2, h3, h4, h5⟩ := h
    exact ⟨hr, h1, h2, h3, fun t ζ y hy =>
      ⟨(h4 t ζ y hy).1, forcedOne_mono hr hr₀ hle (h4 t ζ y hy).2⟩, h5⟩
  · exact ⟨hr, h.2⟩
  · exact ⟨hr, h.2⟩

theorem side_nonempty {ξ : Th} {r : Cond} {x : LDatum} (h : r ∈ (spec ξ).legal x) :
    ∀ s ∈ x.t.side, s.d.Nonempty := by
  rw [spec_legal] at h
  split_ifs at h
  · exact fun s hs => (h.2.2.2.2.2 s hs).1
  · intro s hs
    rw [h.2.1] at hs
    simp [TData.empty] at hs
  · intro s hs
    rw [h.2] at hs
    simp [LDatum.empty, TData.empty] at hs

/-- The forced rules hold when there are no nonempty new slots. -/
theorem tRules_of_noNew {H : Th → LayerSpec} {γ : Th} {x' x : TData}
    (hside : ∀ s ∈ x.side, s.d.Nonempty)
    (hnew : ∀ t ξ, x.height ≤ ξ → ξ < x'.height → x'.stem t ξ = none) (c : CT H γ) :
    c ⊩ tRules H γ x' x := by
  unfold tRules
  refine forces_iInf.2 fun s => forces_iInf.2 fun hs => forces_inf.2 ⟨?_, ?_⟩
  · refine forces_iInf.2 fun ξs => forces_iInf.2 fun hN => ?_
    exfalso
    obtain ⟨i, hi⟩ := hside s hs
    obtain ⟨h1, h2, h3⟩ := hN.1 i hi
    exact h3 (hnew _ _ h1 h2)
  · refine forces_iInf.2 fun e => forces_iInf.2 fun he => forces_iInf.2 fun _ =>
      forces_iInf.2 fun ξs => forces_iInf.2 fun hN => ?_
    exfalso
    obtain ⟨i, hi⟩ := he
    obtain ⟨h1, h2, h3⟩ := hN.1 i hi
    exact h3 (hnew _ _ h1 h2)

/-- The forced rules hold over a datum with empty side set. -/
theorem tRules_of_side_empty {H : Th → LayerSpec} {γ : Th} {x' x : TData} (hx : x.side = ∅)
    (c : CT H γ) : c ⊩ tRules H γ x' x := by
  unfold tRules
  refine forces_iInf.2 fun s => forces_iInf.2 fun hs => ?_
  rw [hx] at hs
  exact absurd hs (Set.notMem_empty s)

/-- Reflexivity at a layer. -/
theorem le_refl_of_legal {ξ : Th} {r r₀ : Cond} {x : LDatum} (hr : r ∈ Cset (Hs ξ) ξ)
    (h : r₀ ∈ (spec ξ).legal x) : r ∈ (spec ξ).le x x := by
  rw [spec_le]
  split_ifs with hT hR
  · refine ⟨hr, subset_rfl, le_rfl, fun _ _ _ _ => rfl, subset_rfl, ?_⟩
    exact tRules_of_noNew (side_nonempty h) (fun _ _ h1 h2 => absurd h2 (not_lt.2 h1)) _
  · refine ⟨hr, subset_rfl, le_rfl, fun _ _ _ _ => rfl, ?_⟩
    intro r' _ _ _ _ ζ h1 h2
    exact absurd h2 (not_lt.2 h1)
  · exact hr

/-- Every datum strengthens the empty datum. -/
theorem le_empty {ξ : Th} {r : Cond} {x' : LDatum} (hr : r ∈ Cset (Hs ξ) ξ) :
    r ∈ (spec ξ).le x' LDatum.empty := by
  rw [spec_le]
  split_ifs with hT hR
  · refine ⟨hr, fun _ h => by simp [LDatum.empty, TData.empty] at h, Om1.zero_le _,
      fun _ h => by simp [LDatum.empty, TData.empty] at h,
      fun _ h => by simp [LDatum.empty, TData.empty] at h, ?_⟩
    exact tRules_of_side_empty rfl _
  · refine ⟨hr, fun _ h => by simp [LDatum.empty, RData.empty] at h, Om1.zero_le _,
      fun _ h => by simp [LDatum.empty, RData.empty] at h,
      fun _ h => by simp [LDatum.empty, RData.empty] at h⟩
  · exact hr

/-! ## Single steps of the order of `C_α`, prefix replacement -/

/-- Layerwise criterion for one step `r ≤ r'` of the order of `C_α`: at each layer `η < α`, assuming
that the prefix of `r` below `η` is a condition stronger than that of `r'`, the datum of `r` at
`η` is legal and strengthens that of `r'`. -/
theorem step_of_layers {α : WithTop Th} {r r' : Cond} (hr' : r' ∈ Cs α) (hs : r.Small)
    (hz : ∀ η : Th, ¬ (η : WithTop Th) < α → r η = LDatum.empty)
    (h : ∀ η : Th, ∀ hηα : (η : WithTop Th) < α, ∀ hη : r.restrict η ∈ Cset (Hs η) η,
      (⟨r.restrict η, hη⟩ : CT (Hs η) η) ≤ ⟨r'.restrict η, restrict_mem hr' hηα⟩ →
      r.restrict η ∈ (spec η).legal (r η) ∧ r.restrict η ∈ (spec η).le (r η) (r' η)) :
    r ∈ Cs α ∧ Rle spec α r r' := by
  have key : ∀ η : Th, (η : WithTop Th) < α →
      r.restrict η ∈ (spec η).legal (r η) ∧ r.restrict η ∈ (spec η).le (r η) (r' η) := by
    intro η
    induction η using WellFoundedLT.induction with
    | _ η IH =>
      intro hηα
      have hlt : ∀ ξ < η, (ξ : WithTop Th) < α := fun ξ hξ =>
        lt_trans (ThL.coe_lt_coe.2 hξ) hηα
      have hm : r.restrict η ∈ Cset (Hs η) η :=
        mem_Cset_Hs hs fun ξ hξ => (IH ξ hξ (hlt ξ hξ)).1
      exact h η hηα hm (Relation.ReflTransGen.single (rle_Hs fun ξ hξ => (IH ξ hξ (hlt ξ hξ)).2))
  exact ⟨⟨hs, hz, fun η hη => (key η hη).1⟩, fun η hη => (key η hη).2⟩

/-- Layerwise criterion for `Rle` between two conditions of `C_α`. -/
theorem rle_of_layers {α : WithTop Th} {r r' : Cond} (hr : r ∈ Cs α)
    (h : ∀ η : Th, (η : WithTop Th) < α → r.restrict η ∈ (spec η).le (r η) (r' η)) :
    Rle spec α r r' := h

theorem splice_lt {c p : Cond} {γ ξ : Th} (h : ξ < γ) : c.splice p γ ξ = c ξ := if_pos h

theorem splice_not_lt {c p : Cond} {γ ξ : Th} (h : ¬ ξ < γ) : c.splice p γ ξ = p ξ := if_neg h

theorem splice_restrict_of_le {c p : Cond} {γ η : Th} (h : η ≤ γ) :
    (c.splice p γ).restrict η = c.restrict η := by
  funext ξ
  by_cases hξ : ξ < η
  · rw [restrict_lt hξ, restrict_lt hξ, splice_lt (lt_of_lt_of_le hξ h)]
  · rw [restrict_not_lt hξ, restrict_not_lt hξ]

theorem splice_small {c p : Cond} (hc : c.Small) (hp : p.Small) (γ : Th) :
    (c.splice p γ).Small := by
  refine ⟨(hc.1.union hp.1).mono fun ξ hξ => ?_, fun ξ => ?_⟩
  · by_cases h : ξ < γ
    · left
      show c ξ ≠ LDatum.empty
      rw [← splice_lt (c := c) (p := p) h]; exact hξ
    · right
      show p ξ ≠ LDatum.empty
      rw [← splice_not_lt (c := c) (p := p) h]; exact hξ
  · by_cases h : ξ < γ
    · rw [splice_lt h]; exact hc.2 ξ
    · rw [splice_not_lt h]; exact hp.2 ξ

/-- Prefix replacement (§2.5, "the stronger condition may replace the prefix and keep the data
after it"): if `c ≤ p|γ` in `C_γ`, then `c` followed by `p` from `γ` on is a condition of `C_α`
below `p`. -/
theorem splice_mem_le {α : WithTop Th} {γ : Th} (hγα : (γ : WithTop Th) < α) {p : Cond}
    (hp : p ∈ Cs α) {c : Cond} (hc : c ∈ Cset (Hs γ) γ)
    (hcp : (⟨c, hc⟩ : CT (Hs γ) γ) ≤ ⟨p.restrict γ, restrict_mem hp hγα⟩) :
    c.splice p γ ∈ Cs α ∧ Cle α (c.splice p γ) p := by
  refine Relation.ReflTransGen.head_induction_on
    (motive := fun (a : CT (Hs γ) γ) _ => a.val.splice p γ ∈ Cs α ∧ Cle α (a.val.splice p γ) p)
    hcp ?_ ?_
  · have he : (p.restrict γ).splice p γ = p := by
      funext ξ
      by_cases h : ξ < γ
      · rw [splice_lt h, restrict_lt h]
      · rw [splice_not_lt h]
    show (p.restrict γ).splice p γ ∈ Cs α ∧ Cle α ((p.restrict γ).splice p γ) p
    rw [he]
    exact ⟨hp, Cle.refl hp⟩
  · intro a b hab _ IH
    have hstep : a.val.splice p γ ∈ Cs α ∧ Rle spec α (a.val.splice p γ) (b.val.splice p γ) := by
      refine step_of_layers IH.1 (splice_small a.mem.1 hp.1 γ) ?_ ?_
      · intro η hη
        have hγη : ¬ η < γ := fun h => hη (lt_trans (ThL.coe_lt_coe.2 h) hγα)
        rw [splice_not_lt hγη]
        exact hp.2.1 η hη
      · intro η hηα hη hle
        by_cases hlt : η < γ
        · rw [splice_lt hlt, splice_lt hlt, splice_restrict_of_le hlt.le]
          refine ⟨?_, ?_⟩
          · have := a.mem.2.2 η (ThL.coe_lt_coe.2 hlt)
            rwa [Hs_of_lt hlt] at this
          · have := hab η (ThL.coe_lt_coe.2 hlt)
            rwa [Hs_of_lt hlt] at this
        · rw [splice_not_lt hlt, splice_not_lt hlt]
          have hl' : (b.val.splice p γ).restrict η ∈ (spec η).legal (p η) := by
            have := IH.1.2.2 η hηα
            rwa [splice_not_lt hlt] at this
          have hl := legal_mono hη (restrict_mem IH.1 hηα) hle hl'
          exact ⟨hl, le_refl_of_legal hη hl⟩
    exact ⟨hstep.1, Cle.trans (cle_of_rle hstep.1 IH.1 hstep.2) IH.2⟩

/-- `c` below `γ`, the datum `x` at `γ`, `p` above `γ`. -/
def put (c p : Cond) (γ : Th) (x : LDatum) : Cond :=
  fun ξ => if ξ < γ then c ξ else if ξ = γ then x else p ξ

theorem put_lt {c p : Cond} {γ ξ : Th} {x : LDatum} (h : ξ < γ) : put c p γ x ξ = c ξ := if_pos h

theorem put_self {c p : Cond} {γ : Th} {x : LDatum} : put c p γ x γ = x := by
  simp [put]

theorem put_gt {c p : Cond} {γ ξ : Th} {x : LDatum} (h : γ < ξ) : put c p γ x ξ = p ξ := by
  simp [put, not_lt.2 h.le, h.ne']

theorem put_restrict_of_le {c p : Cond} {γ η : Th} {x : LDatum} (h : η ≤ γ) :
    (put c p γ x).restrict η = c.restrict η := by
  funext ξ
  by_cases hξ : ξ < η
  · rw [restrict_lt hξ, restrict_lt hξ, put_lt (lt_of_lt_of_le hξ h)]
  · rw [restrict_not_lt hξ, restrict_not_lt hξ]

theorem put_small {c p : Cond} (hc : c.Small) (hp : p.Small) (γ : Th) {x : LDatum}
    (hx : x.t.Small ∧ x.r.Small) : (put c p γ x).Small := by
  refine ⟨((hc.1.union hp.1).union (Set.countable_singleton γ)).mono fun ξ hξ => ?_, fun ξ => ?_⟩
  · rcases lt_trichotomy ξ γ with h | h | h
    · left; left
      show c ξ ≠ LDatum.empty
      rw [← put_lt (c := c) (p := p) (x := x) h]; exact hξ
    · right; exact h
    · left; right
      show p ξ ≠ LDatum.empty
      rw [← put_gt (c := c) (p := p) (x := x) h]; exact hξ
  · rcases lt_trichotomy ξ γ with h | h | h
    · rw [put_lt h]; exact hc.2 ξ
    · rw [h, put_self]; exact hx
    · rw [put_gt h]; exact hp.2 ξ

/-- Replacing the prefix below `γ` by a stronger `c` and the datum at `γ` by a datum `x` that is
legal over `c` and strengthens `p γ` over `c` gives a condition of `C_α` below `p`. -/
theorem put_mem_le {α : WithTop Th} {γ : Th} (hγα : (γ : WithTop Th) < α) {p : Cond}
    (hp : p ∈ Cs α) {c : Cond} (hc : c ∈ Cset (Hs γ) γ)
    (hcp : (⟨c, hc⟩ : CT (Hs γ) γ) ≤ ⟨p.restrict γ, restrict_mem hp hγα⟩)
    {x : LDatum} (hxs : x.t.Small ∧ x.r.Small) (hxl : c ∈ (spec γ).legal x)
    (hxle : c ∈ (spec γ).le x (p γ)) :
    put c p γ x ∈ Cs α ∧ Cle α (put c p γ x) p := by
  obtain ⟨hsm, hsle⟩ := splice_mem_le hγα hp hc hcp
  have hstep : put c p γ x ∈ Cs α ∧ Rle spec α (put c p γ x) (c.splice p γ) := by
    refine step_of_layers hsm (put_small hc.1 hp.1 γ hxs) ?_ ?_
    · intro η hη
      have hγη : γ < η := by
        by_contra h'
        exact hη (lt_of_le_of_lt (ThL.coe_le_coe.2 (not_lt.1 h')) hγα)
      rw [put_gt hγη]
      exact hp.2.1 η hη
    · intro η hηα hη hle
      rcases lt_trichotomy η γ with hlt | heq | hgt
      · rw [put_lt hlt, splice_lt hlt, put_restrict_of_le hlt.le]
        have hl : c.restrict η ∈ (spec η).legal (c η) := by
          have := hc.2.2 η (ThL.coe_lt_coe.2 hlt)
          rwa [Hs_of_lt hlt] at this
        exact ⟨hl, le_refl_of_legal (by rw [← put_restrict_of_le (p := p) (x := x) hlt.le]; exact hη) hl⟩
      · subst heq
        rw [put_self, splice_not_lt (lt_irrefl _), put_restrict_of_le le_rfl,
          Cset_restrict_self hc]
        exact ⟨hxl, hxle⟩
      · rw [put_gt hgt, splice_not_lt (not_lt.2 hgt.le)]
        have hl' : (c.splice p γ).restrict η ∈ (spec η).legal (p η) := by
          have := hsm.2.2 η hηα
          rwa [splice_not_lt (not_lt.2 hgt.le)] at this
        have hl := legal_mono hη (restrict_mem hsm hηα) hle hl'
        exact ⟨hl, le_refl_of_legal hη hl⟩
  exact ⟨hstep.1, Cle.trans (cle_of_rle hstep.1 hsm hstep.2) hsle⟩

/-- `put` with the old prefix: only the datum at `γ` changes. -/
theorem put_self_mem_le {α : WithTop Th} {γ : Th} (hγα : (γ : WithTop Th) < α) {p : Cond}
    (hp : p ∈ Cs α) {x : LDatum} (hxs : x.t.Small ∧ x.r.Small)
    (hxl : p.restrict γ ∈ (spec γ).legal x) (hxle : p.restrict γ ∈ (spec γ).le x (p γ)) :
    put (p.restrict γ) p γ x ∈ Cs α ∧ Cle α (put (p.restrict γ) p γ x) p :=
  put_mem_le hγα hp (restrict_mem hp hγα) le_rfl hxs hxl hxle

theorem put_restrict_eq {p : Cond} {γ ξ : Th} {x : LDatum} (h : ξ ≠ γ) :
    put (p.restrict γ) p γ x ξ = p ξ := by
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [put_lt h', restrict_lt h']
  · rw [put_gt h']

/-! ## Facts about codes used by the rules -/

section Codes

variable {P W : Type} [Preorder P]

theorem tupleStemF_congr {x x' : ℕ → Bits P} {d : Finset ℕ} (h : ∀ i ∈ d, x i = x' i) (m : ℕ)
    (ρ : LevelStem d m) : tupleStemF x d m ρ = tupleStemF x' d m ρ := by
  unfold tupleStemF
  congr 1
  funext ik
  rw [h ik.1 ik.1.2]

/-- `[x ∈ F]` only reads the coordinates of `F`. -/
theorem memF_congr (atom : W → Set P) (F : ColorCode W) {x x' : ℕ → Bits P}
    (h : ∀ i ∈ F.dim, x i = x' i) : memF atom F x = memF atom F x' := by
  unfold memF
  simp only [tupleStemF_congr h]

/-- The formal section only reads the point codes at its coordinates. -/
theorem meetsF_sec_congr (atom : W → Set P) (F : ColorCode W) (e : Finset ℕ)
    {y y' : ℕ → PtCode W} (h : ∀ i ∈ e, y i = y' i) (σ : Stem) :
    meetsF atom (.sec F e y) σ = meetsF atom (.sec F e y') σ := by
  have key : ∀ (m : ℕ) (ρ : LevelStem e m),
      tupleStemF (fun i => (y i).bits atom) e m ρ = tupleStemF (fun i => (y' i).bits atom) e m ρ :=
    fun m ρ => tupleStemF_congr (fun i hi => by simp only [h i hi]) m ρ
  simp only [meetsF, key]

theorem val_BF_iff_self (φ : BForm P) : (BF.iff φ φ).val = ⊤ := by
  show (BForm.and (BForm.imp φ φ) (BForm.imp φ φ)).val = ⊤
  simp only [BForm.val_and, BForm.val_imp, himp_self, inf_top_eq]

theorem val_bigAnd_eq_top {ι : Type} [Countable ι] {f : ι → BForm P} (h : ∀ i, (f i).val = ⊤) :
    (BF.bigAnd f).val = ⊤ := by
  show (BForm.iInf _).val = ⊤
  rw [BForm.val_iInf]
  refine iInf_eq_top.2 fun n => ?_
  split
  · exact h _
  · show (BForm.top : BForm P).val = ⊤
    exact BForm.val_top

/-- Two color codes with the same box-meeting statements are forced equal. -/
theorem eqColorF_val_eq_top (atom : W → Set P) {F F' : ColorCode W}
    (h : ∀ σ, meetsF atom F' σ = meetsF atom F σ) : (eqColorF atom F F').val = ⊤ := by
  unfold eqColorF
  simp only [h]
  exact val_bigAnd_eq_top fun _ => val_BF_iff_self _

end Codes

theorem PtCode.empty_words : (⟨∅⟩ : PCode).words = ∅ := by
  ext w
  simp [PtCode.words]

theorem CCode.nodes_sec (F : CCode) (e : Finset ℕ) (y : ℕ → PCode) :
    CCode.nodes (ColorCode.sec F e y) = F.nodes ∪ ⋃ i, (y i).nodes := by
  ext n
  simp only [CCode.nodes, PCode.nodes, ColorCode.words, Set.mem_iUnion, Set.mem_union,
    exists_prop]
  constructor
  · rintro ⟨w, hw | ⟨i, hi⟩, hn⟩
    · exact Or.inl ⟨w, hw, hn⟩
    · exact Or.inr ⟨i, w, hi, hn⟩
  · rintro (⟨w, hw, hn⟩ | ⟨i, w, hi, hn⟩)
    · exact ⟨w, Or.inl hw, hn⟩
    · exact ⟨w, Or.inr ⟨i, hi⟩, hn⟩

theorem CCode.nodes_dop (F : CCode) (e : Finset ℕ) (σ τ : Stem) :
    CCode.nodes (ColorCode.dop F e σ τ) = F.nodes := rfl

/-! ## Side items and their closure under (1) -/

/-- A side item fit for the `T` layer `γ` whose listed parents are `pars`. -/
def SideOK (γ : Th) (pars : Set Node) (s : SideItem) : Prop :=
  s.d.Nonempty ∧ (∀ i, s.par i ∈ pars) ∧ s.F.dim = s.d ∧ s.F.nodes ⊆ Dlt γ ∧ s.F.Ctbl ∧
    ∀ w ∈ s.F.words, w.Fin

theorem SideOK.mono {γ : Th} {pars pars' : Set Node} (h : pars ⊆ pars') {s : SideItem}
    (hs : SideOK γ pars s) : SideOK γ pars' s :=
  ⟨hs.1, fun i => h (hs.2.1 i), hs.2.2⟩

/-- The side items obtained from `s` by one formal operation (1). -/
def dopItems (s : SideItem) : Set SideItem :=
  {s' | ∃ e : Finset ℕ, e.Nonempty ∧ e ⊂ s.d ∧ ∃ σ τ : FStem (s.d \ e),
    Crossing (s.d \ e) σ.toStem τ.toStem ∧ s' = ⟨e, s.par, .dop s.F e σ.toStem τ.toStem⟩}

/-- One closure step. -/
def dopStep (S : Set SideItem) : Set SideItem := S ∪ ⋃ s ∈ S, dopItems s

/-- The closure of a set of side items under the formal operations (1). -/
def dopClosure (S : Set SideItem) : Set SideItem := ⋃ n : ℕ, dopStep^[n] S

theorem subset_dopClosure (S : Set SideItem) : S ⊆ dopClosure S := fun s hs =>
  Set.mem_iUnion.2 ⟨0, hs⟩

theorem dopClosure_mono {S S' : Set SideItem} (h : S ⊆ S') : dopClosure S ⊆ dopClosure S' := by
  have key : ∀ n, dopStep^[n] S ⊆ dopStep^[n] S' := by
    intro n
    induction n with
    | zero => exact h
    | succ n IH =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact Set.union_subset_union IH (Set.biUnion_subset_biUnion_left IH)
  exact Set.iUnion_mono key

theorem dopItems_subset_closure {S : Set SideItem} {s : SideItem} (hs : s ∈ dopClosure S) :
    dopItems s ⊆ dopClosure S := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hs
  intro s' hs'
  refine Set.mem_iUnion.2 ⟨n + 1, ?_⟩
  rw [Function.iterate_succ_apply']
  exact Or.inr (Set.mem_biUnion hn hs')

theorem dopItems_countable (s : SideItem) : (dopItems s).Countable := by
  refine (Set.countable_iUnion fun e : Finset ℕ =>
    Set.countable_range fun στ : FStem (s.d \ e) × FStem (s.d \ e) =>
      (⟨e, s.par, .dop s.F e στ.1.toStem στ.2.toStem⟩ : SideItem)).mono ?_
  rintro s' ⟨e, -, -, σ, τ, -, rfl⟩
  exact Set.mem_iUnion.2 ⟨e, ⟨(σ, τ), rfl⟩⟩

theorem dopClosure_countable {S : Set SideItem} (hS : S.Countable) : (dopClosure S).Countable := by
  refine Set.countable_iUnion fun n => ?_
  induction n with
  | zero => exact hS
  | succ n IH =>
    rw [Function.iterate_succ_apply']
    exact IH.union (IH.biUnion fun s _ => dopItems_countable s)

theorem SideOK.dop {γ : Th} {pars : Set Node} {s : SideItem} (hs : SideOK γ pars s) :
    ∀ s' ∈ dopItems s, SideOK γ pars s' := by
  rintro s' ⟨e, he, hes, σ, τ, -, rfl⟩
  exact ⟨he, hs.2.1, rfl, hs.2.2.2.1, hs.2.2.2.2⟩

theorem SideOK.closure {γ : Th} {pars : Set Node} {S : Set SideItem}
    (hS : ∀ s ∈ S, SideOK γ pars s) : ∀ s ∈ dopClosure S, SideOK γ pars s := by
  have key : ∀ n, ∀ s ∈ dopStep^[n] S, SideOK γ pars s := by
    intro n
    induction n with
    | zero => exact hS
    | succ n IH =>
      rw [Function.iterate_succ_apply']
      rintro s (hs | hs)
      · exact IH s hs
      · obtain ⟨s₀, hs₀, hs'⟩ := Set.mem_iUnion₂.1 hs
        exact (IH s₀ hs₀).dop s hs'
  intro s hs
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hs
  exact key n s hn

/-- The side-set clause of `tLegal` for a closure of fit items. -/
theorem side_clause_of_closure {γ : Th} {pars : Set Node} {S : Set SideItem}
    (hS : ∀ s ∈ S, SideOK γ pars s) :
    ∀ s ∈ dopClosure S, s.d.Nonempty ∧ (∀ i, s.par i ∈ pars) ∧ s.F.dim = s.d ∧
      s.F.nodes ⊆ nodesBelow (Hs γ) γ ∧
      ∀ e : Finset ℕ, e.Nonempty → e ⊂ s.d → ∀ σ τ : FStem (s.d \ e),
        Crossing (s.d \ e) σ.toStem τ.toStem →
          (⟨e, s.par, .dop s.F e σ.toStem τ.toStem⟩ : SideItem) ∈ dopClosure S := by
  intro s hs
  have hok := SideOK.closure hS s hs
  refine ⟨hok.1, hok.2.1, hok.2.2.1, by rw [nodesBelow_Hs]; exact hok.2.2.2.1, ?_⟩
  intro e he hes σ τ hc
  exact dopItems_subset_closure hs ⟨e, he, hes, σ, τ, hc, rfl⟩

/-! ## Unpacking legality at a `T` layer -/

/-- What legality of a `T` datum over a prefix gives. -/
structure TLegalFacts (γ : Th) (x : TData) : Prop where
  small : x.Small
  parents : x.parents ⊆ D γ
  stemNodes : ∀ t ξ y, x.stem t ξ = some y → y.nodes ⊆ imageOf t
  side : ∀ s ∈ x.side, SideOK γ x.parents s

theorem tLegalFacts {γ : Th} (hγ : γ.IsT) {c : Cond} {X : LDatum} (h : c ∈ (spec γ).legal X) :
    TLegalFacts γ X.t := by
  rw [spec_legal_T hγ] at h
  obtain ⟨-, -, hsm, hpar, hstem, hside⟩ := h
  refine ⟨hsm, hpar, fun t ξ y hy => (hstem t ξ y hy).1, fun s hs => ?_⟩
  obtain ⟨h1, h2, h3, h4, -⟩ := hside s hs
  exact ⟨h1, h2, h3, by rw [← nodesBelow_Hs]; exact h4, (hsm.2.2.2.2 s hs).1,
    (hsm.2.2.2.2 s hs).2⟩

theorem stem_none_of_le {x : TData} (hx : x.Small) {t : Node} {ξ : Om1} (h : x.height ≤ ξ) :
    x.stem t ξ = none := by
  by_contra hne
  exact absurd (hx.2.2.1 t ξ hne).2 (not_lt.2 h)

/-- Facts about the point codes filled in the slots (or the empty code). -/
theorem tupleCodes_facts {γ : Th} (hγ : γ.IsT) {x : TData} (hx : TLegalFacts γ x)
    (par : ℕ → Node) (ξs : ℕ → Om1) (i : ℕ) :
    (tupleCodes x par ξs i).Ctbl ∧ (∀ w ∈ (tupleCodes x par ξs i).words, w.Fin) ∧
      (tupleCodes x par ξs i).nodes ⊆ Dlt γ := by
  unfold tupleCodes
  cases hy : x.stem (par i) (ξs i) with
  | none =>
    simp only [Option.getD_none]
    refine ⟨Set.countable_empty, fun w hw => by simp [PtCode.empty_words] at hw, ?_⟩
    intro n hn
    simp [PCode.nodes, PtCode.empty_words] at hn
  | some y =>
    simp only [Option.getD_some]
    have hsm := hx.small.2.2.2.1 _ _ y hy
    have hpar : par i ∈ D γ := hx.parents (hx.small.2.2.1 _ _ (by rw [hy]; simp)).1
    refine ⟨hsm.1, hsm.2, ?_⟩
    rw [← nodesBelow_Hs]
    exact (hx.stemNodes _ _ y hy).trans (imageOf_subset hγ hpar)

/-! ## The shape of the strengthening relation -/

/-- The shape part of the strengthening relation of `T` data. -/
structure TExt (x' x : TData) : Prop where
  parents : x.parents ⊆ x'.parents
  height : x.height ≤ x'.height
  stem : ∀ t ∈ x.parents, ∀ ξ < x.height, x'.stem t ξ = x.stem t ξ
  side : x.side ⊆ x'.side

theorem TExt.refl (x : TData) : TExt x x :=
  ⟨subset_rfl, le_rfl, fun _ _ _ _ => rfl, subset_rfl⟩

theorem TExt.trans {x'' x' x : TData} (h2 : TExt x'' x') (h1 : TExt x' x) : TExt x'' x :=
  ⟨h1.parents.trans h2.parents, h1.height.trans h2.height, fun t ht ξ hξ =>
    (h2.stem t (h1.parents ht) ξ (lt_of_lt_of_le hξ h1.height)).trans (h1.stem t ht ξ hξ),
    h1.side.trans h2.side⟩

theorem TExt.of_tLe {H : Th → LayerSpec} {γ : Th} {x' x : LDatum} {p : Cond}
    (h : p ∈ tLe H γ x' x) : TExt x'.t x.t := by
  obtain ⟨-, h1, h2, h3, h4, -⟩ := h
  exact ⟨h1, h2, h3, h4⟩

/-- The `T` datum with a new height. -/
def _root_.OCA.TData.raise (x : TData) (ζ : Om1) : TData := ⟨x.parents, ζ, x.stem, x.side⟩

/-- The `T` datum with the side items `S` added (their parents listed with empty stems) and the side
set closed under (1). -/
def _root_.OCA.TData.addSide (x : TData) (S : Set SideItem) : TData :=
  ⟨x.parents ∪ ⋃ s ∈ S, Set.range s.par, x.height, x.stem, dopClosure (x.side ∪ S)⟩

/-- The `T` datum with the parents `Ps` (empty stems) and the side items `S` added (their parents
listed with empty stems) and the side set closed under (1). -/
def _root_.OCA.TData.addParentsSide (x : TData) (Ps : Set Node) (S : Set SideItem) : TData :=
  ⟨x.parents ∪ Ps ∪ ⋃ s ∈ S, Set.range s.par, x.height, x.stem, dopClosure (x.side ∪ S)⟩

/-- The sections required by rule 2 when the slot of `t` is filled with `w`. -/
def fillSecs (x : TData) (t : Node) (w : PCode) : Set SideItem :=
  {s' | ∃ s ∈ x.side, ∃ k ∈ s.d, s.par k = t ∧ {k} ⊂ s.d ∧
    s' = ⟨s.d \ {k}, s.par, .sec s.F {k} (fun _ => w)⟩}

theorem fillSecs_countable {x : TData} (hx : x.side.Countable) (t : Node) (w : PCode) :
    (fillSecs x t w).Countable := by
  refine (hx.biUnion fun s _ => Set.countable_range fun k : ℕ =>
    (⟨s.d \ {k}, s.par, .sec s.F {k} (fun _ => w)⟩ : SideItem)).mono ?_
  rintro _ ⟨s, hs, k, -, -, -, rfl⟩
  exact Set.mem_biUnion hs ⟨k, rfl⟩

/-- The `T` datum with the slot `(t, ξ)` filled with `w`, the height raised to `h₁`, `t` listed, and
the sections of rule 2 added (closed under (1)). -/
def _root_.OCA.TData.fillSlot (x : TData) (t : Node) (ξ h₁ : Om1) (w : PCode) : TData :=
  ⟨insert t x.parents, h₁, fun t' ξ' => if t' = t ∧ ξ' = ξ then some w else x.stem t' ξ',
    dopClosure (x.side ∪ fillSecs x t w)⟩

/-- The point codes of the slots `ξs` on the positions `e` (the empty code elsewhere). -/
def canonCodes (x : TData) (par : ℕ → Node) (e : Finset ℕ) (ξs : ℕ → Om1) : ℕ → PCode :=
  fun i => if i ∈ e then tupleCodes x par ξs i else ⟨∅⟩

theorem canonCodes_congr {x : TData} {par : ℕ → Node} {e : Finset ℕ} {ξs ξs' : ℕ → Om1}
    (h : ∀ i ∈ e, ξs i = ξs' i) : canonCodes x par e ξs = canonCodes x par e ξs' := by
  funext i
  unfold canonCodes tupleCodes
  split_ifs with hi
  · rw [h i hi]
  · rfl

theorem canonCodes_facts {γ : Th} (hγ : γ.IsT) {x : TData} (hx : TLegalFacts γ x)
    (par : ℕ → Node) (e : Finset ℕ) (ξs : ℕ → Om1) (i : ℕ) :
    (canonCodes x par e ξs i).Ctbl ∧ (∀ w ∈ (canonCodes x par e ξs i).words, w.Fin) ∧
      (canonCodes x par e ξs i).nodes ⊆ Dlt γ := by
  unfold canonCodes
  split_ifs
  · exact tupleCodes_facts hγ hx par ξs i
  · refine ⟨Set.countable_empty, fun w hw => by simp [PtCode.empty_words] at hw, ?_⟩
    intro n hn
    simp [PCode.nodes, PtCode.empty_words] at hn

/-- The sections required by rule 2 for the side items of `x` and the new slots of `x'` over `x`
(one item for each choice of slots on the positions `e`). -/
def secItems (x' x : TData) : Set SideItem :=
  {s' | ∃ s ∈ x.side, ∃ e : Finset ℕ, e.Nonempty ∧ e ⊂ s.d ∧ ∃ ξs, NewSlots x' x e s.par ξs ∧
    s' = ⟨s.d \ e, s.par, .sec s.F e (canonCodes x' s.par e ξs)⟩}

theorem secItems_countable {x' x : TData} (hx : x.side.Countable) :
    (secItems x' x).Countable := by
  haveI : Countable ↥(Set.Iio x'.height) := (Om1.countable_Iio _).to_subtype
  refine (hx.biUnion fun s _ => Set.countable_iUnion fun e : Finset ℕ =>
    Set.countable_range fun φ : ↥e → ↥(Set.Iio x'.height) =>
      (⟨s.d \ e, s.par, .sec s.F e (canonCodes x' s.par e
        (fun i => if h : i ∈ e then (φ ⟨i, h⟩).1 else Om1.zero))⟩ : SideItem)).mono ?_
  rintro _ ⟨s, hs, e, -, -, ξs, hN, rfl⟩
  refine Set.mem_biUnion hs (Set.mem_iUnion.2 ⟨e, ⟨fun i => ⟨ξs i.1, (hN.1 i.1 i.2).2.1⟩, ?_⟩⟩)
  have hc : canonCodes x' s.par e (fun i => if h : i ∈ e then ξs i else Om1.zero) =
      canonCodes x' s.par e ξs := canonCodes_congr fun i hi => by rw [dif_pos hi]
  simp only [hc]

/-- The datum `x'` with the side set of `x` and the sections of rule 2 added (closed under (1)). -/
def _root_.OCA.TData.joinSide (x' x : TData) : TData :=
  ⟨x'.parents, x'.height, x'.stem, dopClosure (x'.side ∪ x.side ∪ secItems x' x)⟩

namespace T

variable {α : WithTop Th} {γ : Th}

/-- The `T`-layer data (listed parents, heights, stems below the old height, side sets) are kept
along the order of `C_α`. -/
theorem ext_of_cle (hγ : γ.IsT) (hγα : (γ : WithTop Th) < α) {q p : Cond} (h : Cle α q p) :
    TExt (q γ).t (p γ).t := by
  obtain ⟨hq, hp, hle⟩ := h
  change Relation.ReflTransGen (fun a b : CT spec α => Rle spec α a.val b.val) ⟨q, hq⟩ ⟨p, hp⟩
    at hle
  suffices H : ∀ b : CT spec α,
      Relation.ReflTransGen (fun a b : CT spec α => Rle spec α a.val b.val) ⟨q, hq⟩ b →
        TExt (q γ).t (b.val γ).t from H _ hle
  intro b hb
  induction hb with
  | refl => exact TExt.refl _
  | tail _ hbc IH =>
    have h := hbc γ hγα
    rw [spec_le_T hγ] at h
    exact TExt.trans IH (TExt.of_tLe h)

/-- §2.3: "可任意升高并填空". The height of the layer `γ` can be raised to any `ζ`, all new slots
being empty; nothing else changes. -/
theorem raise (hγ : γ.IsT) (hγα : (γ : WithTop Th) < α) {p : Cond} (hp : p ∈ Cs α) {ζ : Om1}
    (hζ : (p γ).t.height ≤ ζ) :
    ∃ q ∈ Cs α, Cle α q p ∧ (q γ).t = (p γ).t.raise ζ ∧ ∀ ξ, ξ ≠ γ → q ξ = p ξ := by
  have hl0 := hp.2.2 γ hγα
  have hl := hl0
  rw [spec_legal_T hγ] at hl
  obtain ⟨hc, hrE, hsm, hpar, hstem, hside⟩ := hl
  have hXs : ((p γ).t.raise ζ).Small := ⟨hsm.1, hsm.2.1, fun t ξ h =>
    ⟨(hsm.2.2.1 t ξ h).1, lt_of_lt_of_le (hsm.2.2.1 t ξ h).2 hζ⟩, hsm.2.2.2.1, hsm.2.2.2.2⟩
  have hXl : p.restrict γ ∈ (spec γ).legal ⟨(p γ).t.raise ζ, (p γ).r⟩ := by
    rw [spec_legal_T hγ]
    exact ⟨hc, hrE, hXs, hpar, hstem, hside⟩
  have hXle : p.restrict γ ∈ (spec γ).le ⟨(p γ).t.raise ζ, (p γ).r⟩ (p γ) := by
    rw [spec_le_T hγ]
    exact ⟨hc, subset_rfl, hζ, fun _ _ _ _ => rfl, subset_rfl,
      tRules_of_noNew (x' := (p γ).t.raise ζ) (side_nonempty hl0)
        (fun t ξ h1 _ => stem_none_of_le hsm h1) _⟩
  obtain ⟨hq, hqp⟩ := put_self_mem_le (x := ⟨(p γ).t.raise ζ, (p γ).r⟩) hγα hp
    ⟨hXs, (hp.1.2 γ).2⟩ hXl hXle
  exact ⟨_, hq, hqp, by rw [put_self], fun ξ hξ => put_restrict_eq hξ⟩

/-- §2.3: "任意可数个这样的项可在不动茎时加入并取封闭。加入父节点时允许先给它空茎填到当前高度".
Countably many fit side items (their parents in `D(γ)`) can be added without moving the stems; the
new parents get empty stems, and the side set is closed under (1). -/
theorem addSide (hγ : γ.IsT) (hγα : (γ : WithTop Th) < α) {p : Cond} (hp : p ∈ Cs α)
    {S : Set SideItem} (hS : S.Countable) (hSok : ∀ s ∈ S, SideOK γ (D γ) s) :
    ∃ q ∈ Cs α, Cle α q p ∧ (q γ).t = (p γ).t.addSide S ∧ ∀ ξ, ξ ≠ γ → q ξ = p ξ := by
  have hl0 := hp.2.2 γ hγα
  have hF := tLegalFacts hγ hl0
  have hl := hl0
  rw [spec_legal_T hγ] at hl
  obtain ⟨hc, hrE, hsm, hpar, hstem, -⟩ := hl
  have hok : ∀ s ∈ (p γ).t.side ∪ S, SideOK γ ((p γ).t.addSide S).parents s := by
    rintro s (hs | hs)
    · exact (hF.side s hs).mono Set.subset_union_left
    · exact ⟨(hSok s hs).1, fun i => Or.inr (Set.mem_biUnion hs ⟨i, rfl⟩), (hSok s hs).2.2⟩
  have hXs : ((p γ).t.addSide S).Small := by
    refine ⟨hsm.1.union (hS.biUnion fun s _ => Set.countable_range _),
      dopClosure_countable (hsm.2.1.union hS), fun t ξ h => ?_, hsm.2.2.2.1, fun s hs => ?_⟩
    · exact ⟨Or.inl (hsm.2.2.1 t ξ h).1, (hsm.2.2.1 t ξ h).2⟩
    · exact ⟨(SideOK.closure hok s hs).2.2.2.2.1, (SideOK.closure hok s hs).2.2.2.2.2⟩
  have hXl : p.restrict γ ∈ (spec γ).legal ⟨(p γ).t.addSide S, (p γ).r⟩ := by
    rw [spec_legal_T hγ]
    refine ⟨hc, hrE, hXs, Set.union_subset hpar ?_, hstem, side_clause_of_closure hok⟩
    refine Set.iUnion₂_subset fun s hs => ?_
    rintro _ ⟨i, rfl⟩
    exact (hSok s hs).2.1 i
  have hXle : p.restrict γ ∈ (spec γ).le ⟨(p γ).t.addSide S, (p γ).r⟩ (p γ) := by
    rw [spec_le_T hγ]
    exact ⟨hc, Set.subset_union_left, le_rfl, fun _ _ _ _ => rfl,
      Set.subset_union_left.trans (subset_dopClosure _),
      tRules_of_noNew (x' := (p γ).t.addSide S) (side_nonempty hl0)
        (fun _ _ h1 h2 => absurd h2 (not_lt.2 h1)) _⟩
  obtain ⟨hq, hqp⟩ := put_self_mem_le (x := ⟨(p γ).t.addSide S, (p γ).r⟩) hγα hp
    ⟨hXs, (hp.1.2 γ).2⟩ hXl hXle
  exact ⟨_, hq, hqp, by rw [put_self], fun ξ hξ => put_restrict_eq hξ⟩

/-- §2.3: "加入父节点时允许先给它空茎填到当前高度", "任意可数个这样的项可在不动茎时加入并取封闭".
Countably many parents `Ps ⊆ D(γ)` (with empty stems) and countably many fit side items are added;
height and stems are unchanged, the side set is closed under (1), the other layers are unchanged. -/
theorem addParentsSide (hγ : γ.IsT) (hγα : (γ : WithTop Th) < α) {p : Cond} (hp : p ∈ Cs α)
    {Ps : Set Node} (hPs : Ps.Countable) (hPD : Ps ⊆ D γ)
    {S : Set SideItem} (hS : S.Countable) (hSok : ∀ s ∈ S, SideOK γ (D γ) s) :
    ∃ q ∈ Cs α, Cle α q p ∧ (q γ).t = (p γ).t.addParentsSide Ps S ∧ ∀ ξ, ξ ≠ γ → q ξ = p ξ := by
  have hl0 := hp.2.2 γ hγα
  have hF := tLegalFacts hγ hl0
  have hl := hl0
  rw [spec_legal_T hγ] at hl
  obtain ⟨hc, hrE, hsm, hpar, hstem, -⟩ := hl
  have hok : ∀ s ∈ (p γ).t.side ∪ S, SideOK γ ((p γ).t.addParentsSide Ps S).parents s := by
    rintro s (hs | hs)
    · exact (hF.side s hs).mono (Set.subset_union_left.trans Set.subset_union_left)
    · exact ⟨(hSok s hs).1, fun i => Or.inr (Set.mem_biUnion hs ⟨i, rfl⟩), (hSok s hs).2.2⟩
  have hXs : ((p γ).t.addParentsSide Ps S).Small := by
    refine ⟨(hsm.1.union hPs).union (hS.biUnion fun s _ => Set.countable_range _),
      dopClosure_countable (hsm.2.1.union hS), fun t ξ h => ?_, hsm.2.2.2.1, fun s hs => ?_⟩
    · exact ⟨Or.inl (Or.inl (hsm.2.2.1 t ξ h).1), (hsm.2.2.1 t ξ h).2⟩
    · exact ⟨(SideOK.closure hok s hs).2.2.2.2.1, (SideOK.closure hok s hs).2.2.2.2.2⟩
  have hXl : p.restrict γ ∈ (spec γ).legal ⟨(p γ).t.addParentsSide Ps S, (p γ).r⟩ := by
    rw [spec_legal_T hγ]
    refine ⟨hc, hrE, hXs, Set.union_subset (Set.union_subset hpar hPD) ?_, hstem,
      side_clause_of_closure hok⟩
    refine Set.iUnion₂_subset fun s hs => ?_
    rintro _ ⟨i, rfl⟩
    exact (hSok s hs).2.1 i
  have hXle : p.restrict γ ∈ (spec γ).le ⟨(p γ).t.addParentsSide Ps S, (p γ).r⟩ (p γ) := by
    rw [spec_le_T hγ]
    exact ⟨hc, Set.subset_union_left.trans Set.subset_union_left, le_rfl, fun _ _ _ _ => rfl,
      Set.subset_union_left.trans (subset_dopClosure _),
      tRules_of_noNew (x' := (p γ).t.addParentsSide Ps S) (side_nonempty hl0)
        (fun _ _ h1 h2 => absurd h2 (not_lt.2 h1)) _⟩
  obtain ⟨hq, hqp⟩ := put_self_mem_le (x := ⟨(p γ).t.addParentsSide Ps S, (p γ).r⟩) hγα hp
    ⟨hXs, (hp.1.2 γ).2⟩ hXl hXle
  exact ⟨_, hq, hqp, by rw [put_self], fun ξ hξ => put_restrict_eq hξ⟩

/-- §2.3, first corollary, the adding part: "把该项放入侧集即得。对可数多项可取共同的界".
Countably many fit side items (finite parent lists with `S_γ` color codes) are put into the side
set; the height (the common bound `τ`) is not changed. -/
theorem cor1_add (hγ : γ.IsT) (hγα : (γ : WithTop Th) < α) {p : Cond} (hp : p ∈ Cs α)
    {S : Set SideItem} (hS : S.Countable) (hSok : ∀ s ∈ S, SideOK γ (D γ) s) :
    ∃ q ∈ Cs α, Cle α q p ∧ S ⊆ (q γ).t.side ∧ (q γ).t.height = (p γ).t.height ∧
      ∀ ξ, ξ ≠ γ → q ξ = p ξ := by
  obtain ⟨q, hq, hqp, hqγ, hqo⟩ := addSide hγ hγα hp hS hSok
  refine ⟨q, hq, hqp, ?_, by rw [hqγ]; rfl, hqo⟩
  rw [hqγ]
  exact Set.subset_union_right.trans (subset_dopClosure _)

/-- §2.3, first corollary, the forcing part (rule 1): if a side item `s` lies in the side set of
`q` and `q' ≤ q` (one step of the order), every tuple of pairwise distinct nonempty slots of `q'`
from the height of `q` on is forced by `1_{S_γ}` (over the prefix of `q'`) to avoid `s.F`. -/
theorem avoid (hγ : γ.IsT) (hγα : (γ : WithTop Th) < α) {q q' : Cond} (hq' : q' ∈ Cs α)
    (hle : Rle spec α q' q) {s : SideItem} (hs : s ∈ (q γ).t.side) {ξs : ℕ → Om1}
    (hN : NewSlots (q' γ).t (q γ).t s.d s.par ξs) :
    (⟨q'.restrict γ, restrict_mem hq' hγα⟩ : CT (Hs γ) γ) ⊩
      forcedOneRO (Hs γ) γ
        (memF wordAtom s.F (fun i => codeBits (tupleCodes (q' γ).t s.par ξs i))).valᶜ := by
  have h := hle γ hγα
  rw [spec_le_T hγ] at h
  obtain ⟨_, -, -, -, -, hr⟩ := h
  have h1 := forces_iInf.1 (forces_iInf.1 hr s) hs
  exact forces_iInf.1 (forces_iInf.1 (forces_inf.1 h1).1 ξs) hN

/-- Rule 2 along one step of the order: for new slots on a proper part `e` of a side item, the
side set of `q'` has an item on the remaining parent list forced equal to the section. -/
theorem section_ (hγ : γ.IsT) (hγα : (γ : WithTop Th) < α) {q q' : Cond} (hq' : q' ∈ Cs α)
    (hle : Rle spec α q' q) {s : SideItem} (hs : s ∈ (q γ).t.side) {e : Finset ℕ}
    (he : e.Nonempty) (hes : e ⊂ s.d) {ξs : ℕ → Om1} (hN : NewSlots (q' γ).t (q γ).t e s.par ξs) :
    (⟨q'.restrict γ, restrict_mem hq' hγα⟩ : CT (Hs γ) γ) ⊩
      ⨆ s' ∈ (q' γ).t.side, ⨆ (_ : s'.d = s.d \ e ∧ ∀ i ∈ s.d \ e, s'.par i = s.par i),
        forcedOneRO (Hs γ) γ
          (eqColorF wordAtom s'.F (.sec s.F e (tupleCodes (q' γ).t s.par ξs))).val := by
  have h := hle γ hγα
  rw [spec_le_T hγ] at h
  obtain ⟨_, -, -, -, -, hr⟩ := h
  have h1 := forces_iInf.1 (forces_iInf.1 hr s) hs
  exact forces_iInf.1 (forces_iInf.1 (forces_iInf.1 (forces_iInf.1 (forces_iInf.1
    (forces_inf.1 h1).2 e) he) hes) ξs) hN

/-- §2.3: "也可在任意指定父节点上再填一个非空槽。先把该节点列入，选定一个新高度位置，其他新位置全空，
只需避开可数个一元颜色，故由 (4) 可行，再按第二条加入截面并取封闭". Below every condition, any parent
node `t ∈ D(γ)` gets a nonempty slot `ξ` at least `ζ₀` and at least the old height; the layers
above `γ` are unchanged. -/
theorem fill (hγ : γ.IsT) (hγα : (γ : WithTop Th) < α) {p : Cond} (hp : p ∈ Cs α) {t : Node}
    (ht : t ∈ D γ) (ζ₀ : Om1) :
    ∃ q ∈ Cs α, Cle α q p ∧ (∀ ξ', γ < ξ' → q ξ' = p ξ') ∧
      ∃ ξ, ζ₀ ≤ ξ ∧ (p γ).t.height ≤ ξ ∧ t ∈ (q γ).t.parents ∧ (q γ).t.stem t ξ ≠ none := by
  obtain ⟨j, i, τ, rfl, hτ, hinc⟩ := mem_D_T hγ ht
  have hl0 := hp.2.2 γ hγα
  have hF := tLegalFacts hγ hl0
  have hl := hl0
  rw [spec_legal_T hγ] at hl
  obtain ⟨-, hrE, hsm, hpar, hstem, -⟩ := hl
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = max ζ₀ (p γ).t.height := ⟨_, rfl⟩
  have hζξ : ζ₀ ≤ ξ := hξ ▸ le_max_left _ _
  have hhξ : (p γ).t.height ≤ ξ := hξ ▸ le_max_right _ _
  obtain ⟨h₁, hh₁⟩ := Om1.exists_gt (Set.countable_singleton ξ)
  have hξh₁ : ξ < h₁ := hh₁ ξ rfl
  -- the unary side items on the parent, to be avoided by the new point
  obtain ⟨U, hU⟩ : ∃ U : Set CCode, U = ((fun s : SideItem => s.F) ''
      {s ∈ (p γ).t.side | ∃ k, s.d = {k} ∧ s.par k = Node.parent γ j i}) ∪
      {ColorCode.tree {0} ∅} := ⟨_, rfl⟩
  have hUc : U.Countable := by
    rw [hU]
    exact ((hsm.2.1.mono (Set.sep_subset _ _)).image _).union (Set.countable_singleton _)
  obtain ⟨Fs, hFs⟩ := hUc.exists_eq_range ⟨ColorCode.tree {0} ∅, by rw [hU]; exact Or.inr rfl⟩
  have hFok : ∀ j', (∃ i', (Fs j').dim = {i'}) ∧ (Fs j').Ctbl ∧ (∀ w ∈ (Fs j').words, w.Fin) ∧
      (Fs j').nodes ⊆ nodesBelow (Hs γ) γ := by
    intro j'
    have hmem : Fs j' ∈ U := by rw [hFs]; exact ⟨j', rfl⟩
    rw [hU] at hmem
    rcases hmem with ⟨s, ⟨hs, k, hk, -⟩, hsF⟩ | hmem
    · rw [← hsF]
      have hok := hF.side s hs
      exact ⟨⟨k, hok.2.2.1.trans hk⟩, hok.2.2.2.2.1, hok.2.2.2.2.2,
        by rw [nodesBelow_Hs]; exact hok.2.2.2.1⟩
    · rw [Set.mem_singleton_iff.1 hmem]
      refine ⟨⟨0, rfl⟩, Set.countable_empty, ?_, ?_⟩
      · intro w hw
        simp [ColorCode.words] at hw
      · intro n hn
        simp [CCode.nodes, ColorCode.words] at hn
  obtain ⟨c, ⟨hc, _, hcp⟩, w, hwc, hwf, hwn, hcf⟩ :=
    hinc.2.2.2.2.2 Fs hFok (p.restrict γ) (restrict_mem hp hγα)
  have hwn' : w.nodes ⊆ Dlt γ := hwn.trans (by rw [← nodesBelow_Hs]; exact hinc.2.2.1)
  -- the new datum
  obtain ⟨x', hx'⟩ : ∃ x', x' = (p γ).t.fillSlot (Node.parent γ j i) ξ h₁ w := ⟨_, rfl⟩
  have hx'par : x'.parents = insert (Node.parent γ j i) (p γ).t.parents := by rw [hx']; rfl
  have hx'h : x'.height = h₁ := by rw [hx']; rfl
  have hx'side : x'.side = dopClosure ((p γ).t.side ∪ fillSecs (p γ).t (Node.parent γ j i) w) := by
    rw [hx']; rfl
  have hx'stem : ∀ t' ξ', x'.stem t' ξ' =
      if t' = Node.parent γ j i ∧ ξ' = ξ then some w else (p γ).t.stem t' ξ' := by
    intro t' ξ'; rw [hx']; rfl
  have hnew : ∀ t' ξ', (p γ).t.height ≤ ξ' → x'.stem t' ξ' ≠ none →
      t' = Node.parent γ j i ∧ ξ' = ξ := by
    intro t' ξ' h1 hne
    rw [hx'stem] at hne
    split_ifs at hne with h
    · exact h
    · exact absurd (stem_none_of_le hsm h1) hne
  have hslot : x'.stem (Node.parent γ j i) ξ = some w := by
    rw [hx'stem, if_pos ⟨rfl, rfl⟩]
  have hok : ∀ s ∈ (p γ).t.side ∪ fillSecs (p γ).t (Node.parent γ j i) w,
      SideOK γ x'.parents s := by
    rw [hx'par]
    rintro s (hs | ⟨s, hs, k, -, -, hss, rfl⟩)
    · exact (hF.side s hs).mono (Set.subset_insert _ _)
    · have hok := hF.side s hs
      refine ⟨Finset.sdiff_nonempty.2 (ssubset_iff_subset_not_subset.1 hss).2,
        fun i' => Set.mem_insert_of_mem _ (hok.2.1 i'), ?_, ?_, ⟨hok.2.2.2.2.1, fun _ => hwc⟩, ?_⟩
      · show s.F.dim \ {k} = s.d \ {k}
        rw [hok.2.2.1]
      · rw [CCode.nodes_sec]
        exact Set.union_subset hok.2.2.2.1 (Set.iUnion_subset fun _ => hwn')
      · rintro w' (hw' | hw')
        · exact hok.2.2.2.2.2 w' hw'
        · obtain ⟨_, hw'⟩ := Set.mem_iUnion.1 hw'
          exact hwf w' hw'
  have hXs : x'.Small := by
    refine ⟨by rw [hx'par]; exact hsm.1.insert _, by
      rw [hx'side]; exact dopClosure_countable (hsm.2.1.union (fillSecs_countable hsm.2.1 _ _)),
      fun t' ξ' h => ?_, fun t' ξ' y hy => ?_, fun s hs => ?_⟩
    · rw [hx'par, hx'h]
      rw [hx'stem] at h
      split_ifs at h with hn
      · exact ⟨hn.1 ▸ Set.mem_insert _ _, hn.2 ▸ hξh₁⟩
      · exact ⟨Set.mem_insert_of_mem _ (hsm.2.2.1 t' ξ' h).1,
          lt_trans (hsm.2.2.1 t' ξ' h).2 (lt_of_le_of_lt hhξ hξh₁)⟩
    · rw [hx'stem] at hy
      split_ifs at hy with hn
      · cases hy
        exact ⟨hwc, hwf⟩
      · exact hsm.2.2.2.1 t' ξ' y hy
    · rw [hx'side] at hs
      exact ⟨(SideOK.closure hok s hs).2.2.2.2.1, (SideOK.closure hok s hs).2.2.2.2.2⟩
  have hXl : c ∈ (spec γ).legal ⟨x', (p γ).r⟩ := by
    rw [spec_legal_T hγ]
    refine ⟨hc, hrE, hXs, by rw [hx'par]; exact Set.insert_subset ht hpar, ?_, ?_⟩
    · intro t' ξ' y hy
      rw [hx'stem] at hy
      split_ifs at hy with hn
      · cases hy
        obtain ⟨rfl, rfl⟩ := hn
        refine ⟨by rw [imageOf_parent hτ]; exact hwn, ?_⟩
        rw [inXtRO_parent hτ]
        exact forcedOne_of_le hcf inf_le_left
      · exact ⟨(hstem _ _ _ hy).1, forcedOne_mono hc (restrict_mem hp hγα) hcp (hstem _ _ _ hy).2⟩
    · show ∀ s ∈ x'.side, _
      rw [hx'side]
      exact side_clause_of_closure hok
  have hXle : c ∈ (spec γ).le ⟨x', (p γ).r⟩ (p γ) := by
    rw [spec_le_T hγ]
    refine ⟨hc, by rw [hx'par]; exact Set.subset_insert _ _, by rw [hx'h]; exact hhξ.trans hξh₁.le,
      fun t' _ ξ' hξ' => ?_, by rw [hx'side]; exact Set.subset_union_left.trans (subset_dopClosure _),
      ?_⟩
    · show x'.stem t' ξ' = (p γ).t.stem t' ξ'
      rw [hx'stem, if_neg]
      rintro ⟨-, rfl⟩
      exact absurd hξ' (not_lt.2 hhξ)
    unfold tRules
    refine forces_iInf.2 fun s => forces_iInf.2 fun hs => forces_inf.2 ⟨?_, ?_⟩
    · refine forces_iInf.2 fun ξs => forces_iInf.2 fun hN => ?_
      obtain ⟨k, hk⟩ := (hF.side s hs).1
      have hnk := hnew _ _ (hN.1 k hk).1 (hN.1 k hk).2.2
      have hd : s.d = {k} := by
        ext k'
        refine ⟨fun hk' => ?_, fun hk' => by rw [Finset.mem_singleton.1 hk']; exact hk⟩
        by_contra hne
        have hnk' := hnew _ _ (hN.1 k' hk').1 (hN.1 k' hk').2.2
        exact hN.2 k' hk' k hk (fun h => hne (Finset.mem_singleton.2 h))
          (by rw [hnk'.1, hnk'.2, hnk.1, hnk.2])
      have hFU : s.F ∈ U := by rw [hU]; exact Or.inl ⟨s, ⟨hs, k, hd, hnk.1⟩, rfl⟩
      rw [hFs] at hFU
      obtain ⟨j', hj'⟩ := hFU
      apply forces_forcedOneRO
      have hmem : memF (P := PG (Hs γ) γ) wordAtom s.F
            (fun i => codeBits (tupleCodes x' s.par ξs i)) =
          memF (P := PG (Hs γ) γ) wordAtom (Fs j') (fun _ => codeBits w) := by
        rw [hj']
        apply memF_congr
        intro i' hi'
        rw [(hF.side s hs).2.2.1, hd, Finset.mem_singleton] at hi'
        show codeBits (tupleCodes x' s.par ξs i') = codeBits w
        rw [hi']
        unfold tupleCodes
        rw [hnk.1, hnk.2, hslot]
        rfl
      rw [hmem]
      exact forcedOne_of_le hcf (inf_le_right.trans (iInf_le _ j'))
    · refine forces_iInf.2 fun e => forces_iInf.2 fun he => forces_iInf.2 fun hes =>
        forces_iInf.2 fun ξs => forces_iInf.2 fun hN => ?_
      obtain ⟨k, hk⟩ := he
      have hnk := hnew _ _ (hN.1 k hk).1 (hN.1 k hk).2.2
      have he1 : e = {k} := by
        ext k'
        refine ⟨fun hk' => ?_, fun hk' => by rw [Finset.mem_singleton.1 hk']; exact hk⟩
        by_contra hne
        have hnk' := hnew _ _ (hN.1 k' hk').1 (hN.1 k' hk').2.2
        exact hN.2 k' hk' k hk (fun h => hne (Finset.mem_singleton.2 h))
          (by rw [hnk'.1, hnk'.2, hnk.1, hnk.2])
      subst he1
      have hks : k ∈ s.d := hes.1 (Finset.mem_singleton_self k)
      refine Forces.of_le ?_ (le_iSup₂_of_le
        (⟨s.d \ {k}, s.par, .sec s.F {k} (fun _ => w)⟩ : SideItem) ?_
        (le_iSup_of_le ⟨rfl, fun _ _ => rfl⟩ le_rfl))
      · apply forces_forcedOneRO
        rw [eqColorF_val_eq_top]
        · exact mem_forcedOne_top hc
        · intro σ
          apply meetsF_sec_congr
          intro i' hi'
          rw [Finset.mem_singleton.1 hi']
          unfold tupleCodes
          rw [hnk.1, hnk.2, hslot]
          rfl
      · rw [hx'side]
        exact subset_dopClosure _ (Or.inr ⟨s, hs, k, hks, hnk.1, hes, rfl⟩)
  obtain ⟨hq, hqp⟩ := put_mem_le (x := ⟨x', (p γ).r⟩) hγα hp hc hcp ⟨hXs, (hp.1.2 γ).2⟩ hXl hXle
  refine ⟨_, hq, hqp, fun ξ' h' => put_gt h', ξ, hζξ, hhξ, ?_, ?_⟩
  · rw [put_self, hx'par]
    exact Set.mem_insert _ _
  · rw [put_self, hslot]
    exact Option.some_ne_none w

/-- §2.3: "于是泛型中每个父节点都有无界多个非空槽" (density form). -/
theorem unbounded (hγ : γ.IsT) (hγα : (γ : WithTop Th) < α) {p : Cond} (hp : p ∈ Cs α)
    {t : Node} (ht : t ∈ D γ) (ζ : Om1) :
    ∃ q ∈ Cs α, Cle α q p ∧ ∃ ξ, ζ ≤ ξ ∧ (q γ).t.stem t ξ ≠ none := by
  obtain ⟨q, hq, hqp, -, ξ, hζξ, -, -, hne⟩ := fill hγ hγα hp ht ζ
  exact ⟨q, hq, hqp, ξ, hζξ, hne⟩

/-- §2.3: "于是泛型中每个父节点都有无界多个非空槽" (Boolean value in `C_α`). -/
theorem unbounded_RO (hγ : γ.IsT) (hγα : (γ : WithTop Th) < α) {t : Node} (ht : t ∈ D γ) :
    (⨅ ζ : Om1, ⨆ (ξ : Om1) (_ : ζ ≤ ξ),
      RO.reg {q : C α | (q.val γ).t.stem t ξ ≠ none}) = ⊤ := by
  refine eq_top_iff_forall_forces.2 fun p => forces_iInf.2 fun ζ => forces_of_dense fun q _ => ?_
  obtain ⟨r, hr, hrq, ξ, hζξ, hne⟩ := unbounded hγ hγα q.mem ht ζ
  refine ⟨⟨r, hr⟩, hrq.2.2,
    Forces.of_le (RO.subset_reg (s := {q : C α | (q.val γ).t.stem t ξ ≠ none}) hne) ?_⟩
  exact le_iSup₂_of_le (f := fun ξ (_ : ζ ≤ ξ) => RO.reg {q : C α | (q.val γ).t.stem t ξ ≠ none})
    ξ hζξ le_rfl

theorem rtg_map {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop} (f : X → Y)
    (hf : ∀ a b, r a b → s (f a) (f b)) {a b : X} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen s (f a) (f b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc IH => exact IH.tail (hf _ _ hbc)

/-- `C_γ` built from the history `Hs γ` has the same order as `C_γ`. -/
theorem cle_Hs_iff {a b : Cond} : CLe (Hs γ) γ a b ↔ Cle γ a b := by
  have hR : ∀ a b : Cond, Rle (Hs γ) γ a b ↔ Rle spec γ a b := by
    intro a b
    refine forall_congr' fun η => forall_congr' fun hη => ?_
    rw [Hs_of_lt (ThL.coe_lt_coe.1 hη)]
  have hC : Cset (Hs γ) γ = Cset spec γ := Cset_Hs_eq γ
  constructor
  · rintro ⟨ha, hb, h⟩
    exact ⟨hC ▸ ha, hC ▸ hb, rtg_map (fun x : CT (Hs γ) γ => (⟨x.val, hC ▸ x.mem⟩ : CT spec γ))
      (fun x y hxy => (hR x.val y.val).1 hxy) h⟩
  · rintro ⟨ha, hb, h⟩
    exact ⟨hC ▸ ha, hC ▸ hb, rtg_map (fun x : CT spec γ => (⟨x.val, hC ▸ x.mem⟩ : CT (Hs γ) γ))
      (fun x y hxy => (hR x.val y.val).2 hxy) h⟩

/-- §2.3, second corollary, "一个合法条件属于本层泛型，当且仅当茎吻合，且对其侧集，从其高度起的全部泛型
新槽元组都满足第一条。充分性可见于它与任一泛型条件相容。在泛型内先把后者加强到列出前者的全部节点、高度
至少一样大，再给它补上前者的侧集及已需的截面并取封闭。第一条和(1)保证这些截面有效", written as a
compatibility criterion.  Let `c` be a condition living on the layers `≤ γ` and `q` a condition whose
prefix below `γ` is stronger than that of `c`, which lists the parents of `c` with the same stems
below the height of `c`, at least as high, and whose new nonempty slot tuples over `c` are forced by
`1_{S_γ}` to avoid the side items of `c`.  Then `q` and `c` have a common extension `r`, obtained
from `q` by adding the side set of `c` and the sections of rule 2 at the layer `γ`.  (The converse
facts are `T.ext_of_cle` and `T.avoid`.) -/
theorem criterion (hγ : γ.IsT) (hγα : (γ : WithTop Th) < α) {q c : Cond} (hq : q ∈ Cs α)
    (hc : c ∈ Cs α) (hcz : ∀ ξ, γ < ξ → c ξ = LDatum.empty)
    (hpre : CLe (Hs γ) γ (q.restrict γ) (c.restrict γ))
    (hpar : (c γ).t.parents ⊆ (q γ).t.parents) (hht : (c γ).t.height ≤ (q γ).t.height)
    (hstem : ∀ t ∈ (c γ).t.parents, ∀ ξ < (c γ).t.height, (q γ).t.stem t ξ = (c γ).t.stem t ξ)
    (hrule : ∀ s ∈ (c γ).t.side, ∀ ξs, NewSlots (q γ).t (c γ).t s.d s.par ξs →
      (⟨q.restrict γ, restrict_mem hq hγα⟩ : CT (Hs γ) γ) ⊩ forcedOneRO (Hs γ) γ
        (memF wordAtom s.F (fun i => codeBits (tupleCodes (q γ).t s.par ξs i))).valᶜ) :
    ∃ r ∈ Cs α, Cle α r q ∧ Cle α r c ∧ (r γ).t = (q γ).t.joinSide (c γ).t ∧
      ∀ ξ, ξ ≠ γ → r ξ = q ξ := by
  have hlq0 := hq.2.2 γ hγα
  have hFq := tLegalFacts hγ hlq0
  have hFc := tLegalFacts hγ (hc.2.2 γ hγα)
  have hlq := hlq0
  rw [spec_legal_T hγ] at hlq
  obtain ⟨hcq, hrE, hsm, hparq, hstemq, -⟩ := hlq
  have hok : ∀ s ∈ (q γ).t.side ∪ (c γ).t.side ∪ secItems (q γ).t (c γ).t,
      SideOK γ (q γ).t.parents s := by
    rintro s ((hs | hs) | ⟨s₀, hs₀, e, -, hes, ξs, -, rfl⟩)
    · exact hFq.side s hs
    · exact (hFc.side s hs).mono hpar
    · have hok := (hFc.side s₀ hs₀).mono hpar
      refine ⟨Finset.sdiff_nonempty.2 (ssubset_iff_subset_not_subset.1 hes).2, hok.2.1, ?_, ?_,
        ⟨hok.2.2.2.2.1, fun i => (canonCodes_facts hγ hFq _ _ _ i).1⟩, ?_⟩
      · show s₀.F.dim \ e = s₀.d \ e
        rw [hok.2.2.1]
      · rw [CCode.nodes_sec]
        exact Set.union_subset hok.2.2.2.1
          (Set.iUnion_subset fun i => (canonCodes_facts hγ hFq _ _ _ i).2.2)
      · rintro w' (hw' | hw')
        · exact hok.2.2.2.2.2 w' hw'
        · obtain ⟨i, hw'⟩ := Set.mem_iUnion.1 hw'
          exact (canonCodes_facts hγ hFq _ _ _ i).2.1 w' hw'
  have hXs : ((q γ).t.joinSide (c γ).t).Small := by
    refine ⟨hsm.1, dopClosure_countable ((hsm.2.1.union (hc.1.2 γ).1.2.1).union
      (secItems_countable (hc.1.2 γ).1.2.1)), hsm.2.2.1, hsm.2.2.2.1, fun s hs => ?_⟩
    exact ⟨(SideOK.closure hok s hs).2.2.2.2.1, (SideOK.closure hok s hs).2.2.2.2.2⟩
  have hXl : q.restrict γ ∈ (spec γ).legal ⟨(q γ).t.joinSide (c γ).t, (q γ).r⟩ := by
    rw [spec_legal_T hγ]
    exact ⟨hcq, hrE, hXs, hparq, hstemq, side_clause_of_closure hok⟩
  have hXle : q.restrict γ ∈ (spec γ).le ⟨(q γ).t.joinSide (c γ).t, (q γ).r⟩ (q γ) := by
    rw [spec_le_T hγ]
    exact ⟨hcq, subset_rfl, le_rfl, fun _ _ _ _ => rfl,
      Set.subset_union_left.trans (Set.subset_union_left.trans (subset_dopClosure _)),
      tRules_of_noNew (x' := (q γ).t.joinSide (c γ).t) (side_nonempty hlq0)
        (fun _ _ h1 h2 => absurd h2 (not_lt.2 h1)) _⟩
  obtain ⟨hr, hrq⟩ := put_self_mem_le (x := ⟨(q γ).t.joinSide (c γ).t, (q γ).r⟩) hγα hq
    ⟨hXs, (hq.1.2 γ).2⟩ hXl hXle
  set r := put (q.restrict γ) q γ ⟨(q γ).t.joinSide (c γ).t, (q γ).r⟩ with hr_def
  obtain ⟨hr₁, hr₁c⟩ := splice_mem_le hγα hc (restrict_mem hq hγα) hpre.2.2
  have hrr₁ : Rle spec α r ((q.restrict γ).splice c γ) := by
    intro η hη
    rcases lt_trichotomy η γ with hlt | heq | hgt
    · have h1 : r η = q η := by rw [hr_def, put_lt hlt, restrict_lt hlt]
      have h2 : (q.restrict γ).splice c γ η = q η := by rw [splice_lt hlt, restrict_lt hlt]
      rw [h2]
      have hl := hr.2.2 η hη
      rw [h1] at hl ⊢
      exact le_refl_of_legal (restrict_mem hr hη) hl
    · subst heq
      have h1 : r.restrict η = q.restrict η := by
        rw [hr_def, put_restrict_of_le le_rfl, restrict_restrict le_rfl]
      rw [h1, hr_def, put_self, splice_not_lt (lt_irrefl _), spec_le_T hγ]
      refine ⟨hcq, hpar, hht, hstem, Set.subset_union_right.trans
        (Set.subset_union_left.trans (subset_dopClosure _)), ?_⟩
      unfold tRules
      refine forces_iInf.2 fun s => forces_iInf.2 fun hs => forces_inf.2 ⟨?_, ?_⟩
      · exact forces_iInf.2 fun ξs => forces_iInf.2 fun hN => hrule s hs ξs hN
      · refine forces_iInf.2 fun e => forces_iInf.2 fun he => forces_iInf.2 fun hes =>
          forces_iInf.2 fun ξs => forces_iInf.2 fun hN => ?_
        refine Forces.of_le ?_ (le_iSup₂_of_le
          (⟨s.d \ e, s.par, .sec s.F e (canonCodes (q η).t s.par e ξs)⟩ : SideItem) ?_
          (le_iSup_of_le ⟨rfl, fun _ _ => rfl⟩ le_rfl))
        · apply forces_forcedOneRO
          rw [eqColorF_val_eq_top]
          · exact mem_forcedOne_top hcq
          · intro σ
            apply meetsF_sec_congr
            intro i hi
            show tupleCodes (q η).t s.par ξs i = canonCodes (q η).t s.par e ξs i
            unfold canonCodes
            rw [if_pos hi]
        · exact subset_dopClosure _ (Or.inr ⟨s, hs, e, he, hes, ξs, hN, rfl⟩)
    · have h1 : r η = q η := by rw [hr_def, put_gt hgt]
      rw [h1, splice_not_lt (not_lt.2 hgt.le), hcz η hgt]
      exact le_empty (restrict_mem hr hη)
  refine ⟨r, hr, hrq, Cle.trans (cle_of_rle hr hr₁ hrr₁) hr₁c, by rw [hr_def, put_self],
    fun ξ hξ => put_restrict_eq hξ⟩

end T

end Layers

end

end OCA
