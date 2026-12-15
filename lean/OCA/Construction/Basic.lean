import OCA.Codes.Syntax
import OCA.Forcing.RO

/-!
# PROOF.md §2: index types, nodes, words, codes and preparation conditions

* `μ = 2^{ℵ₀}`, `θ = μ⁺`, `δ = 2^θ`.  Layers are the elements of `Th` (order type `θ`); copy
  indices range over `Dl = Set Th` (cardinality `δ`); `Mu = Set ℕ` has cardinality `μ`; heights
  and slot numbers are elements of `Om1` (order type `ω₁`).
* Layer `0` carries the Cohen nodes; every nonzero limit `γ` is a `T` layer; `γ+1` is the
  corresponding `R` layer; the other layers are trivial.
* A parent node of the `T` layer `γ` is `parent γ j i`, where `j` encodes its type `(e, 𝒳)`
  (decoded by `typeDec`) and `i` is the copy index.  `rnode γ j i k` is the `k`-th node of the
  `R` layer `γ+1` whose parent is `parent γ j i`.
-/

namespace OCA

open Cardinal

/-! ## Index types -/

/-- `μ = 2^{ℵ₀}`. -/
noncomputable def μc : Cardinal.{0} := #(Set ℕ)

/-- `θ = μ⁺`. -/
noncomputable def θc : Cardinal.{0} := Order.succ μc

/-- Layers: the ordinals below `θ`. -/
def Th : Type := θc.ord.ToType

noncomputable instance : LinearOrder Th := inferInstanceAs (LinearOrder θc.ord.ToType)
instance : WellFoundedLT Th := inferInstanceAs (WellFoundedLT θc.ord.ToType)

/-- The ordinal of a layer. -/
noncomputable def Th.rank (ξ : Th) : Ordinal.{0} :=
  Ordinal.typein (α := θc.ord.ToType) (· < ·) ξ

theorem aleph0_le_μc : ℵ₀ ≤ μc := by
  show ℵ₀ ≤ #(Set ℕ)
  rw [mk_set_nat]
  exact aleph0_le_continuum

theorem aleph0_le_θc : ℵ₀ ≤ θc := aleph0_le_μc.trans (Order.le_succ μc)

theorem θc_ord_isSuccLimit : Order.IsSuccLimit θc.ord := isSuccLimit_ord aleph0_le_θc

/-- The layer with a given ordinal. -/
noncomputable def Th.ofRank (o : Ordinal.{0}) (h : o < θc.ord) : Th :=
  Ordinal.enum (α := θc.ord.ToType) (· < ·) ⟨o, by rwa [Ordinal.type_toType]⟩

/-- Layer `0`. -/
noncomputable def Th.zero : Th := Th.ofRank 0 θc_ord_isSuccLimit.pos

/-- The successor layer. -/
noncomputable def Th.succ (γ : Th) : Th :=
  Th.ofRank (Order.succ γ.rank) (θc_ord_isSuccLimit.succ_lt (Ordinal.typein_lt_self (o := θc.ord) γ))

/-- `T` layers: nonzero limit ordinals. -/
def Th.IsT (ξ : Th) : Prop := Order.IsSuccLimit ξ.rank

/-- `R` layers: successors of `T` layers. -/
def Th.IsR (ξ : Th) : Prop := ∃ γ : Th, γ.IsT ∧ ξ = γ.succ

/-- The Cohen layer. -/
def Th.IsZero (ξ : Th) : Prop := ξ = Th.zero

/-- Copy indices: `δ = 2^θ` many. -/
def Dl : Type := Set Th

/-- An index set of cardinality `μ`. -/
abbrev Mu : Type := Set ℕ

/-- Slot numbers and heights: the countable ordinals. -/
def Om1 : Type := (Cardinal.aleph 1).ord.ToType

noncomputable instance : LinearOrder Om1 := inferInstanceAs (LinearOrder (Cardinal.aleph 1).ord.ToType)
instance : WellFoundedLT Om1 := inferInstanceAs (WellFoundedLT (Cardinal.aleph 1).ord.ToType)

/-- Height `0`. -/
noncomputable def Om1.zero : Om1 :=
  Ordinal.enum (α := (Cardinal.aleph 1).ord.ToType) (· < ·)
    ⟨0, by rw [Ordinal.type_toType]; exact Cardinal.ord_pos.2 (Cardinal.aleph_pos 1)⟩

theorem Om1.mk_eq : #Om1 = ℵ₁ := by
  show #((aleph 1).ord.ToType) = _
  rw [mk_toType, card_ord]

theorem Om1.countable_Iio (i : Om1) : (Set.Iio i).Countable := by
  rw [← le_aleph0_iff_set_countable, ← lt_aleph_one_iff]
  have h := mk_Iio_lt i (by rw [Om1.mk_eq]; exact (Ordinal.type_toType _).symm)
  rwa [Om1.mk_eq] at h

theorem Om1.zero_le (a : Om1) : Om1.zero ≤ a :=
  Ordinal.enum_zero_le' (Cardinal.ord_pos.2 (aleph_pos 1)) a

/-- Every countable set of countable ordinals is bounded. -/
theorem Om1.exists_gt {S : Set Om1} (hS : S.Countable) : ∃ k, ∀ s ∈ S, s < k := by
  have hT : (⋃ s ∈ S, Set.Iic s).Countable :=
    hS.biUnion fun s _ => by
      rw [← Set.insert_Iio]
      exact (Om1.countable_Iio s).insert s
  by_contra h
  push Not at h
  have hsub : (Set.univ : Set Om1) ⊆ ⋃ s ∈ S, Set.Iic s := fun k _ => by
    obtain ⟨s, hs, hks⟩ := h k
    exact Set.mem_biUnion hs hks
  have hc := le_aleph0_iff_set_countable.2 (hT.mono hsub)
  rw [mk_univ, Om1.mk_eq] at hc
  exact absurd hc (not_le.2 aleph0_lt_aleph_one)

/-! ## Nodes -/

/-- Nodes. -/
inductive Node : Type
  | cohen (i : Dl)
  | parent (γ : Th) (j : Dl) (i : Dl)
  | rnode (γ : Th) (j : Dl) (i : Dl) (k : Dl)

namespace Node

/-- The layer of a node. -/
noncomputable def layer : Node → Th
  | cohen _ => Th.zero
  | parent γ _ _ => γ
  | rnode γ _ _ _ => γ.succ

/-- The parent node `t(r)` of an `R` node (other nodes are sent to themselves). -/
def par : Node → Node
  | rnode γ j i _ => parent γ j i
  | n => n

def IsCohen : Node → Prop
  | cohen _ => True
  | _ => False

def IsParent : Node → Prop
  | parent _ _ _ => True
  | _ => False

def IsRNode : Node → Prop
  | rnode _ _ _ _ => True
  | _ => False

end Node

/-! ## Words (conditions of `S`) -/

/-- A word: a finite binary string at each Cohen node and a finite subset of `ω₁` at each factor
`(r, n)`.  Finiteness of the support is imposed separately (`Word.Fin`). -/
structure Word where
  str : Dl → List Bool
  fin : Node → ℕ → Finset Om1

namespace Word

/-- `w ≤ v`: `w` extends `v` (strings extend, finite sets grow). -/
instance : Preorder Word where
  le w v := (∀ i, v.str i <+: w.str i) ∧ ∀ r n, v.fin r n ⊆ w.fin r n
  le_refl w := ⟨fun i => List.prefix_refl _, fun _ _ => subset_refl _⟩
  le_trans a b c hab hbc :=
    ⟨fun i => (hbc.1 i).trans (hab.1 i), fun r n => (hbc.2 r n).trans (hab.2 r n)⟩

theorem le_def {w v : Word} :
    w ≤ v ↔ (∀ i, v.str i <+: w.str i) ∧ ∀ r n, v.fin r n ⊆ w.fin r n := Iff.rfl

/-- The empty word (the largest condition). -/
def empty : Word := ⟨fun _ => [], fun _ _ => ∅⟩

/-- Finite support. -/
def Fin (w : Word) : Prop :=
  {i | w.str i ≠ []}.Finite ∧ {rn : Node × ℕ | w.fin rn.1 rn.2 ≠ ∅}.Finite

/-- The nodes used by a word. -/
def supp (w : Word) : Set Node :=
  {n | ∃ i, n = Node.cohen i ∧ w.str i ≠ []} ∪ {r | ∃ n, w.fin r n ≠ ∅}

open Classical in
/-- Restriction to a set of nodes. -/
noncomputable def restrict (w : Word) (J : Set Node) : Word :=
  ⟨fun i => if Node.cohen i ∈ J then w.str i else [], fun r n => if r ∈ J then w.fin r n else ∅⟩

/-- All strings are prefix-comparable. -/
def Comparable (w v : Word) : Prop := ∀ i, w.str i <+: v.str i ∨ v.str i <+: w.str i

open Classical in
/-- The merge of two words (the greatest lower bound when they are comparable). -/
noncomputable def merge (w v : Word) : Word :=
  ⟨fun i => if v.str i <+: w.str i then w.str i else v.str i, fun r n => w.fin r n ∪ v.fin r n⟩

/-- Restriction to the nodes of layers `< β`. -/
noncomputable def below (w : Word) (β : Th) : Word := w.restrict {n | n.layer < β}

/-- The part at the layer `β`. -/
noncomputable def atLayer (w : Word) (β : Th) : Word := w.restrict {n | n.layer = β}

end Word

/-- Point codes over words. -/
abbrev PCode := PtCode Word

/-- Color codes over words. -/
abbrev CCode := ColorCode Word

/-- Nodes used by a point code. -/
def PCode.nodes (y : PCode) : Set Node := ⋃ w ∈ y.words, w.supp

/-- Nodes used by a color code. -/
def CCode.nodes (F : CCode) : Set Node := ⋃ w ∈ F.words, w.supp

/-! ## Preparation conditions -/

/-- An element of a `T`-layer side set: a parent list `(t_i)_{i ∈ d}` (repetitions allowed) and a
`d`-ary color code. -/
structure SideItem where
  d : Finset ℕ
  par : ℕ → Node
  F : CCode

/-- `T`-layer data: listed parent nodes, the common height, the stems (a slot may be empty,
`none`, or filled with a point code), and the side set. -/
structure TData where
  parents : Set Node
  height : Om1
  stem : Node → Om1 → Option PCode
  side : Set SideItem

/-- `R`-layer data: listed nodes, the common height, a binary string for each node. -/
structure RData where
  nodes : Set Node
  height : Om1
  str : Node → Om1 → Bool

/-- The datum of a condition at one layer (the component not belonging to the kind of the layer
is required to be empty). -/
structure LDatum where
  t : TData
  r : RData

noncomputable def TData.empty : TData := ⟨∅, Om1.zero, fun _ _ => none, ∅⟩
noncomputable def RData.empty : RData := ⟨∅, Om1.zero, fun _ _ => false⟩
noncomputable def LDatum.empty : LDatum := ⟨TData.empty, RData.empty⟩

/-- A preparation condition (raw): a datum at each layer.  Countable support and the legality
of every layer are imposed by the recursion. -/
abbrev Cond : Type := Th → LDatum

namespace Cond

/-- The largest condition. -/
noncomputable def one : Cond := fun _ => LDatum.empty

open Classical in
/-- Restriction to the layers below `α`. -/
noncomputable def restrict (p : Cond) (α : Th) : Cond := fun ξ => if ξ < α then p ξ else LDatum.empty

open Classical in
/-- Replace the part below `α` by `q`. -/
noncomputable def splice (q p : Cond) (α : Th) : Cond := fun ξ => if ξ < α then q ξ else p ξ

/-- The support. -/
def supp (p : Cond) : Set Th := {ξ | p ξ ≠ LDatum.empty}

end Cond

/-- Nodes written in a `T` datum (listed parents, parents of side items, nodes of codes). -/
def TData.nodes (x : TData) : Set Node :=
  x.parents ∪ (⋃ t, ⋃ ξ, ⋃ y ∈ x.stem t ξ, y.nodes) ∪
    (⋃ s ∈ x.side, Set.range s.par ∪ s.F.nodes)

/-- Nodes used by a condition. -/
def Cond.nodes (p : Cond) : Set Node := ⋃ ξ, (p ξ).t.nodes ∪ (p ξ).r.nodes

/-- Countably determined data of a `T` datum. -/
def TData.Small (x : TData) : Prop :=
  x.parents.Countable ∧ x.side.Countable ∧
  (∀ t ξ, x.stem t ξ ≠ none → t ∈ x.parents ∧ ξ < x.height) ∧
  (∀ t ξ y, x.stem t ξ = some y → y.Ctbl ∧ ∀ w ∈ y.words, w.Fin) ∧
  (∀ s ∈ x.side, s.F.Ctbl ∧ ∀ w ∈ s.F.words, w.Fin)

/-- Countably determined data of an `R` datum. -/
def RData.Small (x : RData) : Prop :=
  x.nodes.Countable ∧ ∀ r ξ, x.str r ξ = true → r ∈ x.nodes ∧ ξ < x.height

/-- Countably determined conditions. -/
def Cond.Small (p : Cond) : Prop := p.supp.Countable ∧ ∀ ξ, (p ξ).t.Small ∧ (p ξ).r.Small

/-! ## Types of parent nodes -/

/-- A type `(e, 𝒳)`: an enumeration `e : μ → D_{<γ}` and a table of triples `(p, s, y)`. -/
structure TypeData where
  e : Mu → Node
  tab : Set (Cond × Word × PCode)

/-- Types with countably determined entries and at most `μ` triples. -/
def TypeData.Small (τ : TypeData) : Prop :=
  #τ.tab ≤ μc ∧ ∀ x ∈ τ.tab, x.1.Small ∧ x.2.1.Fin ∧ x.2.2.Ctbl ∧ ∀ w ∈ x.2.2.words, w.Fin

/-! ## Counting -/

namespace Count

variable {κ : Cardinal.{0}}

theorem mk_le_of_injOn {α β : Type} {f : α → β} {S : Set α} {T : Set β} (h : Set.InjOn f S)
    (hm : Set.MapsTo f S T) : #S ≤ #T :=
  (mk_image_eq_of_injOn f S h).symm.le.trans (mk_le_mk_of_subset hm.image_subset)

theorem mk_prod_le {α β : Type} (hκ : ℵ₀ ≤ κ) (ha : #α ≤ κ) (hb : #β ≤ κ) : #(α × β) ≤ κ := by
  rw [mk_prod, lift_id, lift_id]
  exact mul_le_of_le hκ ha hb

theorem mk_prodSet_le {α β : Type} {S : Set α} {T : Set β} (hκ : ℵ₀ ≤ κ) (hS : #S ≤ κ)
    (hT : #T ≤ κ) : #(S ×ˢ T) ≤ κ := by
  rw [mk_congr (Equiv.Set.prod S T)]
  exact mk_prod_le hκ hS hT

theorem mk_univ_le {α : Type} (h : #α ≤ κ) : #(Set.univ : Set α) ≤ κ := by
  rw [mk_univ]; exact h

theorem mk_arrow_nat_le {α : Type} (hκω : κ ^ ℵ₀ = κ) (h : #α ≤ κ) : #(ℕ → α) ≤ κ := by
  rw [← power_def, mk_nat]
  exact (power_le_power_right h).trans hκω.le

/-- Subsets of `T` of size at most `c`. -/
theorem mk_boundedSub_le {α : Type} (T : Set α) (c : Cardinal.{0}) :
    #{E : Set α | #E ≤ c ∧ E ⊆ T} ≤ max #T ℵ₀ ^ c := by
  refine le_trans ?_ (mk_bounded_set_le T c)
  refine mk_le_of_injective (f := fun E : {E : Set α | #E ≤ c ∧ E ⊆ T} =>
    (⟨Subtype.val ⁻¹' E.1, (mk_preimage_of_injective _ _ Subtype.val_injective).trans E.2.1⟩ :
      {t : Set T // #t ≤ c})) ?_
  intro E₁ E₂ h
  have h' : (Subtype.val ⁻¹' E₁.1 : Set T) = Subtype.val ⁻¹' E₂.1 := congrArg Subtype.val h
  apply Subtype.ext
  ext x
  constructor
  · intro hx
    have hx' : (⟨x, E₁.2.2 hx⟩ : T) ∈ (Subtype.val ⁻¹' E₁.1 : Set T) := hx
    rw [h'] at hx'
    exact hx'
  · intro hx
    have hx' : (⟨x, E₂.2.2 hx⟩ : T) ∈ (Subtype.val ⁻¹' E₂.1 : Set T) := hx
    rw [← h'] at hx'
    exact hx'

/-- Countable subsets of `T`. -/
theorem mk_ctblSub_le {α : Type} (T : Set α) (hκ : ℵ₀ ≤ κ) (hκω : κ ^ ℵ₀ = κ) (hT : #T ≤ κ) :
    #{E : Set α | E.Countable ∧ E ⊆ T} ≤ κ := by
  refine (mk_le_mk_of_subset (t := {E : Set α | #E ≤ ℵ₀ ∧ E ⊆ T})
    fun E (hE : E ∈ {E : Set α | E.Countable ∧ E ⊆ T}) =>
      ⟨le_aleph0_iff_set_countable.2 hE.1, hE.2⟩).trans ?_
  refine (mk_boundedSub_le T ℵ₀).trans ?_
  exact (power_le_power_right (max_le hT hκ)).trans hκω.le

/-- Functions with countable support (the set where they differ from `b₀`), supported in
`Adom` and taking values in `S` there. -/
theorem mk_finSupp_le {A B : Type} (b₀ : B) (Adom : Set A) (S : Set B) (hκ : ℵ₀ ≤ κ)
    (hκω : κ ^ ℵ₀ = κ) (hA : #Adom ≤ κ) (hS : #S ≤ κ) :
    #{f : A → B | {a | f a ≠ b₀}.Countable ∧ ∀ a, f a ≠ b₀ → a ∈ Adom ∧ f a ∈ S} ≤ κ := by
  refine (mk_le_of_injOn (f := fun f : A → B => {x : A × B | f x.1 = x.2 ∧ x.2 ≠ b₀})
    (T := {E : Set (A × B) | E.Countable ∧ E ⊆ Adom ×ˢ S}) ?_ ?_).trans
    (mk_ctblSub_le _ hκ hκω (mk_prodSet_le hκ hA hS))
  · intro f₁ _ f₂ _ h
    have h' : {x : A × B | f₁ x.1 = x.2 ∧ x.2 ≠ b₀} = {x : A × B | f₂ x.1 = x.2 ∧ x.2 ≠ b₀} := h
    funext a
    by_cases h₁ : f₁ a = b₀
    · by_cases h₂ : f₂ a = b₀
      · rw [h₁, h₂]
      · have hm : (a, f₂ a) ∈ {x : A × B | f₂ x.1 = x.2 ∧ x.2 ≠ b₀} := ⟨rfl, h₂⟩
        rw [← h'] at hm
        exact hm.1
    · have hm : (a, f₁ a) ∈ {x : A × B | f₁ x.1 = x.2 ∧ x.2 ≠ b₀} := ⟨rfl, h₁⟩
      rw [h'] at hm
      exact hm.1.symm
  · intro f hf
    refine ⟨(hf.1.image fun a => (a, f a)).mono ?_, ?_⟩
    · rintro ⟨a, b⟩ ⟨h1, h2⟩
      dsimp only at h1 h2
      subst h1
      exact ⟨a, h2, rfl⟩
    · rintro ⟨a, b⟩ ⟨h1, h2⟩
      dsimp only at h1 h2
      subst h1
      exact hf.2 a h2

end Count

open OCA.Count

/-! ### The size of `δ` -/

theorem mk_Th : #Th = θc := by
  show #θc.ord.ToType = θc
  rw [mk_toType, card_ord]

theorem mk_Dl : #Dl = 2 ^ θc := by
  show #(Set Th) = _
  rw [mk_set, mk_Th]

theorem θc_lt_δ : θc < #Dl := mk_Dl ▸ cantor θc

theorem aleph0_le_δ : ℵ₀ ≤ #Dl := aleph0_le_θc.trans θc_lt_δ.le

theorem μc_ne_zero : μc ≠ 0 := (aleph0_pos.trans_le aleph0_le_μc).ne'

theorem δ_power_μ : #Dl ^ μc = #Dl := by
  rw [mk_Dl, ← power_mul, mul_eq_left aleph0_le_θc (Order.le_succ μc) μc_ne_zero]

theorem δ_power_aleph0 : #Dl ^ ℵ₀ = #Dl :=
  le_antisymm ((power_le_power_left (aleph0_pos.trans_le aleph0_le_δ).ne' aleph0_le_μc).trans
    δ_power_μ.le) (self_le_power _ one_le_aleph0)

theorem aleph_one_le_μc : ℵ₁ ≤ μc := by
  show ℵ₁ ≤ #(Set ℕ)
  rw [mk_set_nat]
  exact aleph_one_le_continuum

theorem aleph_one_le_δ : ℵ₁ ≤ #Dl :=
  aleph_one_le_μc.trans ((Order.le_succ μc).trans θc_lt_δ.le)

theorem μc_power_aleph0 : μc ^ ℵ₀ = μc := by
  show #(Set ℕ) ^ ℵ₀ = #(Set ℕ)
  rw [mk_set_nat, continuum_power_aleph0]

theorem mk_Node_le : #Node ≤ #Dl := by
  have hs : Function.Surjective (fun x : Dl ⊕ (Th × Dl × Dl) ⊕ (Th × Dl × Dl × Dl) =>
      match x with
      | .inl i => Node.cohen i
      | .inr (.inl (γ, j, i)) => Node.parent γ j i
      | .inr (.inr (γ, j, i, k)) => Node.rnode γ j i k) := by
    intro n
    cases n with
    | cohen i => exact ⟨.inl i, rfl⟩
    | parent γ j i => exact ⟨.inr (.inl (γ, j, i)), rfl⟩
    | rnode γ j i k => exact ⟨.inr (.inr (γ, j, i, k)), rfl⟩
  refine (mk_le_of_surjective hs).trans ?_
  have h := aleph0_le_δ
  have hT : #Th ≤ #Dl := mk_Th ▸ θc_lt_δ.le
  simp only [mk_sum, mk_prod, lift_id]
  exact add_le_of_le h le_rfl (add_le_of_le h (mul_le_of_le h hT (mul_le_of_le h le_rfl le_rfl))
    (mul_le_of_le h hT (mul_le_of_le h le_rfl (mul_le_of_le h le_rfl le_rfl))))

/-! ### Words and codes over a set of nodes -/

section Codes

variable {κ : Cardinal.{0}} (hκ1 : ℵ₁ ≤ κ) (hκω : κ ^ ℵ₀ = κ)

include hκ1 in
theorem aleph0_le_of_aleph_one_le : ℵ₀ ≤ κ := aleph0_lt_aleph_one.le.trans hκ1

include hκ1 in
theorem mk_Om1_le : #Om1 ≤ κ := Om1.mk_eq ▸ hκ1

include hκ1 hκω in
/-- Finite words supported in `I`. -/
theorem mk_finWords_le {I : Set Node} (hI : #I ≤ κ) : #{w : Word | w.Fin ∧ w.supp ⊆ I} ≤ κ := by
  have hκ := aleph0_le_of_aleph_one_le hκ1
  have h1 := mk_finSupp_le (κ := κ) ([] : List Bool) {i : Dl | Node.cohen i ∈ I}
    (Set.univ : Set (List Bool)) hκ hκω ?_ ?_
  rotate_left
  · refine le_trans (mk_le_of_injective (f := fun i : {i : Dl | Node.cohen i ∈ I} =>
      (⟨Node.cohen i.1, i.2⟩ : I)) ?_) hI
    intro a b hab
    exact Subtype.ext (Node.cohen.inj (congrArg Subtype.val hab))
  · exact mk_univ_le ((mk_list_le_max _).trans (max_le hκ ((lt_aleph0_of_finite Bool).le.trans hκ)))
  have h2 := mk_finSupp_le (κ := κ) (∅ : Finset Om1) (I ×ˢ (Set.univ : Set ℕ))
    (Set.univ : Set (Finset Om1)) hκ hκω
    (mk_prodSet_le hκ hI (mk_univ_le (mk_le_aleph0.trans hκ)))
    (mk_univ_le ((mk_le_of_surjective List.toFinset_surjective).trans
      ((mk_list_le_max _).trans (max_le hκ (mk_Om1_le hκ1)))))
  refine (mk_le_mk_of_subset (t := Set.range fun x : {f : Dl → List Bool | {a | f a ≠ []}.Countable ∧
      ∀ a, f a ≠ [] → a ∈ {i : Dl | Node.cohen i ∈ I} ∧ f a ∈ (Set.univ : Set (List Bool))} ×
      {f : Node × ℕ → Finset Om1 | {a | f a ≠ ∅}.Countable ∧
      ∀ a, f a ≠ ∅ → a ∈ I ×ˢ (Set.univ : Set ℕ) ∧ f a ∈ (Set.univ : Set (Finset Om1))} =>
      (⟨x.1.1, Function.curry x.2.1⟩ : Word)) ?_).trans (mk_range_le.trans (mk_prod_le hκ h1 h2))
  intro w hw
  refine ⟨(⟨w.str, hw.1.1.countable, fun i hi => ⟨hw.2 (Or.inl ⟨i, rfl, hi⟩), trivial⟩⟩,
    ⟨Function.uncurry w.fin, hw.1.2.countable, fun a ha => ⟨⟨hw.2 (Or.inr ⟨a.2, ha⟩), trivial⟩,
      trivial⟩⟩), rfl⟩

include hκ1 hκω in
/-- Countable point codes with finite words supported in `I`. -/
theorem mk_codes_le {I : Set Node} (hI : #I ≤ κ) :
    #{y : PCode | y.Ctbl ∧ (∀ w ∈ y.words, w.Fin) ∧ y.nodes ⊆ I} ≤ κ := by
  have hκ := aleph0_le_of_aleph_one_le hκ1
  have hE := mk_ctblSub_le (κ := κ) ((Set.univ : Set ℕ) ×ˢ (Set.univ : Set Bool) ×ˢ
    {w : Word | w.Fin ∧ w.supp ⊆ I}) hκ hκω (mk_prodSet_le hκ (mk_univ_le (mk_le_aleph0.trans hκ))
      (mk_prodSet_le hκ (mk_univ_le ((lt_aleph0_of_finite Bool).le.trans hκ))
        (mk_finWords_le hκ1 hκω hI)))
  refine (mk_le_mk_of_subset (t := Set.range fun E : {E : Set (ℕ × Bool × Word) | E.Countable ∧
      E ⊆ (Set.univ : Set ℕ) ×ˢ (Set.univ : Set Bool) ×ˢ {w : Word | w.Fin ∧ w.supp ⊆ I}} =>
      (⟨E.1⟩ : PCode)) ?_).trans (mk_range_le.trans hE)
  intro y hy
  refine ⟨⟨y.entries, hy.1, fun e he => ⟨trivial, trivial, ?_⟩⟩, rfl⟩
  have hw : e.2.2 ∈ y.words := ⟨e.1, e.2.1, he⟩
  exact ⟨hy.2.1 _ hw, (Set.subset_biUnion_of_mem (u := fun w : Word => w.supp) hw).trans hy.2.2⟩

end Codes

/-! ### Small data -/

/-- Small color codes of depth at most `n`. -/
def ccLevel : ℕ → Set CCode
  | 0 => {F | ∃ d T, F = .tree d T ∧
      T ∈ {T : Set (Stem × Word) | T.Countable ∧
        T ⊆ (Set.univ : Set Stem) ×ˢ {w : Word | w.Fin ∧ w.supp ⊆ Set.univ}}}
  | n + 1 => ccLevel n ∪
      Set.range (fun x : ccLevel n × Finset ℕ × Stem × Stem =>
        ColorCode.dop x.1.1 x.2.1 x.2.2.1 x.2.2.2) ∪
      Set.range (fun x : ccLevel n × Finset ℕ ×
          (ℕ → {y : PCode | y.Ctbl ∧ (∀ w ∈ y.words, w.Fin) ∧ y.nodes ⊆ Set.univ}) =>
        ColorCode.sec x.1.1 x.2.1 fun i => (x.2.2 i).1)

theorem mem_ccLevel (F : CCode) (hc : F.Ctbl) (hw : ∀ w ∈ F.words, w.Fin) :
    ∃ n, F ∈ ccLevel n := by
  induction F with
  | tree d T =>
    exact ⟨0, d, T, rfl, hc, fun x hx => ⟨trivial, hw x.2 ⟨x.1, hx⟩, Set.subset_univ _⟩⟩
  | dop F e σ τ ih =>
    obtain ⟨n, hn⟩ := ih hc hw
    exact ⟨n + 1, Or.inl (Or.inr ⟨(⟨F, hn⟩, e, σ, τ), rfl⟩)⟩
  | sec F e y ih =>
    obtain ⟨n, hn⟩ := ih hc.1 fun w h => hw w (Or.inl h)
    refine ⟨n + 1, Or.inr ⟨(⟨F, hn⟩, e, fun i => ⟨y i, hc.2 i, fun w h => hw w
      (Or.inr (Set.mem_iUnion.2 ⟨i, h⟩)), Set.subset_univ _⟩), rfl⟩⟩

theorem mk_Stem_le : #Stem ≤ #Dl :=
  mk_arrow_nat_le δ_power_aleph0 ((mk_list_le_max _).trans
    (max_le aleph0_le_δ ((lt_aleph0_of_finite (Fin 3)).le.trans aleph0_le_δ)))

theorem mk_ccLevel_le (n : ℕ) : #(ccLevel n) ≤ #Dl := by
  have hκ := aleph0_le_δ
  have hPC := mk_codes_le aleph_one_le_δ δ_power_aleph0 (I := Set.univ) (mk_univ_le mk_Node_le)
  induction n with
  | zero =>
    have hT := mk_ctblSub_le ((Set.univ : Set Stem) ×ˢ {w : Word | w.Fin ∧ w.supp ⊆ Set.univ}) hκ
      δ_power_aleph0 (mk_prodSet_le hκ (mk_univ_le mk_Stem_le)
        (mk_finWords_le aleph_one_le_δ δ_power_aleph0 (mk_univ_le mk_Node_le)))
    refine (mk_le_mk_of_subset (t := Set.range fun x : Finset ℕ × {T : Set (Stem × Word) |
      T.Countable ∧ T ⊆ (Set.univ : Set Stem) ×ˢ {w : Word | w.Fin ∧ w.supp ⊆ Set.univ}} =>
        ColorCode.tree x.1 x.2.1) ?_).trans (mk_range_le.trans (mk_prod_le hκ
          (mk_le_aleph0.trans hκ) hT))
    rintro F ⟨d, T, rfl, hT⟩
    exact ⟨(d, ⟨T, hT⟩), rfl⟩
  | succ n ih =>
    refine (mk_union_le _ _).trans (add_le_of_le hκ ((mk_union_le _ _).trans
      (add_le_of_le hκ ih (mk_range_le.trans ?_))) (mk_range_le.trans ?_))
    · exact mk_prod_le hκ ih (mk_prod_le hκ (mk_le_aleph0.trans hκ)
        (mk_prod_le hκ mk_Stem_le mk_Stem_le))
    · exact mk_prod_le hκ ih (mk_prod_le hκ (mk_le_aleph0.trans hκ)
        (mk_arrow_nat_le δ_power_aleph0 hPC))

theorem mk_smallCC_le : #{F : CCode | F.Ctbl ∧ ∀ w ∈ F.words, w.Fin} ≤ #Dl := by
  refine (mk_le_mk_of_subset (t := ⋃ n, ccLevel n)
    fun F (hF : F ∈ {F : CCode | F.Ctbl ∧ ∀ w ∈ F.words, w.Fin}) =>
      Set.mem_iUnion.2 (mem_ccLevel F hF.1 hF.2)).trans ?_
  refine (mk_iUnion_le _).trans (mul_le_of_le aleph0_le_δ (mk_le_aleph0.trans aleph0_le_δ) ?_)
  exact ciSup_le' mk_ccLevel_le

theorem mk_smallSide_le : #{s : SideItem | s.F.Ctbl ∧ ∀ w ∈ s.F.words, w.Fin} ≤ #Dl := by
  have hκ := aleph0_le_δ
  refine (mk_le_mk_of_subset (t := Set.range fun x : Finset ℕ × (ℕ → Node) ×
      {F : CCode | F.Ctbl ∧ ∀ w ∈ F.words, w.Fin} => (⟨x.1, x.2.1, x.2.2.1⟩ : SideItem)) ?_).trans
    (mk_range_le.trans (mk_prod_le hκ (mk_le_aleph0.trans hκ)
      (mk_prod_le hκ (mk_arrow_nat_le δ_power_aleph0 mk_Node_le) mk_smallCC_le)))
  intro s hs
  exact ⟨(s.d, s.par, ⟨s.F, hs⟩), rfl⟩

theorem mk_smallT_le : #{x : TData | x.Small} ≤ #Dl := by
  have hκ := aleph0_le_δ
  have hP := mk_ctblSub_le (Set.univ : Set Node) hκ δ_power_aleph0 (mk_univ_le mk_Node_le)
  have hS := mk_ctblSub_le {s : SideItem | s.F.Ctbl ∧ ∀ w ∈ s.F.words, w.Fin} hκ δ_power_aleph0
    mk_smallSide_le
  have hF := mk_finSupp_le (κ := #Dl) (none : Option PCode) (Set.univ : Set (Node × Om1))
    (Option.some '' {y : PCode | y.Ctbl ∧ (∀ w ∈ y.words, w.Fin) ∧ y.nodes ⊆ Set.univ}) hκ
    δ_power_aleph0 (mk_univ_le (mk_prod_le hκ mk_Node_le (mk_Om1_le aleph_one_le_δ)))
    (mk_image_le.trans (mk_codes_le aleph_one_le_δ δ_power_aleph0 (mk_univ_le mk_Node_le)))
  refine (mk_le_mk_of_subset (t := Set.range fun x : {P : Set Node | P.Countable ∧ P ⊆ Set.univ} ×
      Om1 × {f : Node × Om1 → Option PCode | {a | f a ≠ none}.Countable ∧ ∀ a, f a ≠ none →
        a ∈ (Set.univ : Set (Node × Om1)) ∧
        f a ∈ Option.some '' {y : PCode | y.Ctbl ∧ (∀ w ∈ y.words, w.Fin) ∧ y.nodes ⊆ Set.univ}} ×
      {S : Set SideItem | S.Countable ∧ S ⊆ {s : SideItem | s.F.Ctbl ∧ ∀ w ∈ s.F.words, w.Fin}} =>
      (⟨x.1.1, x.2.1, Function.curry x.2.2.1.1, x.2.2.2.1⟩ : TData)) ?_).trans
    (mk_range_le.trans (mk_prod_le hκ hP (mk_prod_le hκ (mk_Om1_le aleph_one_le_δ)
      (mk_prod_le hκ hF hS))))
  intro x hx
  refine ⟨(⟨x.parents, hx.1, Set.subset_univ _⟩, x.height,
    ⟨Function.uncurry x.stem, ?_, fun a ha => ⟨trivial, ?_⟩⟩, ⟨x.side, hx.2.1, hx.2.2.2.2⟩), rfl⟩
  · refine (hx.1.prod (Om1.countable_Iio x.height)).mono fun a ha => ?_
    exact hx.2.2.1 a.1 a.2 ha
  · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists.1 ha
    have hy' : x.stem a.1 a.2 = some y := hy.symm
    refine ⟨y, ⟨(hx.2.2.2.1 a.1 a.2 y hy').1, (hx.2.2.2.1 a.1 a.2 y hy').2, Set.subset_univ _⟩, ?_⟩
    exact hy

theorem mk_smallR_le : #{x : RData | x.Small} ≤ #Dl := by
  have hκ := aleph0_le_δ
  have hP := mk_ctblSub_le (Set.univ : Set Node) hκ δ_power_aleph0 (mk_univ_le mk_Node_le)
  have hF := mk_finSupp_le (κ := #Dl) false (Set.univ : Set (Node × Om1)) (Set.univ : Set Bool) hκ
    δ_power_aleph0 (mk_univ_le (mk_prod_le hκ mk_Node_le (mk_Om1_le aleph_one_le_δ)))
    (mk_univ_le ((lt_aleph0_of_finite Bool).le.trans hκ))
  refine (mk_le_mk_of_subset (t := Set.range fun x : {P : Set Node | P.Countable ∧ P ⊆ Set.univ} ×
      Om1 × {f : Node × Om1 → Bool | {a | f a ≠ false}.Countable ∧ ∀ a, f a ≠ false →
        a ∈ (Set.univ : Set (Node × Om1)) ∧ f a ∈ (Set.univ : Set Bool)} =>
      (⟨x.1.1, x.2.1, Function.curry x.2.2.1⟩ : RData)) ?_).trans
    (mk_range_le.trans (mk_prod_le hκ hP (mk_prod_le hκ (mk_Om1_le aleph_one_le_δ) hF)))
  intro x hx
  refine ⟨(⟨x.nodes, hx.1, Set.subset_univ _⟩, x.height,
    ⟨Function.uncurry x.str, ?_, fun _ _ => ⟨trivial, trivial⟩⟩), rfl⟩
  refine (hx.1.prod (Om1.countable_Iio x.height)).mono fun a ha => ?_
  exact hx.2 a.1 a.2 (Bool.not_eq_false _ ▸ ha)

theorem mk_smallCond_le : #{p : Cond | p.Small} ≤ #Dl := by
  have hκ := aleph0_le_δ
  have hL : #{x : LDatum | x.t.Small ∧ x.r.Small} ≤ #Dl := by
    refine (mk_le_mk_of_subset (t := Set.range fun x : {x : TData | x.Small} × {x : RData | x.Small} =>
      (⟨x.1.1, x.2.1⟩ : LDatum))
      fun x (hx : x ∈ {x : LDatum | x.t.Small ∧ x.r.Small}) => ⟨(⟨x.t, hx.1⟩, ⟨x.r, hx.2⟩), rfl⟩).trans
      (mk_range_le.trans (mk_prod_le hκ mk_smallT_le mk_smallR_le))
  refine (mk_le_mk_of_subset (t := {f : Th → LDatum | {a | f a ≠ LDatum.empty}.Countable ∧
    ∀ a, f a ≠ LDatum.empty → a ∈ (Set.univ : Set Th) ∧ f a ∈ {x : LDatum | x.t.Small ∧ x.r.Small}})
    fun p (hp : p ∈ {p : Cond | p.Small}) => ⟨hp.1, fun a _ => ⟨trivial, hp.2 a⟩⟩).trans ?_
  exact mk_finSupp_le _ _ _ hκ δ_power_aleph0 (mk_univ_le (mk_Th ▸ θc_lt_δ.le)) hL

/-- There are at most `δ` small types. -/
theorem card_smallType_le : #{τ : TypeData // τ.Small} ≤ #Dl := by
  have hκ := aleph0_le_δ
  have hW := mk_finWords_le aleph_one_le_δ δ_power_aleph0 (I := Set.univ) (mk_univ_le mk_Node_le)
  have hPC := mk_codes_le aleph_one_le_δ δ_power_aleph0 (I := Set.univ) (mk_univ_le mk_Node_le)
  set T : Set (Cond × Word × PCode) := {p : Cond | p.Small} ×ˢ {w : Word | w.Fin ∧ w.supp ⊆ Set.univ} ×ˢ
    {y : PCode | y.Ctbl ∧ (∀ w ∈ y.words, w.Fin) ∧ y.nodes ⊆ Set.univ} with hT_def
  have hT : #T ≤ #Dl := mk_prodSet_le hκ mk_smallCond_le (mk_prodSet_le hκ hW hPC)
  have htab : #{E : Set (Cond × Word × PCode) | #E ≤ μc ∧ E ⊆ T} ≤ #Dl :=
    (mk_boundedSub_le T μc).trans ((power_le_power_right (max_le hT hκ)).trans δ_power_μ.le)
  have he : #(Mu → Node) ≤ #Dl := by
    rw [← power_def]
    exact (power_le_power_right mk_Node_le).trans δ_power_μ.le
  show #(↥{τ : TypeData | τ.Small}) ≤ #Dl
  refine (mk_le_mk_of_subset (t := Set.range fun x : (Mu → Node) ×
      {E : Set (Cond × Word × PCode) | #E ≤ μc ∧ E ⊆ T} => (⟨x.1, x.2.1⟩ : TypeData)) ?_).trans
    (mk_range_le.trans (mk_prod_le hκ he htab))
  intro τ hτ
  refine ⟨(τ.e, ⟨τ.tab, hτ.1, fun x hx => ?_⟩), rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := hτ.2 x hx
  exact ⟨h1, ⟨h2, Set.subset_univ _⟩, h3, h4, Set.subset_univ _⟩

/-- A fixed injective coding of small types by copy indices. -/
noncomputable def typeEnc : {τ : TypeData // τ.Small} ↪ Dl :=
  Classical.choice ((Cardinal.le_def _ _).mp card_smallType_le)

open Classical in
/-- Decoding. -/
noncomputable def typeDec (j : Dl) : Option TypeData :=
  if h : ∃ τ, typeEnc τ = j then some (Classical.choose h).1 else none

/-- The image `I_t` of the enumeration of a parent node's type. -/
noncomputable def typeImage (j : Dl) : Set Node :=
  match typeDec j with
  | some τ => Set.range τ.e
  | none => ∅

/-- The predecessors of a node. -/
noncomputable def Node.pred : Node → Set Node
  | .cohen _ => ∅
  | .parent _ j _ => typeImage j
  | .rnode γ j i _ => insert (Node.parent γ j i) (typeImage j)

/-- Downward closed sets of nodes. -/
def DownClosed (J : Set Node) : Prop := ∀ n ∈ J, n.pred ⊆ J

end OCA
