import OCA.Construction.Basic
import OCA.Codes.Forcing

/-!
# PROOF.md §2: the recursion defining the layers, `C_α` and `S_α`

At each layer `ξ` we compute (from the layers below `ξ`) its nodes `D(ξ)`, which data are legal at
`ξ` (as the set of prefixes forcing legality) and when one datum strengthens another (as the set of
prefixes forcing it).  From such a history we derive

* `Cset H α`, the conditions of `C_α`, ordered by "each layer is strengthened as forced by the
  stronger prefix" (`Rle`; the preorder on `CT H α` is its reflexive-transitive closure, which
  coincides with `Rle` once transitivity is proved);
* `inS H β w`, the prefixes forcing that the word `w` is legal in `S_β`: at every `R` layer the
  restriction of `w` to the strictly earlier layers forces that the finite sets listed at that layer
  are cliques;
* `PTm H α β`, the two-step preorder `C_α * S_β` of concrete pairs `(p, s)`, `p` forcing `s` legal.

Statements "`p ⊩_{C_γ} 1_{S_γ} ⊩ φ`" are written `(p, ∅) ⊩ φ` in `PTm H γ γ`.
-/

namespace OCA

open Classical

noncomputable section

/-- The data computed at one layer. -/
structure LayerSpec where
  /-- `D(ξ)` -/
  nodes : Set Node
  /-- prefixes forcing that a datum is legal at this layer -/
  legal : LDatum → Set Cond
  /-- prefixes forcing that the first datum strengthens the second at this layer -/
  le : LDatum → LDatum → Set Cond

instance : Inhabited LayerSpec := ⟨⟨∅, fun _ => ∅, fun _ _ => ∅⟩⟩

section Derived

variable (H : Th → LayerSpec)

/-- `D_{<α}`. -/
def nodesBelow (α : WithTop Th) : Set Node :=
  {n | ∃ η : Th, (η : WithTop Th) < α ∧ n ∈ (H η).nodes}

/-- The conditions of `C_α`. -/
def Cset (α : WithTop Th) : Set Cond :=
  {p | p.Small ∧ (∀ η : Th, ¬ (η : WithTop Th) < α → p η = LDatum.empty) ∧
       ∀ η : Th, (η : WithTop Th) < α → p.restrict η ∈ (H η).legal (p η)}

/-- The defining relation of the order of `C_α`: every layer of `p` strengthens that of `q`, as
forced by the prefix of `p`. -/
def Rle (α : WithTop Th) (p q : Cond) : Prop :=
  ∀ η : Th, (η : WithTop Th) < α → p.restrict η ∈ (H η).le (p η) (q η)

/-- `C_α`. -/
structure CT (α : WithTop Th) : Type where
  val : Cond
  mem : val ∈ Cset H α

instance (α : WithTop Th) : LE (CT H α) :=
  ⟨fun p q => Relation.ReflTransGen (fun a b : CT H α => Rle H α a.val b.val) p q⟩

instance (α : WithTop Th) : Preorder (CT H α) where
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans

/-- The order of `C_α` on raw conditions. -/
def CLe (α : WithTop Th) (p q : Cond) : Prop :=
  ∃ (hp : p ∈ Cset H α) (hq : q ∈ Cset H α), (⟨p, hp⟩ : CT H α) ≤ ⟨q, hq⟩

/-! ### Words, the two-step preorders, cliques -/

/-- Word legality given a valuation `cv` of the clique statements: `cv ρ w` is the set of pairs of
`C_{ρ+1} * S_ρ` forcing that the sets listed by `w` at the `R` layer `ρ` are cliques. -/
def inSWith (cv : Th → Word → Set (Cond × Word)) (β : WithTop Th) (w : Word) : Set Cond :=
  {p | w.Fin ∧ w.supp ⊆ nodesBelow H β ∧ (∀ r n, w.fin r n ≠ ∅ → r.IsRNode) ∧
       ∀ ρ : Th, ρ.IsR → (ρ : WithTop Th) < β → w.atLayer ρ ≠ Word.empty →
         (p.restrict ρ.succ, w.below ρ) ∈ cv ρ w}

/-- The pairs of `C_α * S_β`. -/
def PSet (cv : Th → Word → Set (Cond × Word)) (α β : WithTop Th) : Set (Cond × Word) :=
  {x | x.1 ∈ Cset H α ∧ x.1 ∈ inSWith H cv β x.2}

/-- `C_α * S_β`. -/
structure PT (cv : Th → Word → Set (Cond × Word)) (α β : WithTop Th) : Type where
  val : Cond × Word
  mem : val ∈ PSet H cv α β

instance (cv : Th → Word → Set (Cond × Word)) (α β : WithTop Th) : LE (PT H cv α β) :=
  ⟨fun x y => (⟨x.val.1, x.mem.1⟩ : CT H α) ≤ ⟨y.val.1, y.mem.1⟩ ∧ x.val.2 ≤ y.val.2⟩

instance (cv : Th → Word → Set (Cond × Word)) (α β : WithTop Th) : Preorder (PT H cv α β) where
  le_refl _ := ⟨le_refl _, le_refl _⟩
  le_trans _ _ _ hxy hyz := ⟨le_trans hxy.1 hyz.1, le_trans hxy.2 hyz.2⟩

section Atoms

variable {H} {cv : Th → Word → Set (Cond × Word)} {α β : WithTop Th}

/-- `[w ∈ Ġ]`: the pairs whose word extends `w`. -/
def wordAtom (w : Word) : Set (PT H cv α β) := {x | x.val.2 ≤ w}

/-- `[p ∈ Ḣ]`. -/
def condAtom (p : Cond) : Set (PT H cv α β) := {x | CLe H α x.val.1 p}

/-- The bits of a point code read in the `S` generic. -/
def codeBits (y : PCode) : Bits (PT H cv α β) := y.bits wordAtom

/-- The bits of the point filled in the slot `(t, ξ)` of the `T` layer `γ`, read in the generics. -/
def slotBits (γ : Th) (t : Node) (ξ : Om1) : Bits (PT H cv α β) := fun n b =>
  {x | ∃ y : PCode, (x.val.1 γ).t.stem t ξ = some y ∧ ∃ w, (n, b, w) ∈ y.entries ∧ x.val.2 ≤ w}

/-- `[ξ ∈ A_r]` for an `R` node at the layer `ρ`. -/
def inAAtom (ρ : Th) (r : Node) (ξ : Om1) : Set (PT H cv α β) :=
  {x | r ∈ (x.val.1 ρ).r.nodes ∧ ξ < (x.val.1 ρ).r.height ∧ (x.val.1 ρ).r.str r ξ = true}

/-- `[the slot (t, ξ) is nonempty]` at the `T` layer `γ`. -/
def filledAtom (γ : Th) (t : Node) (ξ : Om1) : Set (PT H cv α β) :=
  {x | (x.val.1 γ).t.stem t ξ ≠ none}

end Atoms

/-- The predecessor `T` layer of an `R` layer. -/
noncomputable def Th.pred (ρ : Th) : Th := if h : ρ.IsR then Classical.choose h else ρ

/-- The clique statement for the sets listed by `w` at the `R` layer `ρ = γ+1`, as an element of
`RO (C_{ρ+1} * S_ρ)`: every listed slot lies in `A_r` and is nonempty, and the points in distinct
listed slots are pairwise `G`-adjacent. -/
noncomputable def cliqueRO (cv : Th → Word → Set (Cond × Word)) (ρ : Th) (w : Word) :
    RO (PT H cv (ρ.succ : WithTop Th) (ρ : WithTop Th)) :=
  ⨅ (r : Node) (n : ℕ) (_ : r.layer = ρ),
    (⨅ ξ ∈ w.fin r n,
        (BForm.meets (inAAtom ρ r ξ)).val ⊓ (BForm.meets (filledAtom ρ.pred r.par ξ)).val) ⊓
    (⨅ ξ ∈ w.fin r n, ⨅ ξ' ∈ w.fin r n, ⨅ (_ : ξ ≠ ξ'),
        (adjF (slotBits ρ.pred r.par ξ) (slotBits ρ.pred r.par ξ')).val)

/-- The clique valuation, by recursion on the `R` layers. -/
noncomputable def cliqueVal : Th → Word → Set (Cond × Word) :=
  (wellFounded_lt (α := Th)).fix fun ρ IH w =>
    if ρ.IsR then
      PT.val '' (cliqueRO H (fun ρ' => if h : ρ' < ρ then IH ρ' h else fun _ => ∅) ρ w).carrier
    else Set.univ

/-- `p ⊩_{C} w ∈ S_β`. -/
def inS (β : WithTop Th) (w : Word) : Set Cond := inSWith H (cliqueVal H) β w

/-- `C_α * S_β` with the clique valuation. -/
abbrev PTm (α β : WithTop Th) : Type := PT H (cliqueVal H) α β

/-- `P_γ = C_γ * S_γ`. -/
abbrev PG (γ : Th) : Type := PTm H (γ : WithTop Th) (γ : WithTop Th)

/-- `p ⊩_{C_γ} (1_{S_γ} ⊩ φ)`, i.e. `(p, ∅) ⊩ φ`. -/
def forcedOne (γ : Th) (φ : RO (PG H γ)) : Set Cond :=
  {p | ∃ h : (p, Word.empty) ∈ PSet H (cliqueVal H) γ γ, (⟨(p, Word.empty), h⟩ : PG H γ) ⊩ φ}

/-- The same as an element of `RO C_γ`. -/
noncomputable def forcedOneRO (γ : Th) (φ : RO (PG H γ)) : RO (CT H γ) :=
  RO.reg {p | p.val ∈ forcedOne H γ φ}

/-! ### The `T` layers -/

/-- The type of a parent node. -/
noncomputable def typeOf : Node → Option TypeData
  | .parent _ j _ => typeDec j
  | _ => none

/-- The image `I_t` of the enumeration of the type of a parent node. -/
noncomputable def imageOf (t : Node) : Set Node :=
  match typeOf t with
  | some τ => Set.range τ.e
  | none => ∅

/-- `[x ∈ X(𝒳)]` in `P_γ`, formula (3). -/
noncomputable def inXRO (γ : Th) (τ : TypeData) (x : Bits (PG H γ)) : RO (PG H γ) :=
  ⨆ e ∈ τ.tab, (BForm.meets (condAtom e.1)).val ⊓ (BForm.meets (wordAtom e.2.1)).val ⊓
    (eqF x (codeBits e.2.2)).val

/-- `[x ∈ X_t]`. -/
noncomputable def inXtRO (γ : Th) (t : Node) (x : Bits (PG H γ)) : RO (PG H γ) :=
  match typeOf t with
  | some τ => inXRO H γ τ x
  | none => ⊥

/-- Condition (4) for a type at the `T` layer `γ`: below every condition of `C_γ` and for every
sequence of unary color codes, some condition forces (over `1_{S_γ}`) that some `S[I]` point code
lies in `X(𝒳)` and avoids all of them. -/
def Cond4 (γ : Th) (τ : TypeData) : Prop :=
  ∀ F : ℕ → CCode,
    (∀ j, (∃ i, (F j).dim = {i}) ∧ (F j).Ctbl ∧ (∀ w ∈ (F j).words, w.Fin) ∧
      (F j).nodes ⊆ nodesBelow H γ) →
    ∀ p ∈ Cset H γ, ∃ q, CLe H γ q p ∧ ∃ y : PCode, y.Ctbl ∧ (∀ w ∈ y.words, w.Fin) ∧
      y.nodes ⊆ Set.range τ.e ∧
      q ∈ forcedOne H γ (inXRO H γ τ (codeBits y) ⊓
        ⨅ j, (memF wordAtom (F j) (fun _ => codeBits y)).valᶜ)

/-- The types included at the `T` layer `γ` (§2.2). -/
def Included (γ : Th) (τ : TypeData) : Prop :=
  τ.Small ∧ Function.Injective τ.e ∧ Set.range τ.e ⊆ nodesBelow H γ ∧
  DownClosed (Set.range τ.e) ∧
  (∀ x ∈ τ.tab, x.1 ∈ Cset H γ ∧ x.1.nodes ⊆ Set.range τ.e ∧ x.2.1.supp ⊆ Set.range τ.e ∧
    x.2.2.nodes ⊆ Set.range τ.e) ∧
  Cond4 H γ τ

/-- The point codes filled by a `T` datum at the slots `(par i, ξs i)`. -/
def tupleCodes (x : TData) (par : ℕ → Node) (ξs : ℕ → Om1) : ℕ → PCode :=
  fun i => (x.stem (par i) (ξs i)).getD ⟨∅⟩

/-- New slots of `x'` over `x` for the positions `e` of a parent list: pairwise distinct nonempty
slots between the old and the new height. -/
def NewSlots (x' x : TData) (e : Finset ℕ) (par : ℕ → Node) (ξs : ℕ → Om1) : Prop :=
  (∀ i ∈ e, x.height ≤ ξs i ∧ ξs i < x'.height ∧ x'.stem (par i) (ξs i) ≠ none) ∧
  ∀ i ∈ e, ∀ i' ∈ e, i ≠ i' → (par i, ξs i) ≠ (par i', ξs i')

/-- Legality of a `T` datum (§2.3). -/
def tLegal (γ : Th) (Dγ : Set Node) (x : LDatum) : Set Cond :=
  {p | p ∈ Cset H γ ∧ x.r = RData.empty ∧ x.t.Small ∧ x.t.parents ⊆ Dγ ∧
    (∀ t ξ y, x.t.stem t ξ = some y →
      y.nodes ⊆ imageOf t ∧ p ∈ forcedOne H γ (inXtRO H γ t (codeBits y))) ∧
    (∀ s ∈ x.t.side, s.d.Nonempty ∧ (∀ i, s.par i ∈ x.t.parents) ∧ s.F.dim = s.d ∧
      s.F.nodes ⊆ nodesBelow H γ ∧
      ∀ e : Finset ℕ, e.Nonempty → e ⊂ s.d → ∀ σ τ : FStem (s.d \ e),
        Crossing (s.d \ e) σ.toStem τ.toStem → ⟨e, s.par, .dop s.F e σ.toStem τ.toStem⟩ ∈ x.t.side)}

/-- The forced part of the strengthening relation of a `T` layer, rules 1 and 2 of §2.3. -/
noncomputable def tRules (γ : Th) (x' x : TData) : RO (CT H γ) :=
  ⨅ s ∈ x.side,
    (⨅ (ξs : ℕ → Om1) (_ : NewSlots x' x s.d s.par ξs),
      forcedOneRO H γ (memF wordAtom s.F (fun i => codeBits (tupleCodes x' s.par ξs i))).valᶜ) ⊓
    (⨅ (e : Finset ℕ) (_ : e.Nonempty) (_ : e ⊂ s.d) (ξs : ℕ → Om1) (_ : NewSlots x' x e s.par ξs),
      ⨆ s' ∈ x'.side, ⨆ (_ : s'.d = s.d \ e ∧ ∀ i ∈ s.d \ e, s'.par i = s.par i),
        forcedOneRO H γ (eqColorF wordAtom s'.F (.sec s.F e (tupleCodes x' s.par ξs))).val)

/-- The strengthening relation of a `T` layer. -/
def tLe (γ : Th) (x' x : LDatum) : Set Cond :=
  {p | ∃ hp : p ∈ Cset H γ, x.t.parents ⊆ x'.t.parents ∧ x.t.height ≤ x'.t.height ∧
    (∀ t ∈ x.t.parents, ∀ ξ < x.t.height, x'.t.stem t ξ = x.t.stem t ξ) ∧ x.t.side ⊆ x'.t.side ∧
    (⟨p, hp⟩ : CT H γ) ⊩ tRules H γ x'.t x.t}

/-! ### The `R` layers -/

/-- Legality of an `R` datum (§2.4). -/
def rLegal (ξ : Th) (Dξ : Set Node) (x : LDatum) : Set Cond :=
  {p | p ∈ Cset H ξ ∧ x.t = TData.empty ∧ x.r.Small ∧ x.r.nodes ⊆ Dξ}

/-- The strengthening relation of an `R` layer: keep the strings and, on the new heights, the nodes
of the old condition with the same parent take the same bit. -/
def rLe (ξ : Th) (x' x : LDatum) : Set Cond :=
  {p | p ∈ Cset H ξ ∧ x.r.nodes ⊆ x'.r.nodes ∧ x.r.height ≤ x'.r.height ∧
    (∀ r ∈ x.r.nodes, ∀ ζ < x.r.height, x'.r.str r ζ = x.r.str r ζ) ∧
    ∀ r ∈ x.r.nodes, ∀ r' ∈ x.r.nodes, r.par = r'.par →
      ∀ ζ, x.r.height ≤ ζ → ζ < x'.r.height → x'.r.str r ζ = x'.r.str r' ζ}

/-! ### One layer -/

/-- The nodes of the layer `ξ`. -/
def layerNodes (ξ : Th) : Set Node :=
  if ξ.IsZero then {n | ∃ i, n = Node.cohen i}
  else if ξ.IsT then {n | ∃ j i τ, n = Node.parent ξ j i ∧ typeDec j = some τ ∧ Included H ξ τ}
  else if ξ.IsR then {n | ∃ γ j i k, n = Node.rnode γ j i k ∧ γ.IsT ∧ γ.succ = ξ ∧
      Node.parent γ j i ∈ (H γ).nodes}
  else ∅

/-- The layer `ξ` computed from the history `H` (only the layers below `ξ` are used). -/
noncomputable def buildLayer (ξ : Th) : LayerSpec :=
  let D := layerNodes H ξ
  { nodes := D
    legal := fun x =>
      if ξ.IsT then tLegal H ξ D x
      else if ξ.IsR then rLegal H ξ D x
      else {p | p ∈ Cset H ξ ∧ x = LDatum.empty}
    le := fun x' x =>
      if ξ.IsT then tLe H ξ x' x
      else if ξ.IsR then rLe H ξ x' x
      else Cset H ξ }

end Derived

/-- The layers, by recursion on `Th`. -/
noncomputable def spec : Th → LayerSpec :=
  (wellFounded_lt (α := Th)).fix fun ξ IH =>
    buildLayer (fun η => if h : η < ξ then IH η h else default) ξ

/-! ## The forcing notions -/

/-- `C_α`. -/
abbrev Cα (α : WithTop Th) : Type := CT spec α

/-- `C_θ * S_θ`: the final forcing `ℙ`. -/
abbrev Pfinal : Type := PTm spec ⊤ ⊤

end

end OCA
