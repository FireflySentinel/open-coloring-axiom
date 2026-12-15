import OCA.Construction.Basic
import OCA.Codes.Forcing

/-!
# The forcing, §3: the recursion defining the stages, `C_α` and `S_α`

At each stage `ξ` we compute (from the stages below `ξ`) its nodes `D(ξ)`, which entries are
legal at `ξ` (as the set of prefixes forcing legality) and when one entry strengthens another (as
the set of prefixes forcing it).  From such a history we derive

* `Cset H α`, the conditions of `C_α`, ordered by "each entry is strengthened as forced by the
  stronger prefix" (`Rle`; the preorder on `CT H α` is its reflexive-transitive closure, which
  coincides with `Rle` once transitivity is proved);
* `inS H β w`, the prefixes forcing that the word `w` is legal in `S_β`: at every positive stage
  `ρ` the restriction of `w` to the earlier stages forces that the finite sets of indices written
  by `w` at `ρ` lie in the factors `K_t` of (4) (nonblank, pairwise adjacent values);
* `PTm H α β`, the two-step preorder `C_α * S_β` of concrete pairs `(p, s)`, `p` forcing `s` legal.

Statements "`p ⊩_{C_γ} 1_{S_γ} ⊩ φ`" are written `(p, ∅) ⊩ φ` in `PTm H γ γ`.

At a positive stage `γ` (§3.2): an entry lists countably many nodes of `D(γ)`, has a height,
writes point codes supported by the predecessors of each node, and carries countably many colors on
`D_{<γ}`, closed under the formal projections (1) and under sections at tuples of its point
codes.  To strengthen: keep listed nodes and colors, keep or raise the height, end-extend the
sequences; on the new interval of heights, (i) copies listed in the weaker entry agree, and (ii)
every tuple of nonblank entries of nodes listed in the weaker entry, at distinct positions
`(A_t, ξ)`, avoids every color of the weaker entry of the same arity, as forced by the stronger
prefix (2).
-/

namespace OCA

open Classical

noncomputable section

/-- The data computed at one stage. -/
structure LayerSpec where
  /-- `D(ξ)` -/
  nodes : Set Node
  /-- prefixes forcing that an entry is legal at this stage -/
  legal : Datum → Set Cond
  /-- prefixes forcing that the first entry strengthens the second at this stage -/
  le : Datum → Datum → Set Cond

instance : Inhabited LayerSpec := ⟨⟨∅, fun _ => ∅, fun _ _ => ∅⟩⟩

section Derived

variable (H : Th → LayerSpec)

/-- `D_{<α}`. -/
def nodesBelow (α : WithTop Th) : Set Node :=
  {n | ∃ η : Th, (η : WithTop Th) < α ∧ n ∈ (H η).nodes}

/-- The conditions of `C_α`. -/
def Cset (α : WithTop Th) : Set Cond :=
  {p | p.Small ∧ (∀ η : Th, ¬ (η : WithTop Th) < α → p η = Datum.empty) ∧
       ∀ η : Th, (η : WithTop Th) < α → p.restrict η ∈ (H η).legal (p η)}

/-- The defining relation of the order of `C_α`: every entry of `p` strengthens that of `q`, as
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
`C_{ρ+1} * S_ρ` forcing that the sets written by `w` at the positive stage `ρ` lie in the factors
`K_t`. -/
def inSWith (cv : Th → Word → Set (Cond × Word)) (β : WithTop Th) (w : Word) : Set Cond :=
  {p | w.Fin ∧ w.supp ⊆ nodesBelow H β ∧ (∀ r, w.fin r ≠ ∅ → r.IsNode) ∧
       ∀ ρ : Th, ¬ ρ.IsZero → (ρ : WithTop Th) < β → w.atLayer ρ ≠ Word.empty →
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

/-- The bits of the point code `w_{t,ξ}` written at the place `ξ` of the node `t` of the stage `γ`,
read in the generics. -/
def slotBits (γ : Th) (t : Node) (ξ : Om1) : Bits (PT H cv α β) := fun n b =>
  {x | ∃ y : PCode, (x.val.1 γ).seq t ξ = some y ∧ ∃ w, (n, b, w) ∈ y.entries ∧ x.val.2 ≤ w}

/-- `[ξ ∈ E_t]`: the place `ξ` of the node `t` of the stage `γ` is nonblank. -/
def filledAtom (γ : Th) (t : Node) (ξ : Om1) : Set (PT H cv α β) :=
  {x | (x.val.1 γ).seq t ξ ≠ none}

end Atoms

/-- The clique statement (4) for the sets written by `w` at the positive stage `ρ`, as an element
of `RO (C_{ρ+1} * S_ρ)`: every written index is nonblank, and the values at distinct written indices
of the same node are `G`-adjacent. -/
noncomputable def cliqueRO (cv : Th → Word → Set (Cond × Word)) (ρ : Th) (w : Word) :
    RO (PT H cv (ρ.succ : WithTop Th) (ρ : WithTop Th)) :=
  ⨅ (r : Node) (_ : r.layer = ρ),
    (⨅ ξ ∈ w.fin r, (BForm.meets (filledAtom ρ r ξ)).val) ⊓
    (⨅ ξ ∈ w.fin r, ⨅ ξ' ∈ w.fin r, ⨅ (_ : ξ ≠ ξ'),
        (adjF (slotBits ρ r ξ) (slotBits ρ r ξ')).val)

/-- The clique valuation, by recursion on the stages. -/
noncomputable def cliqueVal : Th → Word → Set (Cond × Word) :=
  (wellFounded_lt (α := Th)).fix fun ρ IH w =>
    if ρ.IsZero then Set.univ
    else PT.val '' (cliqueRO H (fun ρ' => if h : ρ' < ρ then IH ρ' h else fun _ => ∅) ρ w).carrier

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

/-! ### The positive stages -/

/-- The point codes written by an entry at the places `(ts i, ξs i)` (the empty code at blanks). -/
def tupleCodes (x : Datum) (ts : ℕ → Node) (ξs : ℕ → Om1) : ℕ → PCode :=
  fun i => (x.seq (ts i) (ξs i)).getD ⟨∅⟩

/-- Tuples of point codes of an entry for the formal sections at the coordinates `e`: a code of
the entry at each coordinate of `e`, the empty code elsewhere. -/
def secCodes (x : Datum) (e : Finset ℕ) : Set (ℕ → PCode) :=
  {y | (∀ i ∈ e, y i ∈ x.codes) ∧ ∀ i, i ∉ e → y i = ⟨∅⟩}

/-- New places of `x'` over `x` for the coordinates `d`: nodes listed in `x`, nonblank places of
`x'` between the old and the new height, at pairwise distinct positions `(A_t, ξ)`. -/
def NewSlots (x' x : Datum) (d : Finset ℕ) (ts : ℕ → Node) (ξs : ℕ → Om1) : Prop :=
  (∀ i ∈ d, ts i ∈ x.listed ∧ x.height ≤ ξs i ∧ ξs i < x'.height ∧ x'.seq (ts i) (ξs i) ≠ none) ∧
  ∀ i ∈ d, ∀ i' ∈ d, i ≠ i' → ((ts i).pred, ξs i) ≠ ((ts i').pred, ξs i')

/-- Legality of an entry at a positive stage (§3.2). -/
def posLegal (γ : Th) (Dγ : Set Node) (x : Datum) : Set Cond :=
  {p | p ∈ Cset H γ ∧ x.Small ∧ x.listed ⊆ Dγ ∧
    (∀ t ξ y, x.seq t ξ = some y → y.nodes ⊆ t.pred) ∧
    (∀ F ∈ x.colors, F.dim.Nonempty ∧ F.nodes ⊆ nodesBelow H γ) ∧
    (∀ F ∈ x.colors, ∀ e : Finset ℕ, e.Nonempty → e ⊂ F.dim → ∀ σ τ : FStem (F.dim \ e),
        Crossing (F.dim \ e) σ.toStem τ.toStem → ColorCode.dop F e σ.toStem τ.toStem ∈ x.colors) ∧
    (∀ F ∈ x.colors, ∀ e : Finset ℕ, e.Nonempty → e ⊂ F.dim → ∀ y ∈ secCodes x e,
        ColorCode.sec F e y ∈ x.colors)}

/-- The forced part (rule (ii), formula (2)) of the strengthening relation at a positive stage. -/
noncomputable def posRules (γ : Th) (x' x : Datum) : RO (CT H γ) :=
  ⨅ F ∈ x.colors, ⨅ (ts : ℕ → Node) (ξs : ℕ → Om1) (_ : NewSlots x' x F.dim ts ξs),
    forcedOneRO H γ (memF wordAtom F (fun i => codeBits (tupleCodes x' ts ξs i))).valᶜ

/-- The strengthening relation at a positive stage. -/
def posLe (γ : Th) (x' x : Datum) : Set Cond :=
  {p | ∃ hp : p ∈ Cset H γ, x.listed ⊆ x'.listed ∧ x.height ≤ x'.height ∧
    (∀ t ∈ x.listed, ∀ ξ < x.height, x'.seq t ξ = x.seq t ξ) ∧ x.colors ⊆ x'.colors ∧
    (∀ t ∈ x.listed, ∀ t' ∈ x.listed, t.pred = t'.pred →
      ∀ ξ, x.height ≤ ξ → ξ < x'.height → x'.seq t ξ = x'.seq t' ξ) ∧
    (⟨p, hp⟩ : CT H γ) ⊩ posRules H γ x' x}

/-! ### One stage -/

/-- The nodes of the stage `ξ`: the Cohen nodes at stage `0`; at a positive stage the copies
`node ξ j i`, `i < ω₁`, over every downward closed `A ⊆ D_{<ξ}` of size at most `μ` coded by `j`. -/
def layerNodes (ξ : Th) : Set Node :=
  if ξ.IsZero then {n | ∃ i, n = Node.cohen i}
  else {n | ∃ j i, n = Node.node ξ j i ∧ j ∈ Set.range predEnc ∧
    predDec j ⊆ nodesBelow H ξ ∧ DownClosed (predDec j)}

/-- The stage `ξ` computed from the history `H` (only the stages below `ξ` are used). -/
noncomputable def buildLayer (ξ : Th) : LayerSpec :=
  let D := layerNodes H ξ
  { nodes := D
    legal := fun x =>
      if ξ.IsZero then {p | p ∈ Cset H ξ ∧ x = Datum.empty} else posLegal H ξ D x
    le := fun x' x => if ξ.IsZero then Cset H ξ else posLe H ξ x' x }

end Derived

/-- The stages, by recursion on `Th`. -/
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
