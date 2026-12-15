import OCA.Construction.API
import OCA.Construction.Perm.Action
import OCA.Construction.Perm.Shape
import OCA.Layers.T
import OCA.Layers.R
import OCA.Construction.Unfold
import OCA.Construction.Order
import OCA.Sec6.RDefs

/-!
# PROOF.md §5: the setting of Lemma 6

* The countable elementary submodel `M` is replaced by a countable set of *objects* (layers, nodes,
  conditions, words, codes, side items, countable ordinals, node sets, tables) closed under an
  explicit family of Skolem functions (`basicSk`), together with the Skolem functions of a
  countable family `𝒬` of *questions* (`QFam`).  A question at the level `β` asks for a condition of
  `C_β` and a ground witness; its Skolem function picks, below a given condition of `M`, an answer
  and puts the answering condition and all objects of the witness into `M`.  The questions
  `kinds5` (listing nodes, raising heights, adding side items) give the structure of `h`; the
  witness questions of «证明的准备» are questions as well.
* `GoodSeq M α g`: a descending sequence of conditions of `C_α`, each in `M`, meeting every dense
  question of `M` at a level `≤ α` (with the answering witness in `M`).
* `h = Cond.seqInf g` is the layerwise union; `η = M ∩ ω₁`; `J ℓ = I ∪ D_{<ℓ}`;
  `hc ℓ = h^ℓ` keeps the nodes and stems in `J ℓ` and the side items whose parents and code lie in
  `J ℓ`.
* "`u ∈ H_α`" below `q` is `Real α q u`: every extension of `q` is compatible with `u`.
-/

namespace OCA

open Classical Cardinal

noncomputable section

namespace Sec5

/-! ## Restriction and splicing at a `WithTop` length -/

/-- Restriction to the layers below `β` (no restriction for `β = ⊤`). -/
def Cond.res (p : Cond) (β : WithTop Th) : Cond :=
  fun ξ => if (ξ : WithTop Th) < β then p ξ else LDatum.empty

/-- `q` below `β`, `p` from `β` on. -/
def Cond.spliceW (q p : Cond) (β : WithTop Th) : Cond :=
  fun ξ => if (ξ : WithTop Th) < β then q ξ else p ξ

theorem Cond.res_coe (p : Cond) (β : Th) : Cond.res p β = p.restrict β := by
  funext ξ
  simp only [Cond.res, Cond.restrict, WithTop.coe_lt_coe]

theorem Cond.res_top (p : Cond) : Cond.res p ⊤ = p := by
  funext ξ
  simp [Cond.res]

theorem Cond.res_res (p : Cond) (β γ : WithTop Th) :
    Cond.res (Cond.res p β) γ = Cond.res p (min β γ) := by
  funext ξ
  simp only [Cond.res, lt_min_iff]
  by_cases h1 : (ξ : WithTop Th) < β <;> by_cases h2 : (ξ : WithTop Th) < γ <;> simp [h1, h2]

theorem Cond.spliceW_coe (q p : Cond) (β : Th) : Cond.spliceW q p β = Cond.splice q p β := by
  funext ξ
  simp only [Cond.spliceW, Cond.splice, WithTop.coe_lt_coe]

/-! ## Objects -/

/-- The objects a countable model may contain. -/
inductive Obj : Type
  | lay : WithTop Th → Obj
  | node : Node → Obj
  | cond : Cond → Obj
  | word : Word → Obj
  | pcode : PCode → Obj
  | ccode : CCode → Obj
  | item : SideItem → Obj
  | om : Om1 → Obj
  | nset : Set Node → Obj
  | tab : Set (Cond × Word × PCode) → Obj
  | nat : ℕ → Obj

/-- A Skolem function: finitely many objects give a set of objects. -/
abbrev Sk : Type := List Obj → Set Obj

/-- A set if it is countable, otherwise `∅`. -/
def ctblPart (S : Set Obj) : Set Obj := if S.Countable then S else ∅

theorem ctblPart_countable (S : Set Obj) : (ctblPart S).Countable := by
  unfold ctblPart
  split_ifs with h
  · exact h
  · exact Set.countable_empty

theorem ctblPart_eq {S : Set Obj} (h : S.Countable) : ctblPart S = S := by
  unfold ctblPart
  rw [if_pos h]

/-! ### Objects of the syntax -/

/-- Objects of a `T` datum. -/
def _root_.OCA.TData.objs (x : TData) : Set Obj :=
  Obj.node '' x.parents ∪ {Obj.om x.height} ∪ Obj.item '' x.side ∪
    {o | ∃ t ζ y, x.stem t ζ = some y ∧ o = Obj.pcode y}

/-- Objects of an `R` datum. -/
def _root_.OCA.RData.objs (x : RData) : Set Obj := Obj.node '' x.nodes ∪ {Obj.om x.height}

/-- Objects of a condition: its layers and the objects of its data. -/
def condObjs (p : Cond) : Set Obj :=
  (fun ξ : Th => Obj.lay (ξ : WithTop Th)) '' p.supp ∪
    ⋃ ξ ∈ p.supp, (TData.objs (p ξ).t ∪ RData.objs (p ξ).r)

/-- The side items required by the closure of a side set under (1). -/
def dopItems (s : SideItem) : Set SideItem :=
  {s' | ∃ (e : Finset ℕ) (σ τ : FStem (s.d \ e)),
    s' = ⟨e, s.par, .dop s.F e σ.toStem τ.toStem⟩}

/-! ### Junk words and normalized items (see `OCA.Sec5.Clean`) -/

/-- The finite sets of the word sit at `R` nodes only. -/
def RShaped (w : Word) : Prop := ∀ r n, w.fin r n ≠ ∅ → r.IsRNode

/-- Remove the words that are not R-shaped from a point code. -/
def cleanP (y : PCode) : PCode := ⟨{e | e ∈ y.entries ∧ RShaped e.2.2}⟩

/-- Remove the words that are not R-shaped from a color code. -/
def cleanC : CCode → CCode
  | .tree d T => .tree d {e | e ∈ T ∧ RShaped e.2}
  | .dop F e σ τ => .dop (cleanC F) e σ τ
  | .sec F e y => .sec (cleanC F) e (fun i => cleanP (y i))

/-- The side item with its code cleaned. -/
def cleanItem (s : SideItem) : SideItem := ⟨s.d, s.par, cleanC s.F⟩

/-- The side item whose parents outside its coordinates repeat that of its least coordinate. -/
def normItem (s : SideItem) : SideItem :=
  ⟨s.d, fun i => if i ∈ s.d then s.par i else
    if h : s.d.Nonempty then s.par (s.d.min' h) else s.par i, s.F⟩

/-- Objects of a side item: parents, code, the items of (1). -/
def itemObjs (s : SideItem) : Set Obj :=
  Set.range (fun i => Obj.node (s.par i)) ∪ {Obj.ccode s.F} ∪ Obj.item '' dopItems s ∪
    {Obj.item (cleanItem s), Obj.item (normItem s)}

/-- Immediate subcodes of a color code. -/
def subObjs : CCode → Set Obj
  | .tree _ _ => ∅
  | .dop F _ _ _ => {Obj.ccode F}
  | .sec F _ y => insert (Obj.ccode F) (Set.range fun i => Obj.pcode (y i))

/-- Objects of a color code. -/
def ccodeObjs (F : CCode) : Set Obj := Obj.word '' F.words ∪ subObjs F

/-- Objects of a point code. -/
def pcodeObjs (y : PCode) : Set Obj := Obj.word '' y.words

/-- Objects of a word: its nodes and the slot numbers of its finite sets. -/
def wordObjs (w : Word) : Set Obj :=
  Obj.node '' w.supp ∪ {o | ∃ r n ζ, ζ ∈ w.fin r n ∧ o = Obj.om ζ}

/-! ### The basic Skolem functions -/

/-- Constants: `θ`, layer `0`, height `0`. -/
def skConst : Sk := fun _ =>
  {Obj.lay ⊤, Obj.lay (Th.zero : WithTop Th), Obj.om Om1.zero}

/-- The objects of a condition, a side item, a code, a word. -/
def skSyntax : Sk
  | [Obj.cond p] => ctblPart (condObjs p)
  | [Obj.item s] => ctblPart (itemObjs s)
  | [Obj.ccode F] => ctblPart (ccodeObjs F)
  | [Obj.pcode y] => ctblPart (pcodeObjs y)
  | [Obj.word w] => ctblPart (wordObjs w)
  | _ => ∅

/-- The layer, the parent and the predecessor set of a node; the smaller countable ordinals. -/
def skNode : Sk
  | [Obj.node n] => {Obj.lay (n.layer : WithTop Th), Obj.node n.par, Obj.nset (imageOf n)}
  | [Obj.om ζ] => ctblPart (Obj.om '' Set.Iic ζ)
  | _ => ∅

/-- Successor and predecessor layers. -/
def skLay : Sk
  | [Obj.lay ℓ] =>
      {o | ∃ ξ : Th, ℓ = (ξ : WithTop Th) ∧ o = Obj.lay (ξ.succ : WithTop Th)} ∪
        {o | ∃ ξ : Th, ℓ = (ξ.succ : WithTop Th) ∧ o = Obj.lay (ξ : WithTop Th)}
  | _ => ∅

theorem skLay_countable (ℓ : WithTop Th) : (skLay [Obj.lay ℓ]).Countable := by
  refine Set.Countable.union (Set.Subsingleton.countable ?_) (Set.Subsingleton.countable ?_)
  · rintro o ⟨ξ, hξ, rfl⟩ o' ⟨ξ', hξ', rfl⟩
    rw [WithTop.coe_eq_coe.1 (hξ.symm.trans hξ')]
  · rintro o ⟨ξ, hξ, rfl⟩ o' ⟨ξ', hξ', rfl⟩
    rw [Th.succ_injective (WithTop.coe_eq_coe.1 (hξ.symm.trans hξ'))]

/-- A layer below `ℓ` bounding the layers below `ℓ` of the nodes of a code, if there is one. -/
def skBound : Sk
  | [Obj.lay ℓ, Obj.ccode F] =>
      if h : ∃ ξ : Th, (ξ : WithTop Th) < ℓ ∧
          ∀ n ∈ F.nodes, (n.layer : WithTop Th) < ℓ → n.layer < ξ then
        {Obj.lay ((Classical.choose h : Th) : WithTop Th)}
      else ∅
  | _ => ∅

/-- Restriction and splicing of conditions. -/
def skCond : Sk
  | [Obj.cond p, Obj.lay β] => {Obj.cond (Cond.res p β)}
  | [Obj.cond q, Obj.cond p, Obj.lay β] => {Obj.cond (Cond.spliceW q p β)}
  | _ => ∅

/-- Node sets: `I ∩ D_{<γ}` and `I ∪ D_{<γ}`. -/
def skNSet : Sk
  | [Obj.nset I, Obj.lay γ] => {Obj.nset (I ∩ Dlt γ), Obj.nset (I ∪ Dlt γ)}
  | _ => ∅

/-- An `R` node of `I` with the same parent (and layer), if there is one ("旧兄弟"). -/
def skBro : Sk
  | [Obj.node r, Obj.nset I] =>
      if h : ∃ r' ∈ I, r'.IsRNode ∧ r'.par = r.par ∧ r'.layer = r.layer then
        {Obj.node (Classical.choose h)}
      else ∅
  | _ => ∅

/-- A side item with the parents of a given item and a given code. -/
def skItemMk : Sk
  | [Obj.item s, Obj.ccode W] => {Obj.item ⟨s.d, s.par, W⟩}
  | _ => ∅

/-- The basic Skolem functions. -/
def basicSk : List Sk :=
  [skConst, skSyntax, skNode, skLay, skBound, skCond, skNSet, skBro, skItemMk]

/-! ## Questions -/

/-- A question at the level `lev`: a ground witness `w : W` is answered by the conditions in
`good w` (normally the conditions of `C_lev` forcing that `w` is valid); `objs w` are the objects of
the witness that have to lie in the model. -/
structure Question : Type 1 where
  lev : WithTop Th
  W : Type
  objs : W → Set Obj
  good : W → Set Cond

namespace Question

variable (Q : Question)

/-- Below `q` there is an answer with countably many objects. -/
def Ans (q : Cond) : Prop :=
  ∃ q' : Cond, ∃ w : Q.W, Cle Q.lev q' q ∧ q' ∈ Q.good w ∧ (Q.objs w).Countable

/-- The question is dense in `C_lev`. -/
def Dense : Prop := ∀ q ∈ Cs Q.lev, Q.Ans q

/-- The chosen answering condition. -/
def pickC {q : Cond} (h : Q.Ans q) : Cond := Classical.choose h

/-- The chosen witness. -/
def pickW {q : Cond} (h : Q.Ans q) : Q.W := Classical.choose (Classical.choose_spec h)

theorem pick_spec {q : Cond} (h : Q.Ans q) :
    Cle Q.lev (Q.pickC h) q ∧ Q.pickC h ∈ Q.good (Q.pickW h) ∧ (Q.objs (Q.pickW h)).Countable :=
  Classical.choose_spec (Classical.choose_spec h)

end Question

/-- A family of questions with parameters from the model. -/
abbrev QFam : Type 1 := List Obj → Question

/-- The Skolem function of a family of questions: the level of the question, and below a given
condition (the head of the list) the chosen answer and the objects of its witness. -/
def QFam.sk (Q : QFam) : Sk := fun xs =>
  {Obj.lay (Q xs).lev} ∪
    match xs with
    | Obj.cond q :: ps =>
        {Obj.lay (Q ps).lev} ∪
          (if h : (Q ps).Ans q then
            insert (Obj.cond ((Q ps).pickC h)) ((Q ps).objs ((Q ps).pickW h))
          else ∅)
    | _ => ∅

theorem QFam.sk_countable (Q : QFam) (xs : List Obj) : (QFam.sk Q xs).Countable := by
  unfold QFam.sk
  refine (Set.countable_singleton _).union ?_
  split
  · refine (Set.countable_singleton _).union ?_
    split_ifs with h
    · exact ((Q _).pick_spec h).2.2.insert _
    · exact Set.countable_empty
  · exact Set.countable_empty

/-- All Skolem functions of a model for the question families `𝒬`. -/
def allSk (𝒬 : Set QFam) : Set Sk := {f | f ∈ basicSk} ∪ QFam.sk '' 𝒬

/-! ## The countable model -/

/-- A countable model: a countable set of objects closed under the Skolem functions. -/
structure CModel (𝒬 : Set QFam) where
  carrier : Set Obj
  countable : carrier.Countable
  closed : ∀ f ∈ allSk 𝒬, ∀ xs : List Obj, (∀ x ∈ xs, x ∈ carrier) → ctblPart (f xs) ⊆ carrier

namespace CModel

variable {𝒬 : Set QFam} (M : CModel 𝒬)

/-- `M ∩ θ` (layers). -/
def lay : Set Th := {ξ | Obj.lay (ξ : WithTop Th) ∈ M.carrier}

/-- Nodes of `M`. -/
def nod : Set Node := {n | Obj.node n ∈ M.carrier}

/-- Conditions of `M`. -/
def conds : Set Cond := {p | Obj.cond p ∈ M.carrier}

/-- Side items of `M`. -/
def items : Set SideItem := {s | Obj.item s ∈ M.carrier}

/-- Color codes of `M`. -/
def codes : Set CCode := {F | Obj.ccode F ∈ M.carrier}

/-- `M ∩ ω₁`. -/
def om : Set Om1 := {ζ | Obj.om ζ ∈ M.carrier}

theorem om_countable : M.om.Countable :=
  M.countable.preimage fun _ _ h => Obj.om.inj h

theorem om_compl_nonempty : M.omᶜ.Nonempty := by
  obtain ⟨k, hk⟩ := Om1.exists_gt M.om_countable
  exact ⟨k, fun hkM => lt_irrefl _ (hk k hkM)⟩

/-- `η = M ∩ ω₁` (the least countable ordinal not in `M`). -/
def η : Om1 := (wellFounded_lt (α := Om1)).min M.omᶜ M.om_compl_nonempty

end CModel

/-! ## Questions of §5 for the structure of `h` -/

/-- The height of a layer of a condition (the `T` height at `T` layers, else the `R` height). -/
def Cond.ht (p : Cond) (ξ : Th) : Om1 := if ξ.IsT then (p ξ).t.height else (p ξ).r.height

/-- The node `n` is listed by `p` at its layer. -/
def Cond.Lists (p : Cond) (n : Node) : Prop :=
  n ∈ (p n.layer).t.parents ∨ n ∈ (p n.layer).r.nodes

/-- Side items allowed at the `T` layer `γ` (§2.3). -/
def Allowed (γ : Th) (s : SideItem) : Prop :=
  s.d.Nonempty ∧ (∀ i, s.par i ∈ D γ) ∧ s.F.dim = s.d ∧ s.F.nodes ⊆ Dlt γ ∧
    s.F.Ctbl ∧ ∀ w ∈ s.F.words, w.Fin

/-- A question with a trivial witness. -/
def unitQ (lev : WithTop Th) (good : Set Cond) : Question :=
  ⟨lev, Unit, fun _ => ∅, fun _ => good⟩

/-- Listing a node at its layer. -/
def qList : QFam
  | [Obj.node n] => unitQ (n.layer.succ : WithTop Th) {p | Cond.Lists p n}
  | _ => unitQ ⊤ ∅

/-- Raising the height of a layer above `ζ`. -/
def qHeight : QFam
  | [Obj.lay ℓ, Obj.om ζ] =>
      WithTop.recTopCoe (unitQ ⊤ ∅) (fun ξ => unitQ (ξ.succ : WithTop Th) {p | ζ < Cond.ht p ξ}) ℓ
  | _ => unitQ ⊤ ∅

/-- Adding a side item at a `T` layer. -/
def qSide : QFam
  | [Obj.lay ℓ, Obj.item s] =>
      WithTop.recTopCoe (unitQ ⊤ ∅) (fun γ => unitQ (γ.succ : WithTop Th) {p | s ∈ (p γ).t.side}) ℓ
  | _ => unitQ ⊤ ∅

/-! ### The first kind of witness of «证明的准备» (see `OCA.Sec5.Witness`) -/

/-- The extra words: finite words with Cohen strings only, supported by the nodes of `F` outside
`J₀`. -/
def extraWords (F : CCode) (J₀ : Set Node) : Set Word :=
  {a | a.Fin ∧ a.supp ⊆ F.nodes \ J₀ ∧ ∀ r n, a.fin r n = ∅}

/-- A code fit for a side item over `J₀` on the coordinates `d`. -/
def CodeOK (W : CCode) (J₀ : Set Node) (d : Finset ℕ) : Prop :=
  W.nodes ⊆ J₀ ∧ W.dim = d ∧ W.Ctbl ∧ ∀ w ∈ W.words, w.Fin

/-- `(c, w) ⊩ φ` in `C_γ * S_γ` for a raw pair. -/
def ForcesP (γ : Th) (c : Cond) (w : Word) (φ : RO (PG (Layers.Hs γ) γ)) : Prop :=
  ∃ h : (c, w) ∈ PSet (Layers.Hs γ) (cliqueVal (Layers.Hs γ)) γ γ,
    (⟨(c, w), h⟩ : PG (Layers.Hs γ) γ) ⊩ φ

/-- `[x ∈ F]` for a tuple of point codes. -/
def memC (γ : Th) (F : CCode) (x : ℕ → PCode) : RO (PG (Layers.Hs γ) γ) :=
  (memF wordAtom F (fun i => codeBits (x i))).val

/-- `W` contains every `B`-tuple forced into `F` together with `a`. -/
def QuotValid (γ : Th) (J₀ : Set Node) (F : CCode) (a : Word) (W : CCode) (c : Cond) : Prop :=
  ∀ c', Cle γ c' c → ∀ b : Word, b.supp ⊆ J₀ → ∀ x : ℕ → PCode, (∀ i, (x i).nodes ⊆ J₀) →
    (c', b) ∈ PSet (Layers.Hs γ) (cliqueVal (Layers.Hs γ)) γ γ →
    ForcesP γ c' (b.merge a) (memC γ F x) → ForcesP γ c' b (memC γ W x)

/-- The question of the first kind of witness. -/
def quotQ (γ : Th) (J₀ : Set Node) (F : CCode) : Question where
  lev := γ
  W := Word → CCode
  objs W := (fun a => Obj.ccode (W a)) '' extraWords F J₀
  good W := {c | c ∈ Cs γ ∧ ∀ a ∈ extraWords F J₀, CodeOK (W a) J₀ F.dim ∧
    QuotValid γ J₀ F a (W a) c}

/-- The family of questions of the first kind. -/
def qQuot : QFam
  | [Obj.lay ℓ, Obj.nset J₀, Obj.ccode F] =>
      WithTop.recTopCoe (unitQ ⊤ ∅) (fun γ => quotQ γ J₀ F) ℓ
  | _ => unitQ ⊤ ∅

/-- The question of the second kind of witness (PROOF.md §5 「证明的准备」, for the `R` layers):
sets of words with truth values deciding, for every box, whether the code `cleanR F` meets it, in
`C_γ * S[J ∪ L]` (`OCA.Sec6.V2`). -/
def qAntiBody (γ : Th) (J : Set Node) (F : CCode) : Question where
  lev := (γ : WithTop Th)
  W := Stem → Set (Word × Bool)
  objs := fun _ => ∅
  good := fun 𝒬 => {q | Sec6.Good2 γ J (Sec6.cleanR F) →
    ∀ σ, Sec6.V2 γ (J ∪ Sec6.RK.nw J (Sec6.cleanR F)) (Sec6.cleanR F) σ (𝒬 σ) q}

/-- The family of questions of the second kind. -/
def qAntiS : QFam
  | [Obj.lay ℓ, Obj.nset J, Obj.ccode F] =>
      WithTop.recTopCoe (unitQ ⊤ ∅) (fun γ : Th => qAntiBody γ J F) ℓ
  | _ => unitQ ⊤ ∅

/-- The question of the third kind of witness: `J`-codes of the colors (9) of Lemma 4 for the
reference clique product of an `R` layer, for all roots with slots `≤ ζ` (`OCA.Sec6.GProp`). -/
def qGamBody (γ β : Th) (J I : Set Node) (F : CCode) (ζ : Om1) : Question where
  lev := (γ : WithTop Th)
  W := Sec4.KC → Sec4.Spec (Sec6.RK.freeN I J (Sec6.cleanR F)) → CCode
  objs := fun W => Obj.ccode '' {c | ∃ p j, Sec6.LowLe (Sec6.RK.freeN I J (Sec6.cleanR F)) ζ p ∧
    c = W p j}
  good := fun W => {q | ∀ h : Sec6.RK.Good γ β J I (Sec6.cleanR F), ∀ p,
    Sec6.LowLe (Sec6.RK.freeN I J (Sec6.cleanR F)) ζ p → ∀ j, Sec6.GProp h p j (W p j) q}

/-- The family of questions of the third kind. -/
def qGamS : QFam
  | [Obj.lay ℓ, Obj.lay ℓ', Obj.nset J, Obj.nset I, Obj.ccode F, Obj.om ζ] =>
      WithTop.recTopCoe (unitQ ⊤ ∅)
        (fun γ : Th => WithTop.recTopCoe (unitQ (γ : WithTop Th) ∅)
          (fun β : Th => qGamBody γ β J I F ζ) ℓ') ℓ
  | _ => unitQ ⊤ ∅

/-- The questions of §5 used for the structure of `h` (the witness questions of «证明的准备» are
added in `OCA.Sec5.Witness`). -/
def kindsH : Set QFam := {qList, qHeight, qSide}

/-- The witness questions of the second and third kinds (the `R` layers, §5.3–§5.5). -/
def kindsR : Set QFam := {qAntiS, qGamS}

/-- All question families of §5. -/
def kinds5 : Set QFam := kindsH ∪ kindsR ∪ {qQuot}

theorem kinds5_countable : kinds5.Countable := by
  simp [kinds5, kindsH, kindsR]

theorem qAntiS_mem_kinds5 : qAntiS ∈ kinds5 := Or.inl (Or.inr (Or.inl rfl))

theorem qGamS_mem_kinds5 : qGamS ∈ kinds5 := Or.inl (Or.inr (Or.inr rfl))

/-! ## Good sequences -/

/-- A descending sequence of conditions of `C_α` in `M` meeting every dense question of `M` at a
level `≤ α`, with the witness in `M`. -/
structure GoodSeq {𝒬 : Set QFam} (M : CModel 𝒬) (α : WithTop Th) (g : ℕ → Cond) : Prop where
  mem : ∀ i, g i ∈ Cs α
  inM : ∀ i, g i ∈ M.conds
  desc : ∀ i, Cle α (g (i + 1)) (g i)
  meets : ∀ Q ∈ 𝒬, ∀ ps : List Obj, (∀ x ∈ ps, x ∈ M.carrier) → (Q ps).lev ≤ α →
    (Q ps).Dense → ∃ i, ∃ w : (Q ps).W, (Q ps).objs w ⊆ M.carrier ∧
      Cond.res (g i) (Q ps).lev ∈ (Q ps).good w

/-! ## Closure under Skolem functions -/

theorem countable_lists {C : Set Obj} (hC : C.Countable) :
    {xs : List Obj | ∀ x ∈ xs, x ∈ C}.Countable := by
  haveI := hC.to_subtype
  refine (Set.countable_range (List.map (Subtype.val : C → Obj))).mono ?_
  intro xs hxs
  have hxs' : ∀ x ∈ xs, x ∈ C := hxs
  lift xs to List C using hxs' with ys
  exact ⟨ys, rfl⟩

/-- One closure step. -/
def closeStep (𝒮 : Set Sk) (C : Set Obj) : Set Obj :=
  C ∪ ⋃ f ∈ 𝒮, ⋃ xs ∈ {xs : List Obj | ∀ x ∈ xs, x ∈ C}, ctblPart (f xs)

theorem closeStep_countable {𝒮 : Set Sk} (h𝒮 : 𝒮.Countable) {C : Set Obj} (hC : C.Countable) :
    (closeStep 𝒮 C).Countable :=
  hC.union (h𝒮.biUnion fun _ _ => (countable_lists hC).biUnion fun _ _ => ctblPart_countable _)

/-- The closure of a countable set under countably many Skolem functions is countable. -/
theorem exists_closure (𝒮 : Set Sk) (h𝒮 : 𝒮.Countable) {P : Set Obj} (hP : P.Countable) :
    ∃ C : Set Obj, P ⊆ C ∧ C.Countable ∧
      ∀ f ∈ 𝒮, ∀ xs : List Obj, (∀ x ∈ xs, x ∈ C) → ctblPart (f xs) ⊆ C := by
  let ch : ℕ → Set Obj := fun n => (closeStep 𝒮)^[n] P
  have hsucc : ∀ n, ch (n + 1) = closeStep 𝒮 (ch n) := fun n =>
    Function.iterate_succ_apply' _ _ _
  have hctbl : ∀ n, (ch n).Countable := by
    intro n
    induction n with
    | zero => exact hP
    | succ n ih => rw [hsucc]; exact closeStep_countable h𝒮 ih
  have hmono : Monotone ch := monotone_nat_of_le_succ fun n => by
    rw [hsucc]; exact Set.subset_union_left
  refine ⟨⋃ n, ch n, Set.subset_iUnion ch 0, Set.countable_iUnion hctbl, ?_⟩
  intro f hf xs hxs
  have hfin : ∃ n, ∀ x ∈ xs, x ∈ ch n := by
    induction xs with
    | nil => exact ⟨0, fun x hx => by simp at hx⟩
    | cons a l ih =>
      obtain ⟨n, hn⟩ := ih fun x hx => hxs x (List.mem_cons_of_mem a hx)
      obtain ⟨m, hm⟩ := Set.mem_iUnion.1 (hxs a (by simp))
      refine ⟨max n m, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hmono (le_max_right n m) hm
      · exact hmono (le_max_left n m) (hn x hx)
  obtain ⟨n, hn⟩ := hfin
  intro o ho
  refine Set.mem_iUnion.2 ⟨n + 1, ?_⟩
  rw [hsucc]
  exact Or.inr (Set.mem_biUnion hf
    (Set.mem_biUnion (show xs ∈ {xs : List Obj | ∀ x ∈ xs, x ∈ ch n} from hn) ho))

theorem allSk_countable {𝒬 : Set QFam} (h𝒬 : 𝒬.Countable) : (allSk 𝒬).Countable :=
  (List.finite_toSet basicSk).countable.union (h𝒬.image _)

theorem mem_allSk_basic {𝒬 : Set QFam} {f : Sk} (hf : f ∈ basicSk) : f ∈ allSk 𝒬 := Or.inl hf

theorem mem_allSk_q {𝒬 : Set QFam} {Q : QFam} (hQ : Q ∈ 𝒬) : QFam.sk Q ∈ allSk 𝒬 :=
  Or.inr ⟨Q, hQ, rfl⟩

/-- Countable models exist around every countable set of objects. -/
theorem CModel.exists {𝒬 : Set QFam} (h𝒬 : 𝒬.Countable) {P : Set Obj} (hP : P.Countable) :
    ∃ M : CModel 𝒬, P ⊆ M.carrier := by
  obtain ⟨C, hPC, hC, hcl⟩ := exists_closure (allSk 𝒬) (allSk_countable h𝒬) hP
  exact ⟨⟨C, hC, hcl⟩, hPC⟩

namespace CModel

variable {𝒬 : Set QFam} (M : CModel 𝒬)

theorem mem_of_sk {f : Sk} (hf : f ∈ allSk 𝒬) {xs : List Obj} (hxs : ∀ x ∈ xs, x ∈ M.carrier)
    (hc : (f xs).Countable) {o : Obj} (ho : o ∈ f xs) : o ∈ M.carrier :=
  M.closed f hf xs hxs (by rw [ctblPart_eq hc]; exact ho)

theorem mem1 {a : Obj} (ha : a ∈ M.carrier) : ∀ x ∈ [a], x ∈ M.carrier := by
  intro x hx
  simp only [List.mem_singleton] at hx
  subst hx
  exact ha

theorem mem2 {a b : Obj} (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) :
    ∀ x ∈ [a, b], x ∈ M.carrier := by
  intro x hx
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> assumption

theorem mem3 {a b c : Obj} (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) (hc : c ∈ M.carrier) :
    ∀ x ∈ [a, b, c], x ∈ M.carrier := by
  intro x hx
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

theorem res_mem {p : Cond} (hp : p ∈ M.conds) {β : WithTop Th} (hβ : Obj.lay β ∈ M.carrier) :
    Cond.res p β ∈ M.conds :=
  M.mem_of_sk (f := skCond) (mem_allSk_basic (by simp [basicSk])) (xs := [Obj.cond p, Obj.lay β])
    (M.mem2 hp hβ) (by simp [skCond]) (by simp [skCond])

theorem spliceW_mem {q p : Cond} (hq : q ∈ M.conds) (hp : p ∈ M.conds) {β : WithTop Th}
    (hβ : Obj.lay β ∈ M.carrier) : Cond.spliceW q p β ∈ M.conds :=
  M.mem_of_sk (f := skCond) (mem_allSk_basic (by simp [basicSk]))
    (xs := [Obj.cond q, Obj.cond p, Obj.lay β])
    (M.mem3 hq hp hβ) (by simp [skCond]) (by simp [skCond])

theorem lev_mem {Q : QFam} (hQ : Q ∈ 𝒬) {ps : List Obj} (hps : ∀ x ∈ ps, x ∈ M.carrier) :
    Obj.lay (Q ps).lev ∈ M.carrier :=
  M.mem_of_sk (mem_allSk_q hQ) hps (QFam.sk_countable Q ps) (Or.inl rfl)

theorem pick_mem {Q : QFam} (hQ : Q ∈ 𝒬) {ps : List Obj} (hps : ∀ x ∈ ps, x ∈ M.carrier)
    {q : Cond} (hq : q ∈ M.conds) (h : (Q ps).Ans q) :
    (Q ps).pickC h ∈ M.conds ∧ (Q ps).objs ((Q ps).pickW h) ⊆ M.carrier := by
  have hxs : ∀ x ∈ Obj.cond q :: ps, x ∈ M.carrier := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hq
    · exact hps x hx
  have hmem : insert (Obj.cond ((Q ps).pickC h)) ((Q ps).objs ((Q ps).pickW h)) ⊆
      QFam.sk Q (Obj.cond q :: ps) := by
    intro o ho
    show o ∈ {Obj.lay (Q (Obj.cond q :: ps)).lev} ∪ ({Obj.lay (Q ps).lev} ∪
      (if h' : (Q ps).Ans q then insert (Obj.cond ((Q ps).pickC h'))
        ((Q ps).objs ((Q ps).pickW h')) else ∅))
    rw [dif_pos h]
    exact Or.inr (Or.inr ho)
  have hc := QFam.sk_countable Q (Obj.cond q :: ps)
  exact ⟨M.mem_of_sk (mem_allSk_q hQ) hxs hc (hmem (Set.mem_insert _ _)),
    fun o ho => M.mem_of_sk (mem_allSk_q hQ) hxs hc (hmem (Set.mem_insert_of_mem _ ho))⟩

theorem om_down {ζ ζ' : Om1} (hζ : ζ ∈ M.om) (h : ζ' ≤ ζ) : ζ' ∈ M.om := by
  have hc : (Obj.om '' Set.Iic ζ).Countable := by
    rw [← Set.Iio_insert]
    exact ((Om1.countable_Iio ζ).insert ζ).image _
  refine M.mem_of_sk (f := skNode) (mem_allSk_basic (by simp [basicSk])) (xs := [Obj.om ζ])
    (M.mem1 hζ) (by simp only [skNode]; exact ctblPart_countable _) ?_
  simp only [skNode, ctblPart_eq hc]
  exact ⟨ζ', h, rfl⟩

theorem eta_not_mem : M.η ∉ M.om :=
  (wellFounded_lt (α := Om1)).min_mem M.omᶜ M.om_compl_nonempty

theorem om_eq : M.om = Set.Iio M.η := by
  ext ζ
  constructor
  · intro hζ
    by_contra h
    exact M.eta_not_mem (M.om_down hζ (not_lt.1 h))
  · intro hζ
    by_contra h
    exact absurd hζ (not_lt.2 ((wellFounded_lt (α := Om1)).min_le h))

end CModel

/-! ## Basic facts on `C_α` -/

theorem cle_refl {α : WithTop Th} {p : Cond} (hp : p ∈ Cs α) : Cle α p p := ⟨hp, hp, le_rfl⟩

theorem cle_trans {α : WithTop Th} {a b c : Cond} (h1 : Cle α a b) (h2 : Cle α b c) :
    Cle α a c :=
  ⟨h1.1, h2.2.1, le_trans h1.2.2 h2.2.2⟩

/-- Restriction maps `C_α` into `C_β`. -/
theorem restrict_mem_Cs {α : WithTop Th} {β : Th} {p : Cond} (hp : p ∈ Cs α)
    (hβ : (β : WithTop Th) ≤ α) : p.restrict β ∈ Cs β := by
  refine ⟨Layers.Cond.restrict_small hp.1 β, fun η hη => Layers.restrict_not_lt
    (fun h => hη (Th.coe_lt_coe.2 h)), fun η hη => ?_⟩
  have hηβ : η < β := Th.coe_lt_coe.1 hη
  rw [Layers.restrict_restrict hηβ.le, Layers.restrict_lt hηβ]
  exact hp.2.2 η (lt_of_lt_of_le hη hβ)

theorem rle_restrict {α : WithTop Th} {β : Th} {p q : Cond} (hβ : (β : WithTop Th) ≤ α)
    (h : Rle spec α p q) : Rle spec β (p.restrict β) (q.restrict β) := by
  intro η hη
  have hηβ : η < β := Th.coe_lt_coe.1 hη
  rw [Layers.restrict_restrict hηβ.le, Layers.restrict_lt hηβ, Layers.restrict_lt hηβ]
  exact h η (lt_of_lt_of_le hη hβ)

/-- Restriction is monotone. -/
theorem cle_restrict {α : WithTop Th} {β : Th} {p q : Cond} (hβ : (β : WithTop Th) ≤ α)
    (h : Cle α p q) : Cle β (p.restrict β) (q.restrict β) := by
  refine ⟨restrict_mem_Cs h.1 hβ, restrict_mem_Cs h.2.1 hβ, ?_⟩
  exact Relation.ReflTransGen.lift
    (fun a : C α => (⟨a.val.restrict β, restrict_mem_Cs a.mem hβ⟩ : C β))
    (fun a b hab => rle_restrict hβ hab) _ _ h.2.2

/-! ## Restriction and splicing in `C_α` -/

theorem Cs_res {α β : WithTop Th} {p : Cond} (hp : p ∈ Cs α) (hβ : β ≤ α) :
    Cond.res p β ∈ Cs β := by
  cases β with
  | top =>
    rw [top_le_iff] at hβ
    subst hβ
    rw [Cond.res_top]
    exact hp
  | coe b =>
    rw [Cond.res_coe]
    exact restrict_mem_Cs hp hβ

theorem Cle_res {α β : WithTop Th} {p q : Cond} (h : Cle α p q) (hβ : β ≤ α) :
    Cle β (Cond.res p β) (Cond.res q β) := by
  cases β with
  | top =>
    rw [top_le_iff] at hβ
    subst hβ
    rw [Cond.res_top, Cond.res_top]
    exact h
  | coe b =>
    rw [Cond.res_coe, Cond.res_coe]
    exact cle_restrict hβ h

theorem res_eq_self {β : WithTop Th} {q : Cond} (hq : q ∈ Cs β) : Cond.res q β = q := by
  funext ξ
  simp only [Cond.res]
  split_ifs with h
  · rfl
  · exact (hq.2.1 ξ h).symm

theorem res_spliceW {β : WithTop Th} {q p : Cond} (hq : q ∈ Cs β) :
    Cond.res (Cond.spliceW q p β) β = q := by
  funext ξ
  simp only [Cond.res, Cond.spliceW]
  split_ifs with h
  · rfl
  · exact (hq.2.1 ξ h).symm

theorem agree_Hs (b : Th) : Agree (Layers.Hs b) spec (b : WithTop Th) := fun η hη =>
  Layers.Hs_of_lt (Th.coe_lt_coe.1 hη)

/-- Prefix replacement at a `WithTop` length. -/
theorem Cle_spliceW {α β : WithTop Th} {p q : Cond} (hp : p ∈ Cs α) (hβ : β ≤ α)
    (hq : Cle β q (Cond.res p β)) : Cle α (Cond.spliceW q p β) p := by
  cases β with
  | top =>
    rw [top_le_iff] at hβ
    subst hβ
    have : Cond.spliceW q p ⊤ = q := by
      funext ξ; simp [Cond.spliceW]
    rw [this]
    rwa [Cond.res_top] at hq
  | coe b =>
    rcases eq_or_lt_of_le hβ with heq | hlt
    · subst heq
      have hq' : q ∈ Cs (b : WithTop Th) := hq.1
      have h1 : Cond.spliceW q p b = q := by
        funext ξ
        simp only [Cond.spliceW]
        split_ifs with h
        · rfl
        · rw [hq'.2.1 ξ h, hp.2.1 ξ h]
      rw [h1]
      rwa [res_eq_self hp] at hq
    · rw [Cond.spliceW_coe]
      rw [Cond.res_coe] at hq
      have hqH : q ∈ Cset (Layers.Hs b) b := (mem_Cset_congr (agree_Hs b)).2 hq.1
      have hle := (CLe_congr (agree_Hs b) q (p.restrict b)).2 hq
      obtain ⟨hq0, hr0, hle0⟩ := hle
      exact (Layers.splice_mem_le hlt hp hq0 hle0).2

/-! ## Good sequences exist -/

/-- One step of the construction of a good sequence: answer the question `Q` below `p`. -/
def stepQ (α : WithTop Th) (Q : Question) (p : Cond) : Cond :=
  if h : Q.lev ≤ α ∧ Q.Ans (Cond.res p Q.lev) then Cond.spliceW (Q.pickC h.2) p Q.lev else p

theorem stepQ_spec {𝒬 : Set QFam} (M : CModel 𝒬) {α : WithTop Th} {F : QFam} (hF : F ∈ 𝒬)
    {ps : List Obj} (hps : ∀ x ∈ ps, x ∈ M.carrier) {p : Cond} (hp : p ∈ Cs α)
    (hpM : p ∈ M.conds) :
    Cle α (stepQ α (F ps) p) p ∧ stepQ α (F ps) p ∈ M.conds ∧
      ((F ps).lev ≤ α → (F ps).Dense → ∃ w : (F ps).W, (F ps).objs w ⊆ M.carrier ∧
        Cond.res (stepQ α (F ps) p) (F ps).lev ∈ (F ps).good w) := by
  have hlev := M.lev_mem hF hps
  by_cases h : (F ps).lev ≤ α ∧ (F ps).Ans (Cond.res p (F ps).lev)
  · have hs : stepQ α (F ps) p = Cond.spliceW ((F ps).pickC h.2) p (F ps).lev := dif_pos h
    have hspec := (F ps).pick_spec h.2
    have hpick := M.pick_mem hF hps (M.res_mem hpM hlev) h.2
    rw [hs]
    refine ⟨Cle_spliceW hp h.1 hspec.1, M.spliceW_mem hpick.1 hpM hlev, fun _ _ =>
      ⟨(F ps).pickW h.2, hpick.2, ?_⟩⟩
    rw [res_spliceW hspec.1.1]
    exact hspec.2.1
  · have hs : stepQ α (F ps) p = p := dif_neg h
    rw [hs]
    refine ⟨cle_refl hp, hpM, fun hl hd => ?_⟩
    exact absurd ⟨hl, hd _ (Cs_res hp hl)⟩ h

/-- Good sequences exist, starting from any condition of `M`. -/
theorem GoodSeq.exists {𝒬 : Set QFam} (M : CModel 𝒬) (h𝒬 : 𝒬.Countable) {α : WithTop Th}
    (hα : Obj.lay α ∈ M.carrier) {q₀ : Cond} (hq₀ : q₀ ∈ Cs α) (hq₀M : q₀ ∈ M.conds) :
    ∃ g, GoodSeq M α g ∧ g 0 = q₀ := by
  let T : Set (QFam × List Obj) := {x | x.1 ∈ 𝒬 ∧ ∀ o ∈ x.2, o ∈ M.carrier}
  have hT : T.Countable :=
    (h𝒬.prod (countable_lists M.countable)).mono fun x hx => Set.mem_prod.2 ⟨hx.1, hx.2⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ → Option (QFam × List Obj),
      (∀ n x, e n = some x → x ∈ T) ∧ ∀ x ∈ T, ∃ n, e n = some x := by
    rcases T.eq_empty_or_nonempty with h | h
    · exact ⟨fun _ => none, fun _ _ h' => by simp at h', fun x hx => by rw [h] at hx; exact hx.elim⟩
    · obtain ⟨f, hf⟩ := hT.exists_eq_range h
      refine ⟨fun n => some (f n), fun n x hx => ?_, fun x hx => ?_⟩
      · simp only [Option.some.injEq] at hx
        rw [hf, ← hx]
        exact ⟨n, rfl⟩
      · rw [hf] at hx
        obtain ⟨n, rfl⟩ := hx
        exact ⟨n, rfl⟩
  let stepO : Option (QFam × List Obj) → Cond → Cond := fun x p =>
    match x with
    | some x => stepQ α (x.1 x.2) p
    | none => p
  let g : ℕ → Cond := fun n => Nat.rec q₀ (fun k p => stepO (e k) p) n
  have hg0 : g 0 = q₀ := rfl
  have hgs : ∀ n, g (n + 1) = stepO (e n) (g n) := fun _ => rfl
  have key : ∀ n, g n ∈ Cs α ∧ g n ∈ M.conds ∧ Cle α (g (n + 1)) (g n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨hq₀, hq₀M, ?_⟩
      rw [hgs, hg0]
      rcases hx : e 0 with _ | x
      · exact cle_refl hq₀
      · exact (stepQ_spec M (he.1 0 x hx).1 (he.1 0 x hx).2 hq₀ hq₀M).1
    | succ n ih =>
      have h1 : g (n + 1) ∈ Cs α := ih.2.2.1
      have h2 : g (n + 1) ∈ M.conds := by
        rw [hgs]
        rcases hx : e n with _ | x
        · exact ih.2.1
        · exact (stepQ_spec M (he.1 n x hx).1 (he.1 n x hx).2 ih.1 ih.2.1).2.1
      refine ⟨h1, h2, ?_⟩
      rw [hgs (n + 1)]
      rcases hx : e (n + 1) with _ | x
      · exact cle_refl h1
      · exact (stepQ_spec M (he.1 _ x hx).1 (he.1 _ x hx).2 h1 h2).1
  refine ⟨g, ⟨fun i => (key i).1, fun i => (key i).2.1, fun i => (key i).2.2, ?_⟩, hg0⟩
  intro F hF ps hps hlev hd
  obtain ⟨n, hn⟩ := he.2 (F, ps) ⟨hF, hps⟩
  obtain ⟨w, hw, hgood⟩ := (stepQ_spec M hF hps (key n).1 (key n).2.1).2.2 hlev hd
  refine ⟨n + 1, w, hw, ?_⟩
  rw [hgs, hn]
  exact hgood

/-! ## The layerwise union of a descending sequence -/

/-- The supremum of countably many countable ordinals. -/
def omSup (f : ℕ → Om1) : Om1 :=
  (wellFounded_lt (α := Om1)).min {b | ∀ i, f i ≤ b} (by
    obtain ⟨k, hk⟩ := Om1.exists_gt (Set.countable_range f)
    exact ⟨k, fun i => (hk _ ⟨i, rfl⟩).le⟩)

/-- Layerwise union of `T` data. -/
def _root_.OCA.TData.seqInf (x : ℕ → TData) : TData where
  parents := ⋃ i, (x i).parents
  height := omSup fun i => (x i).height
  stem t ζ := if h : ∃ i, (x i).stem t ζ ≠ none then (x (Nat.find h)).stem t ζ else none
  side := ⋃ i, (x i).side

/-- Layerwise union of `R` data. -/
def _root_.OCA.RData.seqInf (x : ℕ → RData) : RData where
  nodes := ⋃ i, (x i).nodes
  height := omSup fun i => (x i).height
  str r ζ := if ∃ i, (x i).str r ζ = true then true else false

/-- The layerwise union of a sequence of conditions (§2.5). -/
def Cond.seqInf (g : ℕ → Cond) : Cond := fun ξ =>
  if ∀ i, g i ξ = LDatum.empty then LDatum.empty
  else ⟨TData.seqInf fun i => (g i ξ).t, RData.seqInf fun i => (g i ξ).r⟩

/-! ## Cuts -/

/-- A side item whose parents and code lie in `J`. -/
def _root_.OCA.SideItem.In (J : Set Node) (s : SideItem) : Prop := (∀ i, s.par i ∈ J) ∧ s.F.nodes ⊆ J

/-- Keep the nodes in `J` of a `T` datum. -/
def _root_.OCA.TData.cut (J : Set Node) (x : TData) : TData :=
  ⟨x.parents ∩ J, x.height, fun t ζ => if t ∈ J then x.stem t ζ else none,
    {s | s ∈ x.side ∧ s.In J}⟩

/-- Keep the nodes in `J` of an `R` datum. -/
def _root_.OCA.RData.cut (J : Set Node) (x : RData) : RData :=
  ⟨x.nodes ∩ J, x.height, fun r ζ => if r ∈ J then x.str r ζ else false⟩

/-- Keep the nodes in `J` of a condition; the heights are unchanged. -/
def Cond.cut (p : Cond) (J : Set Node) : Cond := fun ξ =>
  if p ξ = LDatum.empty then LDatum.empty else ⟨(p ξ).t.cut J, (p ξ).r.cut J⟩

/-! ## Realization -/

/-- "`u ∈ H_α`" below `q`: every extension of `q` in `C_α` is compatible with `u`. -/
def Real (α : WithTop Th) (q u : Cond) : Prop :=
  ∀ q', Cle α q' q → ∃ r, Cle α r q' ∧ Cle α r u

/-- `p ⊩_{C_α} φ` for a raw condition. -/
def ForcesC (α : WithTop Th) (p : Cond) (φ : RO (C α)) : Prop :=
  ∃ hp : p ∈ Cs α, (⟨p, hp⟩ : C α) ⊩ φ

/-- `⟦u ∈ Ḣ_α⟧`. -/
def memH (α : WithTop Th) (u : Cond) : RO (C α) := RO.reg {q | Cle α q.val u}

/-- `⟦ζ ∈ A_r⟧` in `C_α` (`A_r` is the generic string of the `R` node `r`). -/
def AName (α : WithTop Th) (r : Node) : Om1 → RO (C α) := fun ζ =>
  RO.reg {q | r ∈ (q.val r.layer).r.nodes ∧ ζ < (q.val r.layer).r.height ∧
    (q.val r.layer).r.str r ζ = true}

/-! ### Permutations -/

/-- `π` fixes `J` pointwise. -/
def Fixes (π : NodeEquiv) (J : Set Node) : Prop := ∀ n ∈ J, π.toEquiv n = n

/-- `π` and `σ` agree on `J`. -/
def AgreeOn (π σ : NodeEquiv) (J : Set Node) : Prop := ∀ n ∈ J, π.toEquiv n = σ.toEquiv n

/-! ## `D_{<α}` is downward closed -/

theorem DownClosed.inter {A B : Set Node} (hA : DownClosed A) (hB : DownClosed B) :
    DownClosed (A ∩ B) := fun n hn => Set.subset_inter (hA n hn.1) (hB n hn.2)

theorem DownClosed.union {A B : Set Node} (hA : DownClosed A) (hB : DownClosed B) :
    DownClosed (A ∪ B) := by
  intro n hn
  rcases hn with hn | hn
  · exact (hA n hn).trans Set.subset_union_left
  · exact (hB n hn).trans Set.subset_union_right

theorem Dlt_mono {α β : WithTop Th} (h : α ≤ β) : Dlt α ⊆ Dlt β := by
  rintro n ⟨η, hη, hn⟩
  exact ⟨η, lt_of_lt_of_le hη h, hn⟩

theorem typeImage_subset_of_T {ξ : Th} {j i : Dl} (hn : Node.parent ξ j i ∈ D ξ) :
    typeImage j ⊆ Dlt ξ := by
  have hn' : Node.parent ξ j i ∈ layerNodes (Layers.Hs ξ) ξ := by
    rw [← Layers.spec_nodes]; exact hn
  unfold layerNodes at hn'
  split_ifs at hn' with h0 hT hR
  · obtain ⟨i', h'⟩ := hn'
    cases h'
  · obtain ⟨j', i', τ, h', hj, hinc⟩ := hn'
    cases h'
    have : typeImage j = Set.range τ.e := by
      unfold typeImage; rw [hj]
    rw [this, ← Layers.nodesBelow_Hs]
    exact hinc.2.2.1
  · obtain ⟨γ, j', i', k, h', -⟩ := hn'
    cases h'
  · exact hn'.elim

theorem pred_subset_Dlt {ξ : Th} {n : Node} (hn : n ∈ D ξ) : n.pred ⊆ Dlt ξ := by
  have hn' : n ∈ layerNodes (Layers.Hs ξ) ξ := by
    rw [← Layers.spec_nodes]; exact hn
  unfold layerNodes at hn'
  split_ifs at hn' with h0 hT hR
  · obtain ⟨i, rfl⟩ := hn'
    simp [Node.pred]
  · obtain ⟨j, i, τ, rfl, -, -⟩ := hn'
    exact typeImage_subset_of_T hn
  · obtain ⟨γ, j, i, k, rfl, -, hγξ, hpar⟩ := hn'
    have hlt : γ < ξ := by rw [← hγξ]; exact Th.lt_succ γ
    rw [Layers.Hs_of_lt hlt] at hpar
    have hpD : Node.parent γ j i ∈ Dlt ξ := ⟨γ, Th.coe_lt_coe.2 hlt, hpar⟩
    intro m hm
    simp only [Node.pred, Set.mem_insert_iff] at hm
    rcases hm with rfl | hm
    · exact hpD
    · exact Dlt_mono (Th.coe_le_coe.2 hlt.le) (typeImage_subset_of_T hpar hm)
  · exact hn'.elim

theorem Dlt_downClosed (α : WithTop Th) : DownClosed (Dlt α) := by
  rintro n ⟨η, hη, hn⟩
  exact (pred_subset_Dlt hn).trans (Dlt_mono hη.le)

/-! ## Legal data and cuts -/

/-- Our layerwise union is the greatest lower bound `Cond.glb` of `OCA.Construction.Order`. -/
theorem seqInf_eq_glb (g : ℕ → Cond) : Cond.seqInf g = Cond.glb g := by
  funext ξ
  rw [Cond.glb_apply]
  unfold Cond.seqInf
  split_ifs with h
  · have : (fun n => g n ξ) = fun _ => LDatum.empty := funext h
    rw [this, LDatum.iUnion_empty]
  · show LDatum.mk _ _ = LDatum.mk _ _
    congr 1
    refine RData.ext' rfl rfl fun r ζ => ?_
    simp only [RData.seqInf, RData.iUnion]
    split_ifs with h' <;> simp [h']

/-- The layerwise union of a descending sequence is a lower bound (§2.5). -/
theorem seqInf_cle {α : WithTop Th} {g : ℕ → Cond} (hg : ∀ i, g i ∈ Cs α)
    (hd : ∀ i, Cle α (g (i + 1)) (g i)) :
    Cond.seqInf g ∈ Cs α ∧ ∀ i, Cle α (Cond.seqInf g) (g i) := by
  rw [seqInf_eq_glb]
  exact glb_cle hd

theorem layer_of_mem_D {η : Th} {n : Node} (h : n ∈ D η) : n.layer = η := by
  have h' : n ∈ layerNodes (Layers.Hs η) η := by rw [← Layers.spec_nodes]; exact h
  exact mem_layerNodes_layer h'

theorem D_subset_Dlt_succ (ξ : Th) : D ξ ⊆ Dlt (ξ.succ : WithTop Th) := fun n hn =>
  ⟨ξ, Th.coe_lt_coe.2 (Th.lt_succ ξ), hn⟩

/-- The nodes written at the layer `ξ < α` of a condition of `C_α`. -/
theorem datum_facts {α : WithTop Th} {p : Cond} (hp : p ∈ Cs α) {ξ : Th}
    (hξ : (ξ : WithTop Th) < α) :
    ((p ξ).t.parents ⊆ D ξ ∧ (∀ t ζ, (p ξ).t.stem t ζ ≠ none → t ∈ (p ξ).t.parents) ∧
      (∀ s ∈ (p ξ).t.side, (∀ i, s.par i ∈ (p ξ).t.parents) ∧ s.F.nodes ⊆ Dlt ξ)) ∧
    ((p ξ).r.nodes ⊆ D ξ ∧ ∀ r ζ, (p ξ).r.str r ζ = true → r ∈ (p ξ).r.nodes) := by
  have hl := hp.2.2 ξ hξ
  by_cases hT : ξ.IsT
  · have hf := Layers.tLegalFacts hT hl
    have hr : (p ξ).r = RData.empty := by
      rw [Layers.spec_legal_T hT] at hl
      exact hl.2.1
    refine ⟨⟨hf.parents, fun t ζ h => (hf.small.2.2.1 t ζ h).1, fun s hs =>
      ⟨(hf.side s hs).2.1, (hf.side s hs).2.2.2.1⟩⟩, ?_, ?_⟩
    · rw [hr]; intro n hn; simp [RData.empty] at hn
    · rw [hr]; intro r ζ h; simp [RData.empty] at h
  by_cases hR : ξ.IsR
  · rw [Layers.spec_legal_R hR] at hl
    obtain ⟨-, ht, hsm, hnodes⟩ := hl
    rw [ht]
    refine ⟨⟨fun n hn => by simp [TData.empty] at hn, fun t ζ h => by simp [TData.empty] at h,
      fun s hs => by simp [TData.empty] at hs⟩, hnodes, fun r ζ h => (hsm.2 r ζ h).1⟩
  · rw [Layers.spec_legal, if_neg hT, if_neg hR] at hl
    obtain ⟨-, he⟩ := hl
    rw [he]
    refine ⟨⟨fun n hn => by simp [LDatum.empty, TData.empty] at hn,
      fun t ζ h => by simp [LDatum.empty, TData.empty] at h,
      fun s hs => by simp [LDatum.empty, TData.empty] at hs⟩,
      fun n hn => by simp [LDatum.empty, RData.empty] at hn,
      fun r ζ h => by simp [LDatum.empty, RData.empty] at h⟩

/-- Cutting the datum at the layer `ξ` only depends on `J ∩ D_{≤ξ}`. -/
theorem datum_cut_congr {α : WithTop Th} {p : Cond} (hp : p ∈ Cs α) {ξ : Th}
    (hξ : (ξ : WithTop Th) < α) {J J' : Set Node}
    (hJ : ∀ n ∈ Dlt (ξ.succ : WithTop Th), n ∈ J ↔ n ∈ J') :
    (p ξ).t.cut J = (p ξ).t.cut J' ∧ (p ξ).r.cut J = (p ξ).r.cut J' := by
  obtain ⟨⟨hpar, hstem, hside⟩, hnodes, hstr⟩ := datum_facts hp hξ
  have hD : ∀ n ∈ D ξ, n ∈ J ↔ n ∈ J' := fun n hn => hJ n (D_subset_Dlt_succ ξ hn)
  have hDlt : ∀ n ∈ Dlt (ξ : WithTop Th), n ∈ J ↔ n ∈ J' := fun n hn =>
    hJ n (Dlt_mono (Th.coe_le_coe.2 (Th.lt_succ ξ).le) hn)
  refine ⟨TData.ext' ?_ rfl ?_ ?_, RData.ext' ?_ rfl ?_⟩
  · ext n
    simp only [TData.cut, Set.mem_inter_iff]
    exact ⟨fun h => ⟨h.1, (hD n (hpar h.1)).1 h.2⟩, fun h => ⟨h.1, (hD n (hpar h.1)).2 h.2⟩⟩
  · intro t ζ
    simp only [TData.cut]
    by_cases hs : (p ξ).t.stem t ζ = none
    · simp [hs]
    · have := hD t (hpar (hstem t ζ hs))
      by_cases ht : t ∈ J
      · rw [if_pos ht, if_pos (this.1 ht)]
      · rw [if_neg ht, if_neg (fun h => ht (this.2 h))]
  · ext s
    simp only [TData.cut, Set.mem_setOf_eq, SideItem.In]
    constructor
    · rintro ⟨hs, h1, h2⟩
      exact ⟨hs, fun i => (hD _ (hpar ((hside s hs).1 i))).1 (h1 i),
        fun n hn => (hDlt n ((hside s hs).2 hn)).1 (h2 hn)⟩
    · rintro ⟨hs, h1, h2⟩
      exact ⟨hs, fun i => (hD _ (hpar ((hside s hs).1 i))).2 (h1 i),
        fun n hn => (hDlt n ((hside s hs).2 hn)).2 (h2 hn)⟩
  · ext n
    simp only [RData.cut, Set.mem_inter_iff]
    exact ⟨fun h => ⟨h.1, (hD n (hnodes h.1)).1 h.2⟩, fun h => ⟨h.1, (hD n (hnodes h.1)).2 h.2⟩⟩
  · intro r ζ
    simp only [RData.cut]
    by_cases hs : (p ξ).r.str r ζ = true
    · have := hD r (hnodes (hstr r ζ hs))
      by_cases hr : r ∈ J
      · rw [if_pos hr, if_pos (this.1 hr)]
      · rw [if_neg hr, if_neg (fun h => hr (this.2 h))]
    · have hf : (p ξ).r.str r ζ = false := by simpa using hs
      split_ifs <;> simp [hf]

theorem TData.cut_univ (x : TData) : x.cut Set.univ = x :=
  TData.ext' (Set.inter_univ _) rfl (fun t ζ => by simp [TData.cut])
    (by ext s; simp [TData.cut, SideItem.In])

theorem RData.cut_univ (x : RData) : x.cut Set.univ = x :=
  RData.ext' (Set.inter_univ _) rfl (fun r ζ => by simp [RData.cut])

/-- Cutting a condition of `C_α` below `β ≤ α` only depends on `J ∩ D_{<β}`. -/
theorem cut_res_congr {α β : WithTop Th} {p : Cond} (hp : p ∈ Cs α) (hβ : β ≤ α)
    {J J' : Set Node} (hJ : ∀ n ∈ Dlt β, n ∈ J ↔ n ∈ J') :
    Cond.res (Cond.cut p J) β = Cond.res (Cond.cut p J') β := by
  funext ξ
  simp only [Cond.res, Cond.cut]
  split_ifs with h1 h2
  · rfl
  · have hc := datum_cut_congr hp (lt_of_lt_of_le h1 hβ) (J := J) (J' := J') fun n hn =>
      hJ n (Dlt_mono (Th.succ_le_of_coe_lt h1) hn)
    rw [hc.1, hc.2]
  · rfl

/-- A cut containing `D_{<α}` does not change a condition of `C_α`. -/
theorem cut_eq_self {α : WithTop Th} {p : Cond} (hp : p ∈ Cs α) {J : Set Node}
    (hJ : Dlt α ⊆ J) : Cond.cut p J = p := by
  funext ξ
  simp only [Cond.cut]
  split_ifs with h
  · exact h.symm
  · have hξ : (ξ : WithTop Th) < α := by
      by_contra h'
      exact h (hp.2.1 ξ h')
    have hc := datum_cut_congr hp hξ (J := J) (J' := Set.univ) fun n hn =>
      ⟨fun _ => trivial, fun _ => hJ (Dlt_mono (Th.succ_le_of_coe_lt hξ) hn)⟩
    rw [hc.1, hc.2, TData.cut_univ, RData.cut_univ]

theorem cut_res_comm (p : Cond) (J : Set Node) (β : WithTop Th) :
    Cond.cut (Cond.res p β) J = Cond.res (Cond.cut p J) β := by
  funext ξ
  by_cases h : (ξ : WithTop Th) < β
  · simp only [Cond.res, Cond.cut, if_pos h]
  · simp only [Cond.res, Cond.cut, if_neg h, if_true]

/-! ## Objects of small conditions -/

theorem _root_.OCA.TData.objs_countable {x : TData} (hx : x.Small) : x.objs.Countable := by
  refine (((hx.1.image _).union (Set.countable_singleton _)).union (hx.2.1.image _)).union ?_
  have hP : (x.parents ×ˢ Set.Iio x.height).Countable := hx.1.prod (Om1.countable_Iio _)
  refine (hP.image fun tz => (x.stem tz.1 tz.2).elim (Obj.nat 0) Obj.pcode).mono ?_
  rintro o ⟨t, ζ, y, hy, rfl⟩
  have h := hx.2.2.1 t ζ (by rw [hy]; simp)
  exact ⟨(t, ζ), ⟨h.1, h.2⟩, by simp [hy]⟩

theorem _root_.OCA.RData.objs_countable {x : RData} (hx : x.Small) : x.objs.Countable :=
  (hx.1.image _).union (Set.countable_singleton _)

theorem condObjs_countable {p : Cond} (hp : p.Small) : (condObjs p).Countable :=
  (hp.1.image _).union (hp.1.biUnion fun ξ _ =>
    (TData.objs_countable (hp.2 ξ).1).union (RData.objs_countable (hp.2 ξ).2))

theorem CModel.condObjs_mem {𝒬 : Set QFam} (M : CModel 𝒬) {p : Cond} (hp : p ∈ M.conds)
    (hs : p.Small) {o : Obj} (ho : o ∈ condObjs p) : o ∈ M.carrier := by
  refine M.mem_of_sk (f := skSyntax) (mem_allSk_basic (by simp [basicSk])) (xs := [Obj.cond p])
    (M.mem1 hp) (by simp only [skSyntax]; exact ctblPart_countable _) ?_
  simp only [skSyntax, ctblPart_eq (condObjs_countable hs)]
  exact ho

/-! ## Cuts of conditions -/

theorem imageOf_subset_pred (t : Node) : imageOf t ⊆ t.pred := by
  cases t with
  | cohen i => intro n hn; simp [imageOf, typeOf] at hn
  | parent γ j i => exact subset_rfl
  | rnode γ j i k => intro n hn; simp [imageOf, typeOf] at hn

theorem cut_small {p : Cond} (hp : p.Small) (J : Set Node) : (Cond.cut p J).Small := by
  refine ⟨hp.1.mono fun ξ hξ => ?_, fun ξ => ?_⟩
  · intro he
    apply hξ
    show Cond.cut p J ξ = LDatum.empty
    simp only [Cond.cut, if_pos he]
  · simp only [Cond.cut]
    split_ifs with he
    · exact ⟨Layers.TData.empty_small, Layers.RData.empty_small⟩
    · obtain ⟨⟨h1, h2, h3, h4, h5⟩, ⟨h6, h7⟩⟩ := hp.2 ξ
      refine ⟨⟨h1.mono Set.inter_subset_left, h2.mono fun s hs => hs.1, fun t ζ h => ?_,
        fun t ζ y h => ?_, fun s hs => h5 s hs.1⟩, h6.mono Set.inter_subset_left, fun r ζ h => ?_⟩
      · by_cases ht : t ∈ J
        · simp only [TData.cut, if_pos ht] at h
          exact ⟨⟨(h3 t ζ h).1, ht⟩, (h3 t ζ h).2⟩
        · simp [TData.cut, ht] at h
      · by_cases ht : t ∈ J
        · simp only [TData.cut, if_pos ht] at h
          exact h4 t ζ y h
        · simp [TData.cut, ht] at h
      · by_cases hr : r ∈ J
        · simp only [RData.cut, if_pos hr] at h
          exact ⟨⟨(h7 r ζ h).1, hr⟩, (h7 r ζ h).2⟩
        · simp [RData.cut, hr] at h

/-- The nodes of a cut of a condition of `C_α` by a downward closed `J` lie in `J`. -/
theorem cut_nodes {α : WithTop Th} {p : Cond} (hp : p ∈ Cs α) {J : Set Node}
    (hJ : DownClosed J) : (Cond.cut p J).nodes ⊆ J := by
  intro n hn
  obtain ⟨ξ, hξ⟩ := Cond.mem_nodes.1 hn
  have hne : p ξ ≠ LDatum.empty := by
    intro he
    simp [Cond.cut, he, LDatum.empty, TData.empty, RData.empty, TData.nodes] at hξ
  have hξα : (ξ : WithTop Th) < α := by
    by_contra h
    exact hne (hp.2.1 ξ h)
  simp only [Cond.cut, if_neg hne] at hξ
  rcases hξ with hξ | hξ
  · rcases TData.mem_nodes.1 hξ with h | ⟨t, ζ, y, hy, hn⟩ | ⟨s, hs, hpar | hF⟩
    · exact h.2
    · by_cases ht : t ∈ J
      · simp only [TData.cut, if_pos ht] at hy
        by_cases hT : ξ.IsT
        · have hf := Layers.tLegalFacts hT (hp.2.2 ξ hξα)
          exact hJ t ht ((imageOf_subset_pred t) (hf.stemNodes t ζ y hy hn))
        · exfalso
          have hl := hp.2.2 ξ hξα
          have hempty : (p ξ).t = TData.empty := by
            by_cases hR : ξ.IsR
            · rw [Layers.spec_legal_R hR] at hl
              exact hl.2.1
            · rw [Layers.spec_legal, if_neg hT, if_neg hR] at hl
              rw [hl.2]
              rfl
          rw [hempty] at hy
          simp [TData.empty] at hy
      · simp [TData.cut, ht] at hy
    · obtain ⟨i, rfl⟩ := hpar
      exact hs.2.1 i
    · exact hs.2.2 hF
  · exact hξ.2

/-! ## The setting of Lemma 6 -/

/-- The data fixed at the beginning of §5: the length `α`, the downward closed `I` with `|I| ≤ μ`,
the countable model `M` containing `α` and `I`, and a good sequence `g` in `C_α`. -/
structure Setting (𝒬 : Set QFam) where
  α : WithTop Th
  I : Set Node
  I_sub : I ⊆ Dlt α
  I_down : DownClosed I
  I_card : #I ≤ μc
  M : CModel 𝒬
  α_mem : Obj.lay α ∈ M.carrier
  I_mem : Obj.nset I ∈ M.carrier
  g : ℕ → Cond
  good : GoodSeq M α g
  kinds : kinds5 ⊆ 𝒬

namespace Setting

variable {𝒬 : Set QFam} (S : Setting 𝒬)

/-- `h = ⋀ g_i`. -/
def h : Cond := Cond.seqInf S.g

/-- `η = M ∩ ω₁`. -/
def η : Om1 := S.M.η

/-- `J_ℓ = I ∪ D_{<ℓ}`. -/
def J (ℓ : WithTop Th) : Set Node := S.I ∪ Dlt ℓ

/-- `h^ℓ`. -/
def hc (ℓ : WithTop Th) : Cond := Cond.cut S.h (S.J ℓ)

/-- The cuts `ℓ ∈ M ∩ (α + 1)`. -/
def IsCut (ℓ : WithTop Th) : Prop := ℓ ≤ S.α ∧ Obj.lay ℓ ∈ S.M.carrier

/-- The new nodes of the `R` layer `β`: `M ∩ (D(β) \ I)`. -/
def New (β : Th) : Set Node := {r | r ∈ S.M.nod ∧ r ∈ D β ∧ r ∉ S.I}

/-- New nodes with an old brother (in `M ∩ I`). -/
def OldBro (β : Th) (r : Node) : Prop := ∃ r' ∈ S.M.nod, r' ∈ S.I ∧ r' ∈ D β ∧ r'.par = r.par

/-- The free new nodes. -/
def Free (β : Th) : Set Node := {r | r ∈ S.New β ∧ ¬ S.OldBro β r}

/-- The parents of the free new nodes. -/
def FreePar (β : Th) : Set Node := Node.par '' S.Free β

/-! ### The structure of `h` -/

/-- `h` is a condition of `C_α`. -/
theorem h_mem : S.h ∈ Cs S.α := (seqInf_cle S.good.mem S.good.desc).1

/-- `h ≤ g_i`. -/
theorem h_le (i : ℕ) : Cle S.α S.h (S.g i) := (seqInf_cle S.good.mem S.good.desc).2 i

/-- `h` only has data at the layers of `M` below `α`. -/
theorem h_supp {ξ : Th} (hξ : S.h ξ ≠ LDatum.empty) : ξ ∈ S.M.lay ∧ (ξ : WithTop Th) < S.α := by
  have : ∃ i, S.g i ξ ≠ LDatum.empty := by
    by_contra hcon
    push Not at hcon
    apply hξ
    show Cond.seqInf S.g ξ = LDatum.empty
    unfold Cond.seqInf
    rw [if_pos hcon]
  obtain ⟨i, hi⟩ := this
  have hgi := S.good.mem i
  refine ⟨S.M.condObjs_mem (S.good.inM i) hgi.1 (Or.inl ⟨ξ, hi, rfl⟩), ?_⟩
  by_contra hlt
  exact hi (hgi.2.1 ξ hlt)

theorem seqInf_ne {ξ : Th} (h : ∃ i, S.g i ξ ≠ LDatum.empty) :
    S.h ξ = ⟨TData.seqInf fun i => (S.g i ξ).t, RData.seqInf fun i => (S.g i ξ).r⟩ := by
  show Cond.seqInf S.g ξ = _
  unfold Cond.seqInf
  rw [if_neg]
  push Not
  exact h

theorem meets_unit {F : QFam} (hF : F ∈ 𝒬) {ps : List Obj} (hps : ∀ x ∈ ps, x ∈ S.M.carrier)
    (hlev : (F ps).lev ≤ S.α) (hd : (F ps).Dense) :
    ∃ i, ∃ w : (F ps).W, Cond.res (S.g i) (F ps).lev ∈ (F ps).good w := by
  obtain ⟨i, w, -, h⟩ := S.good.meets F hF ps hps hlev hd
  exact ⟨i, w, h⟩

theorem om_eq' : S.M.om = Set.Iio S.η := S.M.om_eq

theorem zero_mem_om : Om1.zero ∈ S.M.om :=
  S.M.mem_of_sk (f := skConst) (mem_allSk_basic (by simp [basicSk])) (xs := [])
    (by simp) (by simp [skConst]) (by simp [skConst])

theorem g_mem_lay {i : ℕ} {ξ : Th} (h : S.g i ξ ≠ LDatum.empty) : ξ ∈ S.M.lay :=
  S.M.condObjs_mem (S.good.inM i) (S.good.mem i).1 (Or.inl ⟨ξ, h, rfl⟩)

theorem g_objs {i : ℕ} {ξ : Th} (h : S.g i ξ ≠ LDatum.empty) {o : Obj}
    (ho : o ∈ TData.objs (S.g i ξ).t ∪ RData.objs (S.g i ξ).r) : o ∈ S.M.carrier :=
  S.M.condObjs_mem (S.good.inM i) (S.good.mem i).1 (Or.inr (Set.mem_biUnion h ho))

theorem g_height_lt (i : ℕ) (ξ : Th) :
    (S.g i ξ).t.height < S.η ∧ (S.g i ξ).r.height < S.η := by
  rw [← Set.mem_Iio, ← Set.mem_Iio, ← S.om_eq']
  by_cases h : S.g i ξ = LDatum.empty
  · rw [h]
    exact ⟨S.zero_mem_om, S.zero_mem_om⟩
  · exact ⟨S.g_objs h (Or.inl (Or.inl (Or.inl (Or.inr rfl)))),
      S.g_objs h (Or.inr (Or.inr rfl))⟩

theorem omSup_le' {f : ℕ → Om1} {b : Om1} (h : ∀ i, f i ≤ b) : omSup f ≤ b :=
  (wellFounded_lt (α := Om1)).min_le h

theorem le_omSup' (f : ℕ → Om1) (i : ℕ) : f i ≤ omSup f :=
  (wellFounded_lt (α := Om1)).min_mem {b | ∀ i, f i ≤ b} _ i

/-- The heights of `h` at a layer whose questions are dense. -/
theorem omSup_eq_eta {f : ℕ → Om1} (hlt : ∀ i, f i < S.η) (hge : ∀ ζ < S.η, ∃ i, ζ < f i) :
    omSup f = S.η := by
  apply le_antisymm (omSup_le' fun i => (hlt i).le)
  by_contra h
  push Not at h
  obtain ⟨i, hi⟩ := hge _ h
  exact absurd (le_omSup' f i) (not_le.2 hi)

/-- At a `T` layer of `M`, `h` lists exactly the parents of `M`, has height `η`, and its side set
consists exactly of the allowed side items of `M`. -/
theorem h_T {γ : Th} (hγ : γ.IsT) (hγα : (γ : WithTop Th) < S.α) (hγM : γ ∈ S.M.lay) :
    (S.h γ).t.parents = {t | t ∈ S.M.nod ∧ t ∈ D γ} ∧ (S.h γ).t.height = S.η ∧
      (S.h γ).t.side = {s | s ∈ S.M.items ∧ Allowed γ s} ∧ (S.h γ).r = RData.empty := by
  have hγs : (γ : WithTop Th) < (γ.succ : WithTop Th) := Th.coe_lt_coe.2 (Th.lt_succ γ)
  have hlev : (γ.succ : WithTop Th) ≤ S.α := Th.succ_le_of_coe_lt hγα
  -- raising the height
  have hheight : ∀ ζ < S.η, ∃ i, ζ < (S.g i γ).t.height := by
    intro ζ hζ
    have hζM : Obj.om ζ ∈ S.M.carrier := by
      have : ζ ∈ S.M.om := by rw [S.om_eq']; exact hζ
      exact this
    have hd : (qHeight [Obj.lay (γ : WithTop Th), Obj.om ζ]).Dense := by
      intro q hq
      obtain ⟨k, hk⟩ := Om1.exists_gt ((Set.countable_singleton ζ).insert (q γ).t.height)
      obtain ⟨q', hq', hq'q, hq'γ, -⟩ := Layers.T.raise hγ hγs hq
        (hk _ (Set.mem_insert _ _)).le
      refine ⟨q', (), hq'q, ?_, Set.countable_empty⟩
      show ζ < Cond.ht q' γ
      simp only [Cond.ht, if_pos hγ, hq'γ, TData.raise]
      exact hk _ (Set.mem_insert_of_mem _ rfl)
    obtain ⟨i, w, hi⟩ := S.meets_unit (S.kinds (Or.inl (by simp [kindsH]))) (S.M.mem2 hγM hζM)
      hlev hd
    refine ⟨i, ?_⟩
    have hi' : ζ < Cond.ht (Cond.res (S.g i) (γ.succ : WithTop Th)) γ := hi
    simpa [Cond.ht, if_pos hγ, Cond.res, hγs] using hi'
  obtain ⟨i₀, hi₀⟩ := hheight Om1.zero (by rw [← Set.mem_Iio, ← S.om_eq']; exact S.zero_mem_om)
  have hne : ∃ i, S.g i γ ≠ LDatum.empty := ⟨i₀, fun h => by
    rw [h] at hi₀
    exact absurd hi₀ (lt_irrefl _)⟩
  have hhγ := S.seqInf_ne hne
  have hlegal := S.h_mem.2.2 γ hγα
  rw [Layers.spec_legal_T hγ] at hlegal
  refine ⟨?_, ?_, ?_, hlegal.2.1⟩
  · rw [hhγ]
    ext t
    constructor
    · intro ht
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ht
      have hi : t ∈ (S.g i γ).t.parents := hi
      have hgi : S.g i γ ≠ LDatum.empty := fun h => by rw [h] at hi; exact hi
      exact ⟨S.g_objs hgi (Or.inl (Or.inl (Or.inl (Or.inl ⟨t, hi, rfl⟩)))),
        (datum_facts (S.good.mem i) hγα).1.1 hi⟩
    · rintro ⟨htM, htD⟩
      have hd : (qList [Obj.node t]).Dense := by
        intro q hq
        have hl : t.layer = γ := layer_of_mem_D htD
        obtain ⟨q', hq', hq'q, -, ξ, -, -, htq', -⟩ :=
          Layers.T.fill hγ (by rw [← hl] at hγs ⊢; exact hγs) hq htD Om1.zero
        refine ⟨q', (), hq'q, Or.inl (by rw [hl]; exact htq'), Set.countable_empty⟩
      have hl : t.layer = γ := layer_of_mem_D htD
      obtain ⟨i, w, hi⟩ := S.meets_unit (S.kinds (Or.inl (by simp [kindsH]))) (S.M.mem1 htM)
        (by show (t.layer.succ : WithTop Th) ≤ S.α; rw [hl]; exact hlev) hd
      have hi' : Cond.Lists (Cond.res (S.g i) (t.layer.succ : WithTop Th)) t := hi
      rw [hl] at hi'
      simp only [Cond.Lists, Cond.res, hl, hγs, if_true] at hi'
      rcases hi' with hi' | hi'
      · exact Set.mem_iUnion.2 ⟨i, hi'⟩
      · exfalso
        have hr := (datum_facts (S.good.mem i) hγα).2.1 hi'
        have hle := S.good.mem i |>.2.2 γ hγα
        rw [Layers.spec_legal_T hγ] at hle
        rw [hle.2.1] at hi'
        exact hi'
  · rw [hhγ]
    exact S.omSup_eq_eta (fun i => (S.g_height_lt i γ).1) hheight
  · rw [hhγ]
    ext s
    constructor
    · intro hs
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hs
      have hi : s ∈ (S.g i γ).t.side := hi
      have hgi : S.g i γ ≠ LDatum.empty := fun h => by rw [h] at hi; exact hi
      have hf := Layers.tLegalFacts hγ ((S.good.mem i).2.2 γ hγα)
      have hok := hf.side s hi
      exact ⟨S.g_objs hgi (Or.inl (Or.inl (Or.inr ⟨s, hi, rfl⟩))),
        hok.1, fun j => hf.parents (hok.2.1 j), hok.2.2⟩
    · rintro ⟨hsM, hsA⟩
      have hd : (qSide [Obj.lay (γ : WithTop Th), Obj.item s]).Dense := by
        intro q hq
        obtain ⟨q', hq', hq'q, hq'γ, -⟩ := Layers.T.addSide hγ hγs hq
          (Set.countable_singleton s) (fun s' hs' => by rw [hs']; exact hsA)
        refine ⟨q', (), hq'q, ?_, Set.countable_empty⟩
        show s ∈ (q' γ).t.side
        rw [hq'γ]
        exact Layers.subset_dopClosure _ (Or.inr rfl)
      obtain ⟨i, w, hi⟩ := S.meets_unit (S.kinds (Or.inl (by simp [kindsH]))) (S.M.mem2 hγM hsM)
        hlev hd
      have hi' : s ∈ (Cond.res (S.g i) (γ.succ : WithTop Th) γ).t.side := hi
      simp only [Cond.res, hγs, if_true] at hi'
      exact Set.mem_iUnion.2 ⟨i, hi'⟩

/-- At an `R` layer of `M`, `h` lists exactly the nodes of `M` and has height `η`. -/
theorem h_R {ρ : Th} (hρ : ρ.IsR) (hρα : (ρ : WithTop Th) < S.α) (hρM : ρ ∈ S.M.lay) :
    (S.h ρ).r.nodes = {r | r ∈ S.M.nod ∧ r ∈ D ρ} ∧ (S.h ρ).r.height = S.η ∧
      (S.h ρ).t = TData.empty := by
  have hρs : (ρ : WithTop Th) < (ρ.succ : WithTop Th) := Th.coe_lt_coe.2 (Th.lt_succ ρ)
  have hlev : (ρ.succ : WithTop Th) ≤ S.α := Th.succ_le_of_coe_lt hρα
  have hnT : ¬ ρ.IsT := Th.not_isT_of_isR hρ
  have hheight : ∀ ζ < S.η, ∃ i, ζ < (S.g i ρ).r.height := by
    intro ζ hζ
    have hζM : Obj.om ζ ∈ S.M.carrier := by
      have : ζ ∈ S.M.om := by rw [S.om_eq']; exact hζ
      exact this
    have hd : (qHeight [Obj.lay (ρ : WithTop Th), Obj.om ζ]).Dense := by
      intro q hq
      obtain ⟨k, hk⟩ := Om1.exists_gt ((Set.countable_singleton ζ).insert (q ρ).r.height)
      obtain ⟨q', hq', hq'q, hq'ρ, -⟩ := Layers.R.extend hρ hρs hq Set.countable_empty
        (Set.empty_subset _) (hk _ (Set.mem_insert _ _)).le (fun _ _ => false) (fun _ _ => false)
      refine ⟨q', (), hq'q, ?_, Set.countable_empty⟩
      show ζ < Cond.ht q' ρ
      simp only [Cond.ht, if_neg hnT, hq'ρ, RData.extend]
      exact hk _ (Set.mem_insert_of_mem _ rfl)
    obtain ⟨i, w, hi⟩ := S.meets_unit (S.kinds (Or.inl (by simp [kindsH]))) (S.M.mem2 hρM hζM)
      hlev hd
    refine ⟨i, ?_⟩
    have hi' : ζ < Cond.ht (Cond.res (S.g i) (ρ.succ : WithTop Th)) ρ := hi
    simpa [Cond.ht, if_neg hnT, Cond.res, hρs] using hi'
  obtain ⟨i₀, hi₀⟩ := hheight Om1.zero (by rw [← Set.mem_Iio, ← S.om_eq']; exact S.zero_mem_om)
  have hne : ∃ i, S.g i ρ ≠ LDatum.empty := ⟨i₀, fun h => by
    rw [h] at hi₀
    exact absurd hi₀ (lt_irrefl _)⟩
  have hhρ := S.seqInf_ne hne
  have hlegal := S.h_mem.2.2 ρ hρα
  rw [Layers.spec_legal_R hρ] at hlegal
  refine ⟨?_, ?_, hlegal.2.1⟩
  · rw [hhρ]
    ext r
    constructor
    · intro hr
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hr
      have hi : r ∈ (S.g i ρ).r.nodes := hi
      have hgi : S.g i ρ ≠ LDatum.empty := fun h => by rw [h] at hi; exact hi
      exact ⟨S.g_objs hgi (Or.inr (Or.inl ⟨r, hi, rfl⟩)), (datum_facts (S.good.mem i) hρα).2.1 hi⟩
    · rintro ⟨hrM, hrD⟩
      have hl : r.layer = ρ := layer_of_mem_D hrD
      have hd : (qList [Obj.node r]).Dense := by
        intro q hq
        have hρs' : (ρ : WithTop Th) < (r.layer.succ : WithTop Th) := by rw [hl]; exact hρs
        obtain ⟨q', hq', hq'q, hq'ρ, -⟩ := Layers.R.extend hρ hρs' hq
          (Set.countable_singleton r) (Set.singleton_subset_iff.2 hrD) le_rfl
          (fun _ _ => false) (fun _ _ => false)
        refine ⟨q', (), hq'q, Or.inr ?_, Set.countable_empty⟩
        rw [hl, hq'ρ]
        exact Or.inr rfl
      obtain ⟨i, w, hi⟩ := S.meets_unit (S.kinds (Or.inl (by simp [kindsH]))) (S.M.mem1 hrM)
        (by show (r.layer.succ : WithTop Th) ≤ S.α; rw [hl]; exact hlev) hd
      have hi' : Cond.Lists (Cond.res (S.g i) (r.layer.succ : WithTop Th)) r := hi
      rw [hl] at hi'
      simp only [Cond.Lists, Cond.res, hl, hρs, if_true] at hi'
      rcases hi' with hi' | hi'
      · exfalso
        have hle := (S.good.mem i).2.2 ρ hρα
        rw [Layers.spec_legal_R hρ] at hle
        rw [hle.2.1] at hi'
        exact hi'
      · exact Set.mem_iUnion.2 ⟨i, hi'⟩
  · rw [hhρ]
    exact S.omSup_eq_eta (fun i => (S.g_height_lt i ρ).2) hheight

/-- `η = M ∩ ω₁`. -/
theorem om_eq : S.M.om = Set.Iio S.η := S.M.om_eq

/-- `h^α = h`. -/
theorem hc_top : S.hc S.α = S.h := cut_eq_self S.h_mem Set.subset_union_right

/-! ### Restriction to an initial segment -/

theorem restrict_good (γ : WithTop Th) (hγ : S.IsCut γ) :
    GoodSeq S.M γ (fun i => Cond.res (S.g i) γ) where
  mem i := Cs_res (S.good.mem i) hγ.1
  inM i := S.M.res_mem (S.good.inM i) hγ.2
  desc i := Cle_res (S.good.desc i) hγ.1
  meets F hF ps hps hlev hd := by
    obtain ⟨i, w, hw, hg⟩ := S.good.meets F hF ps hps (hlev.trans hγ.1) hd
    refine ⟨i, w, hw, ?_⟩
    show Cond.res (Cond.res (S.g i) γ) (F ps).lev ∈ (F ps).good w
    rwa [Cond.res_res, min_eq_right hlev]

theorem I_inter_mem (γ : WithTop Th) (hγ : S.IsCut γ) : Obj.nset (S.I ∩ Dlt γ) ∈ S.M.carrier :=
  S.M.mem_of_sk (f := skNSet) (mem_allSk_basic (by simp [basicSk])) (xs := [Obj.nset S.I, Obj.lay γ])
    (S.M.mem2 S.I_mem hγ.2) (by simp [skNSet]) (by simp [skNSet])

/-- The setting restricted to a cut `γ`: length `γ`, `I ∩ D_{<γ}`, the same model, `g_i|γ`. -/
def restrict (γ : WithTop Th) (hγ : S.IsCut γ) : Setting 𝒬 where
  α := γ
  I := S.I ∩ Dlt γ
  I_sub := Set.inter_subset_right
  I_down := DownClosed.inter S.I_down (Dlt_downClosed γ)
  I_card := (Cardinal.mk_le_mk_of_subset Set.inter_subset_left).trans S.I_card
  M := S.M
  α_mem := hγ.2
  I_mem := S.I_inter_mem γ hγ
  g := fun i => Cond.res (S.g i) γ
  good := S.restrict_good γ hγ
  kinds := S.kinds

@[simp] theorem restrict_α (γ : WithTop Th) (hγ : S.IsCut γ) : (S.restrict γ hγ).α = γ := rfl

@[simp] theorem restrict_I (γ : WithTop Th) (hγ : S.IsCut γ) :
    (S.restrict γ hγ).I = S.I ∩ Dlt γ := rfl

@[simp] theorem restrict_M (γ : WithTop Th) (hγ : S.IsCut γ) : (S.restrict γ hγ).M = S.M := rfl

@[simp] theorem restrict_g (γ : WithTop Th) (hγ : S.IsCut γ) (i : ℕ) :
    (S.restrict γ hγ).g i = Cond.res (S.g i) γ := rfl

/-- `h|γ` is the `h` of the restricted setting. -/
theorem restrict_h (γ : WithTop Th) (hγ : S.IsCut γ) : (S.restrict γ hγ).h = Cond.res S.h γ := by
  funext ξ
  show Cond.seqInf (fun i => Cond.res (S.g i) γ) ξ = Cond.res (Cond.seqInf S.g) γ ξ
  by_cases h : (ξ : WithTop Th) < γ
  · simp only [Cond.seqInf, Cond.res, if_pos h]
  · simp only [Cond.seqInf, Cond.res, if_neg h]
    simp

/-- `h^ℓ|γ` is the cut `min ℓ γ` of the restricted setting. -/
theorem restrict_hc (γ : WithTop Th) (hγ : S.IsCut γ) (ℓ : WithTop Th) :
    (S.restrict γ hγ).hc (min ℓ γ) = Cond.res (S.hc ℓ) γ := by
  show Cond.cut (S.restrict γ hγ).h ((S.I ∩ Dlt γ) ∪ Dlt (min ℓ γ)) = Cond.res (Cond.cut S.h (S.I ∪ Dlt ℓ)) γ
  rw [restrict_h, cut_res_comm]
  refine cut_res_congr S.h_mem hγ.1 fun n hn => ?_
  obtain ⟨η, hη, hnη⟩ := hn
  constructor
  · rintro (⟨hI, -⟩ | hm)
    · exact Or.inl hI
    · exact Or.inr (Dlt_mono (min_le_left ℓ γ) hm)
  · rintro (hI | ⟨η', hη', hnη'⟩)
    · exact Or.inl ⟨hI, η, hη, hnη⟩
    · have : η = η' := (layer_of_mem_D hnη).symm.trans (layer_of_mem_D hnη')
      subst this
      exact Or.inr ⟨η, lt_min hη' hη, hnη⟩

end Setting

end Sec5

end

end OCA
