import OCA.Completion.Iface

/-!
# §6: the setting of the completion lemma

* The countable elementary submodel `M` is replaced by a countable set of *objects* (stages,
  nodes, conditions, words, codes, countable ordinals, node sets, arbitrary objects) closed under
  an explicit family of Skolem functions (`basicSk`) and under the Skolem functions of a family
  `𝒬` of *questions*.  A question at the level `lev` asks for a condition of `C_lev` and a ground
  witness; its Skolem function picks, below a given condition of `M`, an answer and puts the
  answering condition and the objects of the witness into `M`.
* `GoodSeq M α g`: a descending sequence `(g_i)` in `M ∩ C_α` meeting every dense question with
  parameters in `M` at a level `≤ α` (with the witness in `M`).
* `h = Cond.glb g` is the stagewise union; `η = M ∩ ω₁`; `J λ = I ∪ D_{<λ}`; `hc λ = h^λ`
  keeps the heights, the nodes in `J λ` with their sequences and the colors supported by `J λ`.
* At a positive stage `γ ∈ M ∩ α`, `h` has height `η`, lists exactly the nodes of `M` at `γ` and
  carries exactly the colors of `M` on `D_{<γ}` (`Setting.h_pos`).
-/

namespace OCA

namespace Comp

open Classical Cardinal

noncomputable section

/-! ## Restriction and splicing at a `WithTop` length -/

/-- Restriction to the stages below `β` (no restriction for `β = ⊤`). -/
def Cond.res (p : Cond) (β : WithTop Th) : Cond :=
  fun ξ => if (ξ : WithTop Th) < β then p ξ else Datum.empty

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
inductive Obj : Type 1
  | lay : WithTop Th → Obj
  | node : Node → Obj
  | cond : Cond → Obj
  | word : Word → Obj
  | pcode : PCode → Obj
  | ccode : CCode → Obj
  | om : Om1 → Obj
  | nset : Set Node → Obj
  | nat : ℕ → Obj
  | any {T : Type} : T → Obj

/-- A Skolem function: finitely many objects give a set of objects. -/
abbrev Sk : Type 1 := List Obj → Set Obj

/-- A set if it is countable, otherwise `∅`. -/
def ctblPart (S : Set Obj) : Set Obj := if S.Countable then S else ∅

theorem ctblPart_countable (S : Set Obj) : (ctblPart S).Countable := by
  unfold ctblPart
  split_ifs with h
  · exact h
  · exact Set.countable_empty

theorem ctblPart_eq {S : Set Obj} (h : S.Countable) : ctblPart S = S := by
  unfold ctblPart
  rw [ite_eq_left h]

/-! ### Objects of the syntax -/

/-- Objects of an entry: listed nodes, height, point codes, colors. -/
def datumObjs (x : Datum) : Set Obj :=
  Obj.node '' x.listed ∪ {Obj.om x.height} ∪ Obj.ccode '' x.colors ∪
    {o | ∃ t ξ y, x.seq t ξ = some y ∧ o = Obj.pcode y}

/-- Objects of a condition: its stages and the objects of its entries. -/
def condObjs (p : Cond) : Set Obj :=
  (fun ξ : Th => Obj.lay (ξ : WithTop Th)) '' p.supp ∪ ⋃ ξ ∈ p.supp, datumObjs (p ξ)

/-- Immediate subcodes of a color code. -/
def subObjs : CCode → Set Obj
  | .tree _ _ => ∅
  | .dop F _ _ _ => {Obj.ccode F}
  | .sec F _ y => insert (Obj.ccode F) (Set.range fun i => Obj.pcode (y i))

/-- Objects of a color code. -/
def ccodeObjs (F : CCode) : Set Obj := Obj.word '' F.words ∪ subObjs F

/-- Objects of a point code. -/
def pcodeObjs (y : PCode) : Set Obj := Obj.word '' y.words

/-- Objects of a word: its nodes and the indices of its finite sets. -/
def wordObjs (w : Word) : Set Obj :=
  Obj.node '' w.supp ∪ {o | ∃ r ζ, ζ ∈ w.fin r ∧ o = Obj.om ζ}

/-! ### The basic Skolem functions -/

/-- Constants: `θ`, stage `0`, height `0`. -/
def skConst : Sk := fun _ =>
  {Obj.lay ⊤, Obj.lay (Th.zero : WithTop Th), Obj.om Om1.zero}

/-- The objects of a condition, a code, a word. -/
def skSyntax : Sk
  | [Obj.cond p] => ctblPart (condObjs p)
  | [Obj.ccode F] => ctblPart (ccodeObjs F)
  | [Obj.pcode y] => ctblPart (pcodeObjs y)
  | [Obj.word w] => ctblPart (wordObjs w)
  | _ => ∅

/-- The stage and the predecessor set of a node; the smaller countable ordinals. -/
def skNode : Sk
  | [Obj.node n] => {Obj.lay (n.layer : WithTop Th), Obj.nset n.pred}
  | [Obj.om ζ] => ctblPart (Obj.om '' Set.Iic ζ)
  | _ => ∅

/-- Successor and predecessor stages. -/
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

/-- Restriction and splicing of conditions. -/
def skCond : Sk
  | [Obj.cond p, Obj.lay β] => {Obj.cond (Cond.res p β)}
  | [Obj.cond q, Obj.cond p, Obj.lay β] => {Obj.cond (Cond.spliceW q p β)}
  | _ => ∅

/-- Node sets: `I ∩ D_{<γ}` and `I ∪ D_{<γ}`. -/
def skNSet : Sk
  | [Obj.nset I, Obj.lay γ] => {Obj.nset (I ∩ Dlt γ), Obj.nset (I ∪ Dlt γ)}
  | _ => ∅

/-- The node of a positive stage with given predecessors and copy number. -/
def skMkNode : Sk
  | [Obj.lay ℓ, Obj.nset A, Obj.om i] =>
      WithTop.recTopCoe ∅ (fun γ : Th =>
        if h : #A ≤ μc then {Obj.node (Node.node γ (predEnc ⟨A, h⟩) i)} else ∅) ℓ
  | _ => ∅

/-- The basic Skolem functions. -/
def basicSk : List Sk := [skConst, skSyntax, skNode, skLay, skCond, skNSet, skMkNode]

/-! ## Questions -/

/-- A question at the level `lev`: a ground witness `w : W` is answered by the conditions in
`good w`; `objs w` are the objects of the witness that have to lie in the model. -/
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

/-- `M ∩ θ` (stages). -/
def lay : Set Th := {ξ | Obj.lay (ξ : WithTop Th) ∈ M.carrier}

/-- Nodes of `M`. -/
def nod : Set Node := {n | Obj.node n ∈ M.carrier}

/-- Conditions of `M`. -/
def conds : Set Cond := {p | Obj.cond p ∈ M.carrier}

/-- Color codes of `M`. -/
def codes : Set CCode := {F | Obj.ccode F ∈ M.carrier}

/-- Point codes of `M`. -/
def pcodes : Set PCode := {y | Obj.pcode y ∈ M.carrier}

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

/-! ## Questions for the structure of `h` -/

/-- A question with a trivial witness. -/
def unitQ (lev : WithTop Th) (good : Set Cond) : Question :=
  ⟨lev, Unit, fun _ => ∅, fun _ => good⟩

/-- Listing a node at its stage. -/
def qList : QFam
  | [Obj.node n] => unitQ (n.layer.succ : WithTop Th) {p | n ∈ (p n.layer).listed}
  | _ => unitQ ⊤ ∅

/-- Raising the height of a stage above `ζ`. -/
def qHeight : QFam
  | [Obj.lay ℓ, Obj.om ζ] =>
      WithTop.recTopCoe (unitQ ⊤ ∅) (fun ξ => unitQ (ξ.succ : WithTop Th) {p | ζ < (p ξ).height}) ℓ
  | _ => unitQ ⊤ ∅

/-- Adding a color at a stage. -/
def qColor : QFam
  | [Obj.lay ℓ, Obj.ccode F] =>
      WithTop.recTopCoe (unitQ ⊤ ∅) (fun γ => unitQ (γ.succ : WithTop Th) {p | F ∈ (p γ).colors}) ℓ
  | _ => unitQ ⊤ ∅

/-- The questions giving the structure of `h`. -/
def kindsH : Set QFam := {qList, qHeight, qColor}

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
  have := hC.to_subtype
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

theorem mem0 : ∀ x ∈ ([] : List Obj), x ∈ M.carrier := by simp

theorem mem1 {a : Obj} (ha : a ∈ M.carrier) : ∀ x ∈ [a], x ∈ M.carrier := by
  intro x hx
  simp only [List.mem_singleton] at hx
  subst hx
  exact ha

theorem mem2 {a b : Obj} (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) :
    ∀ x ∈ [a, b], x ∈ M.carrier := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> assumption

theorem mem3 {a b c : Obj} (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) (hc : c ∈ M.carrier) :
    ∀ x ∈ [a, b, c], x ∈ M.carrier := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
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
    rw [dite_eq_left h]
    exact Or.inr (Or.inr ho)
  have hc := QFam.sk_countable Q (Obj.cond q :: ps)
  exact ⟨M.mem_of_sk (mem_allSk_q hQ) hxs hc (hmem (Set.mem_insert _ _)),
    fun o ho => M.mem_of_sk (mem_allSk_q hQ) hxs hc (hmem (Set.mem_insert_of_mem _ ho))⟩

theorem om_down {ζ ζ' : Om1} (hζ : ζ ∈ M.om) (h : ζ' ≤ ζ) : ζ' ∈ M.om := by
  have hc : (Obj.om '' Set.Iic ζ).Countable := by
    rw [← Set.insert_Iio]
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
    exact absurd hζ (not_lt.2 (WellFoundedLT.min_le (s := M.omᶜ) h))

theorem zero_mem_om : Om1.zero ∈ M.om :=
  M.mem_of_sk (f := skConst) (mem_allSk_basic (by simp [basicSk])) (xs := [])
    M.mem0 (by simp [skConst]) (by simp [skConst])

theorem zero_mem_lay : Th.zero ∈ M.lay :=
  M.mem_of_sk (f := skConst) (mem_allSk_basic (by simp [basicSk])) (xs := [])
    M.mem0 (by simp [skConst]) (by simp [skConst])

theorem top_mem : Obj.lay ⊤ ∈ M.carrier :=
  M.mem_of_sk (f := skConst) (mem_allSk_basic (by simp [basicSk])) (xs := [])
    M.mem0 (by simp [skConst]) (by simp [skConst])

theorem succ_mem {b : Th} (hb : Obj.lay (b : WithTop Th) ∈ M.carrier) :
    Obj.lay (b.succ : WithTop Th) ∈ M.carrier :=
  M.mem_of_sk (f := skLay) (mem_allSk_basic (by simp [basicSk])) (xs := [Obj.lay b])
    (M.mem1 hb) (skLay_countable _) (Or.inl ⟨b, rfl, rfl⟩)

theorem pred_mem {b : Th} (hb : Obj.lay (b.succ : WithTop Th) ∈ M.carrier) :
    Obj.lay (b : WithTop Th) ∈ M.carrier :=
  M.mem_of_sk (f := skLay) (mem_allSk_basic (by simp [basicSk])) (xs := [Obj.lay b.succ])
    (M.mem1 hb) (skLay_countable _) (Or.inr ⟨b, rfl, rfl⟩)

theorem layer_mem {n : Node} (hn : n ∈ M.nod) : n.layer ∈ M.lay :=
  M.mem_of_sk (f := skNode) (mem_allSk_basic (by simp [basicSk])) (xs := [Obj.node n])
    (M.mem1 hn) ((Set.countable_singleton _).insert _) (Set.mem_insert _ _)

theorem pred_nset_mem {n : Node} (hn : n ∈ M.nod) : Obj.nset n.pred ∈ M.carrier :=
  M.mem_of_sk (f := skNode) (mem_allSk_basic (by simp [basicSk])) (xs := [Obj.node n])
    (M.mem1 hn) ((Set.countable_singleton _).insert _) (Set.mem_insert_of_mem _ rfl)

theorem mkNode_mem {γ : Th} (hγ : γ ∈ M.lay) {A : Set Node} (hA : Obj.nset A ∈ M.carrier)
    (hAμ : #A ≤ μc) {i : Om1} (hi : i ∈ M.om) :
    Node.node γ (predEnc ⟨A, hAμ⟩) i ∈ M.nod := by
  refine M.mem_of_sk (f := skMkNode) (mem_allSk_basic (by simp [basicSk]))
    (xs := [Obj.lay (γ : WithTop Th), Obj.nset A, Obj.om i]) (M.mem3 hγ hA hi) ?_ ?_
  · show (WithTop.recTopCoe ∅ (fun γ : Th => if h : #A ≤ μc then
      {Obj.node (Node.node γ (predEnc ⟨A, h⟩) i)} else ∅) (γ : WithTop Th) : Set Obj).Countable
    simp only [WithTop.recTopCoe_coe, dite_eq_left hAμ]
    exact Set.countable_singleton _
  · show Obj.node _ ∈ (WithTop.recTopCoe ∅ (fun γ : Th => if h : #A ≤ μc then
      {Obj.node (Node.node γ (predEnc ⟨A, h⟩) i)} else ∅) (γ : WithTop Th) : Set Obj)
    simp only [WithTop.recTopCoe_coe, dite_eq_left hAμ]
    rfl

theorem nset_inter_mem {I : Set Node} (hI : Obj.nset I ∈ M.carrier) {γ : WithTop Th}
    (hγ : Obj.lay γ ∈ M.carrier) : Obj.nset (I ∩ Dlt γ) ∈ M.carrier :=
  M.mem_of_sk (f := skNSet) (mem_allSk_basic (by simp [basicSk])) (xs := [Obj.nset I, Obj.lay γ])
    (M.mem2 hI hγ) (by simp [skNSet]) (by simp [skNSet])

theorem nset_union_mem {I : Set Node} (hI : Obj.nset I ∈ M.carrier) {γ : WithTop Th}
    (hγ : Obj.lay γ ∈ M.carrier) : Obj.nset (I ∪ Dlt γ) ∈ M.carrier :=
  M.mem_of_sk (f := skNSet) (mem_allSk_basic (by simp [basicSk])) (xs := [Obj.nset I, Obj.lay γ])
    (M.mem2 hI hγ) (by simp [skNSet]) (by simp [skNSet])

end CModel

/-! ## Basic facts on `C_α` -/

theorem cle_refl {α : WithTop Th} {p : Cond} (hp : p ∈ Cs α) : Cle α p p := ⟨hp, hp, le_rfl⟩

theorem cle_trans {α : WithTop Th} {a b c : Cond} (h1 : Cle α a b) (h2 : Cle α b c) :
    Cle α a c :=
  ⟨h1.1, h2.2.1, le_trans h1.2.2 h2.2.2⟩

theorem restrict_restrict (p : Cond) {η β : Th} (h : η ≤ β) :
    (p.restrict β).restrict η = p.restrict η := by
  funext ξ
  simp only [Cond.restrict]
  by_cases h1 : ξ < η
  · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left (lt_of_lt_of_le h1 h)]
  · rw [ite_eq_right h1, ite_eq_right h1]

theorem restrict_lt (p : Cond) {η β : Th} (h : η < β) : p.restrict β η = p η := by
  simp only [Cond.restrict, ite_eq_left h]

theorem restrict_not_lt (p : Cond) {η β : Th} (h : ¬ η < β) : p.restrict β η = Datum.empty := by
  simp only [Cond.restrict, ite_eq_right h]

theorem restrict_small {p : Cond} (hp : p.Small) (β : Th) : (p.restrict β).Small := by
  refine ⟨hp.1.mono fun ξ hξ => ?_, fun ξ => ?_⟩
  · by_contra h
    apply hξ
    show p.restrict β ξ = Datum.empty
    by_cases hξβ : ξ < β
    · rw [restrict_lt p hξβ]
      by_contra h'
      exact h h'
    · exact restrict_not_lt p hξβ
  · by_cases hξβ : ξ < β
    · rw [restrict_lt p hξβ]
      exact hp.2 ξ
    · rw [restrict_not_lt p hξβ]
      refine ⟨Set.countable_empty, Set.countable_empty, fun t ξ h => absurd rfl h,
        fun t ξ y h => ?_, fun F hF => hF.elim⟩
      cases h

/-- Restriction maps `C_α` into `C_β`. -/
theorem restrict_mem_Cs {α : WithTop Th} {β : Th} {p : Cond} (hp : p ∈ Cs α)
    (hβ : (β : WithTop Th) ≤ α) : p.restrict β ∈ Cs β := by
  refine ⟨restrict_small hp.1 β, fun η hη => restrict_not_lt p
    (fun h => hη (Th.coe_lt_coe.2 h)), fun η hη => ?_⟩
  have hηβ : η < β := Th.coe_lt_coe.1 hη
  rw [restrict_restrict p hηβ.le, restrict_lt p hηβ]
  exact hp.2.2 η (lt_of_lt_of_le hη hβ)

theorem rle_restrict {α : WithTop Th} {β : Th} {p q : Cond} (hβ : (β : WithTop Th) ≤ α)
    (h : Rle spec α p q) : Rle spec β (p.restrict β) (q.restrict β) := by
  intro η hη
  have hηβ : η < β := Th.coe_lt_coe.1 hη
  rw [restrict_restrict p hηβ.le, restrict_lt p hηβ, restrict_lt q hηβ]
  exact h η (lt_of_lt_of_le hη hβ)

/-- Restriction is monotone. -/
theorem cle_restrict {α : WithTop Th} {β : Th} {p q : Cond} (hβ : (β : WithTop Th) ≤ α)
    (h : Cle α p q) : Cle β (p.restrict β) (q.restrict β) := by
  refine ⟨restrict_mem_Cs h.1 hβ, restrict_mem_Cs h.2.1 hβ, ?_⟩
  exact Relation.ReflTransGen.lift
    (fun a : C α => (⟨a.val.restrict β, restrict_mem_Cs a.mem hβ⟩ : C β))
    (fun a b hab => rle_restrict hβ hab) _ _ h.2.2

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

theorem restrict_eq_self {β : Th} {q : Cond} (hq : q ∈ Cs β) : q.restrict β = q := by
  rw [← Cond.res_coe]
  exact res_eq_self hq

theorem res_spliceW {β : WithTop Th} {q p : Cond} (hq : q ∈ Cs β) :
    Cond.res (Cond.spliceW q p β) β = q := by
  funext ξ
  simp only [Cond.res, Cond.spliceW]
  split_ifs with h
  · rfl
  · exact (hq.2.1 ξ h).symm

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
    rw [Cond.spliceW_coe]
    rw [Cond.res_coe] at hq
    exact cle_splice hp hβ hq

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
  · have hs : stepQ α (F ps) p = Cond.spliceW ((F ps).pickC h.2) p (F ps).lev := dite_eq_left h
    have hspec := (F ps).pick_spec h.2
    have hpick := M.pick_mem hF hps (M.res_mem hpM hlev) h.2
    rw [hs]
    refine ⟨Cle_spliceW hp h.1 hspec.1, M.spliceW_mem hpick.1 hpM hlev, fun _ _ =>
      ⟨(F ps).pickW h.2, hpick.2, ?_⟩⟩
    rw [res_spliceW hspec.1.1]
    exact hspec.2.1
  · have hs : stepQ α (F ps) p = p := dite_eq_right h
    rw [hs]
    refine ⟨cle_refl hp, hpM, fun hl hd => ?_⟩
    exact absurd ⟨hl, hd _ (Cs_res hp hl)⟩ h

/-- Good sequences exist, starting from any condition of `M`. -/
theorem GoodSeq.exists {𝒬 : Set QFam} (M : CModel 𝒬) (h𝒬 : 𝒬.Countable) {α : WithTop Th}
    {q₀ : Cond} (hq₀ : q₀ ∈ Cs α) (hq₀M : q₀ ∈ M.conds) :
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

/-! ## Cuts -/

open Classical in
/-- Keep the nodes in `J` of an entry with their sequences, and the colors supported by `J`;
the height is unchanged. -/
def Datum.cut (J : Set Node) (x : Datum) : Datum :=
  ⟨x.listed ∩ J, x.height, fun t ξ => if t ∈ J then x.seq t ξ else none,
    {F | F ∈ x.colors ∧ F.nodes ⊆ J}⟩

open Classical in
/-- Keep the nodes in `J` of a condition (`h^λ` for `J = J_λ`). -/
def Cond.cut (p : Cond) (J : Set Node) : Cond := fun ξ =>
  if p ξ = Datum.empty then Datum.empty else Datum.cut J (p ξ)

/-! ## Facts on nodes and entries -/

theorem Datum.ext' {x y : Datum} (h1 : x.listed = y.listed) (h2 : x.height = y.height)
    (h3 : ∀ t ξ, x.seq t ξ = y.seq t ξ) (h4 : x.colors = y.colors) : x = y := by
  cases x
  cases y
  simp only at h1 h2 h4
  subst h1 h2 h4
  congr
  funext t ξ
  exact h3 t ξ

theorem layer_of_mem_D {η : Th} {n : Node} (h : n ∈ D η) : n.layer = η :=
  layer_of_mem_spec_nodes h

theorem D_subset_Dlt_succ (ξ : Th) : D ξ ⊆ Dlt (ξ.succ : WithTop Th) := fun _n hn =>
  ⟨ξ, Th.coe_lt_coe.2 (Th.lt_succ ξ), hn⟩

theorem Dlt_mono {α β : WithTop Th} (h : α ≤ β) : Dlt α ⊆ Dlt β := by
  rintro n ⟨η, hη, hn⟩
  exact ⟨η, lt_of_lt_of_le hη h, hn⟩

theorem mem_Dlt_iff {α : WithTop Th} {n : Node} {η : Th} (hn : n ∈ D η) :
    n ∈ Dlt α ↔ (η : WithTop Th) < α := by
  constructor
  · rintro ⟨η', hη', hn'⟩
    have : η' = η := (layer_of_mem_D hn').symm.trans (layer_of_mem_D hn)
    rw [← this]
    exact hη'
  · intro h
    exact ⟨η, h, hn⟩

theorem pred_subset_Dlt {ξ : Th} {n : Node} (hn : n ∈ D ξ) : n.pred ⊆ Dlt ξ :=
  pred_subset_of_mem_spec_nodes hn

theorem pred_downClosed {ξ : Th} {n : Node} (hn : n ∈ D ξ) : DownClosed n.pred :=
  downClosed_pred_of_mem_spec_nodes hn

theorem Dlt_downClosed (α : WithTop Th) : DownClosed (Dlt α) := by
  rintro n ⟨η, hη, hn⟩
  exact (pred_subset_Dlt hn).trans (Dlt_mono hη.le)

theorem DownClosed.inter {A B : Set Node} (hA : DownClosed A) (hB : DownClosed B) :
    DownClosed (A ∩ B) := fun n hn => Set.subset_inter (hA n hn.1) (hB n hn.2)

theorem DownClosed.union {A B : Set Node} (hA : DownClosed A) (hB : DownClosed B) :
    DownClosed (A ∪ B) := by
  intro n hn
  rcases hn with hn | hn
  · exact (hA n hn).trans Set.subset_union_left
  · exact (hB n hn).trans Set.subset_union_right

theorem Dlt_zero : Dlt (Th.zero : WithTop Th) = ∅ := by
  ext n
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨η, hη, -⟩
  exact absurd (Th.coe_lt_coe.1 hη) (not_lt.2 (Th.zero_le η))

/-- The facts on the entry at a positive stage `ξ < α` of a condition of `C_α`. -/
theorem legal_pos {α : WithTop Th} {p : Cond} (hp : p ∈ Cs α) {ξ : Th}
    (hξ : (ξ : WithTop Th) < α) (h0 : ¬ ξ.IsZero) :
    p.restrict ξ ∈ posLegal spec ξ (D ξ) (p ξ) := by
  have h := hp.2.2 ξ hξ
  rwa [spec_legal_pos h0] at h

/-- The entry at stage `0` is empty. -/
theorem entry_zero {α : WithTop Th} {p : Cond} (hp : p ∈ Cs α) {ξ : Th} (h0 : ξ.IsZero) :
    p ξ = Datum.empty := by
  by_cases hξ : (ξ : WithTop Th) < α
  · have h := hp.2.2 ξ hξ
    rw [spec_legal_zero' h0] at h
    exact h.2
  · exact hp.2.1 ξ hξ

/-- Nodes listed by a condition lie in `D ξ`, and nonblank places belong to listed nodes. -/
theorem entry_facts {α : WithTop Th} {p : Cond} (hp : p ∈ Cs α) (ξ : Th) :
    (p ξ).listed ⊆ D ξ ∧ (∀ t ζ, (p ξ).seq t ζ ≠ none → t ∈ (p ξ).listed ∧ ζ < (p ξ).height) ∧
      (∀ t ζ y, (p ξ).seq t ζ = some y → y.nodes ⊆ t.pred) ∧
      (∀ F ∈ (p ξ).colors, F.dim.Nonempty ∧ F.nodes ⊆ Dlt ξ) := by
  by_cases hξ : (ξ : WithTop Th) < α
  · by_cases h0 : ξ.IsZero
    · rw [entry_zero hp h0]
      exact ⟨fun n hn => hn.elim, fun t ζ h => (h rfl).elim,
        fun t ζ y h => by simp [Datum.empty] at h, fun F hF => hF.elim⟩
    · obtain ⟨-, hsm, hlist, hseq, hcol, -, -⟩ := legal_pos hp hξ h0
      exact ⟨hlist, hsm.2.2.1, hseq, hcol⟩
  · rw [hp.2.1 ξ hξ]
    exact ⟨fun n hn => hn.elim, fun t ζ h => (h rfl).elim,
      fun t ζ y h => by simp [Datum.empty] at h, fun F hF => hF.elim⟩

/-- The nodes used by a condition of `C_α` lie in `D_{<α}`. -/
theorem nodes_subset_Dlt {α : WithTop Th} {p : Cond} (hp : p ∈ Cs α) : p.nodes ⊆ Dlt α := by
  intro n hn
  obtain ⟨ξ, hξ⟩ := Set.mem_iUnion.1 hn
  have hne : p ξ ≠ Datum.empty := by
    intro he
    rw [he] at hξ
    simp [Datum.nodes, Datum.empty, Datum.codes] at hξ
  have hξα : (ξ : WithTop Th) < α := by
    by_contra h
    exact hne (hp.2.1 ξ h)
  obtain ⟨hl, hs, hc, hF⟩ := entry_facts hp ξ
  rcases hξ with (h | h) | h
  · exact ⟨ξ, hξα, hl h⟩
  · obtain ⟨y, ⟨t, ζ, hy⟩, hn⟩ := Set.mem_iUnion₂.1 h
    have ht := (hs t ζ (by rw [hy]; simp)).1
    exact Dlt_mono hξα.le (pred_subset_Dlt (hl ht) (hc t ζ y hy hn))
  · obtain ⟨F, hF', hn⟩ := Set.mem_iUnion₂.1 h
    exact Dlt_mono hξα.le ((hF F hF').2 hn)

/-! ## Objects of small conditions -/

theorem datumObjs_countable {x : Datum} (hx : x.Small) : (datumObjs x).Countable := by
  refine (((hx.1.image _).union (Set.countable_singleton _)).union (hx.2.1.image _)).union ?_
  have hP : (x.listed ×ˢ Set.Iio x.height).Countable := hx.1.prod (Om1.countable_Iio _)
  refine (hP.image fun tz => (x.seq tz.1 tz.2).elim (Obj.nat 0) Obj.pcode).mono ?_
  rintro o ⟨t, ζ, y, hy, rfl⟩
  have h := hx.2.2.1 t ζ (by rw [hy]; simp)
  exact ⟨(t, ζ), ⟨h.1, h.2⟩, by simp [hy]⟩

theorem condObjs_countable {p : Cond} (hp : p.Small) : (condObjs p).Countable :=
  (hp.1.image _).union (hp.1.biUnion fun ξ _ => datumObjs_countable (hp.2 ξ))

/-! ## The setting of the completion lemma -/

/-- `I` contains all copies of its positive-stage nodes. -/
def CopyClosed (I : Set Node) : Prop :=
  ∀ γ j i i', Node.node γ j i ∈ I → Node.node γ j i' ∈ D γ → Node.node γ j i' ∈ I

/-- The data fixed at the beginning of §6: the length `α`, the downward closed `I ⊆ D_{<α}`
containing all copies of its positive-stage nodes, the countable model `M` containing `α` and
`I`, and a good sequence `g` in `C_α`. -/
structure Setting (𝒬 : Set QFam) where
  α : WithTop Th
  I : Set Node
  I_sub : I ⊆ Dlt α
  I_down : DownClosed I
  I_copy : CopyClosed I
  M : CModel 𝒬
  α_mem : Obj.lay α ∈ M.carrier
  I_mem : Obj.nset I ∈ M.carrier
  g : ℕ → Cond
  good : GoodSeq M α g
  kinds : kindsH ⊆ 𝒬

namespace Setting

variable {𝒬 : Set QFam} (S : Setting 𝒬)

/-- `h = ⋀ g_i`. -/
def h : Cond := Cond.glb S.g

/-- `η = M ∩ ω₁`. -/
def η : Om1 := S.M.η

/-- `J_λ = I ∪ D_{<λ}`. -/
def J (ℓ : WithTop Th) : Set Node := S.I ∪ Dlt ℓ

/-- `h^λ`. -/
def hc (ℓ : WithTop Th) : Cond := Cond.cut S.h (S.J ℓ)

/-- The cuts `λ ∈ M ∩ (α + 1)`. -/
def IsCut (ℓ : WithTop Th) : Prop := ℓ ≤ S.α ∧ Obj.lay ℓ ∈ S.M.carrier

/-! ### The structure of `h` -/

/-- `h` is a condition of `C_α`. -/
theorem h_mem : S.h ∈ Cs S.α := (glb_cle S.good.desc).1

/-- `h ≤ g_i`. -/
theorem h_le (i : ℕ) : Cle S.α S.h (S.g i) := (glb_cle S.good.desc).2 i

theorem g_mem_lay {i : ℕ} {ξ : Th} (h : S.g i ξ ≠ Datum.empty) : ξ ∈ S.M.lay := by
  have hc := (S.good.mem i).1
  refine S.M.mem_of_sk (f := skSyntax) (mem_allSk_basic (by simp [basicSk]))
    (xs := [Obj.cond (S.g i)]) (S.M.mem1 (S.good.inM i)) ?_ ?_
  · simp only [skSyntax]; exact ctblPart_countable _
  · simp only [skSyntax]
    rw [ctblPart_eq ?_]
    · exact Or.inl ⟨ξ, h, rfl⟩
    · exact condObjs_countable hc

theorem g_objs {i : ℕ} {ξ : Th} (h : S.g i ξ ≠ Datum.empty) {o : Obj}
    (ho : o ∈ datumObjs (S.g i ξ)) : o ∈ S.M.carrier := by
  have hc := (S.good.mem i).1
  refine S.M.mem_of_sk (f := skSyntax) (mem_allSk_basic (by simp [basicSk]))
    (xs := [Obj.cond (S.g i)]) (S.M.mem1 (S.good.inM i)) ?_ ?_
  · simp only [skSyntax]; exact ctblPart_countable _
  · simp only [skSyntax]
    rw [ctblPart_eq (condObjs_countable hc)]
    exact Or.inr (Set.mem_biUnion h ho)

/-- `h` only has data at the stages of `M` below `α`. -/
theorem h_supp {ξ : Th} (hξ : S.h ξ ≠ Datum.empty) : ξ ∈ S.M.lay ∧ (ξ : WithTop Th) < S.α := by
  have : ∃ i, S.g i ξ ≠ Datum.empty := by
    by_contra hcon
    push Not at hcon
    exact hξ (Datum.iUnion_of_forall hcon)
  obtain ⟨i, hi⟩ := this
  refine ⟨S.g_mem_lay hi, ?_⟩
  by_contra hlt
  exact hi ((S.good.mem i).2.1 ξ hlt)

theorem h_apply (ξ : Th) : S.h ξ = Datum.iUnion fun i => S.g i ξ := rfl

theorem om_eq : S.M.om = Set.Iio S.η := S.M.om_eq

theorem g_height_lt (i : ℕ) (ξ : Th) : (S.g i ξ).height < S.η := by
  rw [← Set.mem_Iio, ← S.om_eq]
  by_cases h : S.g i ξ = Datum.empty
  · rw [h]
    exact S.M.zero_mem_om
  · exact S.g_objs h (Or.inl (Or.inl (Or.inr rfl)))

/-- The heights of `h` at a stage whose height questions are dense. -/
theorem sup_eq_eta {f : ℕ → Om1} (hlt : ∀ i, f i < S.η) (hge : ∀ ζ < S.η, ∃ i, ζ < f i) :
    Om1.sup f = S.η := by
  apply le_antisymm (Om1.sup_le fun i => (hlt i).le)
  by_contra h
  push Not at h
  obtain ⟨i, hi⟩ := hge _ h
  exact absurd (Om1.le_sup f i) (not_le.2 hi)

theorem meets_unit {F : QFam} (hF : F ∈ 𝒬) {ps : List Obj} (hps : ∀ x ∈ ps, x ∈ S.M.carrier)
    (hlev : (F ps).lev ≤ S.α) (hd : (F ps).Dense) :
    ∃ i, ∃ w : (F ps).W, Cond.res (S.g i) (F ps).lev ∈ (F ps).good w := by
  obtain ⟨i, w, -, h⟩ := S.good.meets F hF ps hps hlev hd
  exact ⟨i, w, h⟩

theorem om_mem {ζ : Om1} (hζ : ζ < S.η) : Obj.om ζ ∈ S.M.carrier := by
  have : ζ ∈ S.M.om := by rw [S.om_eq]; exact hζ
  exact this

/-- At a positive stage `γ ∈ M ∩ α`, `h` lists exactly the nodes of `M` at `γ`, has height `η`
and carries exactly the colors of `M` on `D_{<γ}`. -/
theorem h_pos {γ : Th} (h0 : ¬ γ.IsZero) (hγα : (γ : WithTop Th) < S.α) (hγM : γ ∈ S.M.lay) :
    (S.h γ).listed = {t | t ∈ S.M.nod ∧ t ∈ D γ} ∧ (S.h γ).height = S.η ∧
      (S.h γ).colors = {F | F ∈ S.M.codes ∧ Layers.ColorOK γ F} := by
  have hγs : (γ : WithTop Th) < (γ.succ : WithTop Th) := Th.coe_lt_coe.2 (Th.lt_succ γ)
  have hlev : (γ.succ : WithTop Th) ≤ S.α := Th.succ_le_of_coe_lt hγα
  have hheight : ∀ ζ < S.η, ∃ i, ζ < (S.g i γ).height := by
    intro ζ hζ
    have hd : (qHeight [Obj.lay (γ : WithTop Th), Obj.om ζ]).Dense := by
      intro q hq
      obtain ⟨k, hk⟩ := Om1.exists_gt (Set.countable_singleton ζ)
      obtain ⟨q', hq'q, hq'h⟩ := Layers.exists_raise h0 hγs hq k
      exact ⟨q', (), hq'q, lt_of_lt_of_le (hk ζ rfl) hq'h, Set.countable_empty⟩
    obtain ⟨i, w, hi⟩ := S.meets_unit (S.kinds (by simp [kindsH]))
      (S.M.mem2 hγM (S.om_mem hζ)) hlev hd
    refine ⟨i, ?_⟩
    have hi' : ζ < (Cond.res (S.g i) (γ.succ : WithTop Th) γ).height := hi
    simpa [Cond.res, hγs] using hi'
  obtain ⟨i₀, hi₀⟩ := hheight Om1.zero (by rw [← Set.mem_Iio, ← S.om_eq]; exact S.M.zero_mem_om)
  have hne : ∃ i, S.g i γ ≠ Datum.empty := ⟨i₀, fun h => by
    rw [h] at hi₀
    exact absurd hi₀ (not_lt.2 (Om1.zero_le _))⟩
  rw [S.h_apply]
  refine ⟨?_, ?_, ?_⟩
  · ext t
    constructor
    · intro ht
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ht
      have hi : t ∈ (S.g i γ).listed := hi
      have hgi : S.g i γ ≠ Datum.empty := fun h => by rw [h] at hi; exact hi
      exact ⟨S.g_objs hgi (Or.inl (Or.inl (Or.inl ⟨t, hi, rfl⟩))),
        (entry_facts (S.good.mem i) γ).1 hi⟩
    · rintro ⟨htM, htD⟩
      have hl : t.layer = γ := layer_of_mem_D htD
      have hd : (qList [Obj.node t]).Dense := by
        intro q hq
        have hq0 : q ∈ Cs (γ.succ : WithTop Th) := by rw [← hl]; exact hq
        obtain ⟨q', hq'q, hq'⟩ := Layers.exists_list h0 hγs hq0 htD
        have hq'q' : Cle (t.layer.succ : WithTop Th) q' q := by rw [hl]; exact hq'q
        refine ⟨q', (), hq'q', ?_, Set.countable_empty⟩
        show t ∈ (q' t.layer).listed
        rw [hl]
        exact hq'
      obtain ⟨i, w, hi⟩ := S.meets_unit (S.kinds (by simp [kindsH])) (S.M.mem1 htM)
        (by show (t.layer.succ : WithTop Th) ≤ S.α; rw [hl]; exact hlev) hd
      have hi' : t ∈ (Cond.res (S.g i) (t.layer.succ : WithTop Th) t.layer).listed := hi
      rw [hl] at hi'
      simp only [Cond.res, hγs, ite_true] at hi'
      exact Set.mem_iUnion.2 ⟨i, hi'⟩
  · exact S.sup_eq_eta (fun i => S.g_height_lt i γ) hheight
  · ext F
    constructor
    · intro hF
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hF
      have hi : F ∈ (S.g i γ).colors := hi
      have hgi : S.g i γ ≠ Datum.empty := fun h => by rw [h] at hi; exact hi
      have hf := (entry_facts (S.good.mem i) γ).2.2.2 F hi
      have hs := ((S.good.mem i).1.2 γ).2.2.2.2 F hi
      exact ⟨S.g_objs hgi (Or.inl (Or.inr ⟨F, hi, rfl⟩)), hf.1, hf.2, hs.1, hs.2⟩
    · rintro ⟨hFM, hA⟩
      have hd : (qColor [Obj.lay (γ : WithTop Th), Obj.ccode F]).Dense := by
        intro q hq
        obtain ⟨q', hq'q, hq'⟩ := Layers.exists_color h0 hγs hq hA
        exact ⟨q', (), hq'q, hq', Set.countable_empty⟩
      obtain ⟨i, w, hi⟩ := S.meets_unit (S.kinds (by simp [kindsH])) (S.M.mem2 hγM hFM) hlev hd
      have hi' : F ∈ (Cond.res (S.g i) (γ.succ : WithTop Th) γ).colors := hi
      simp only [Cond.res, hγs, ite_true] at hi'
      exact Set.mem_iUnion.2 ⟨i, hi'⟩

/-- The point codes written by `h` are in `M`. -/
theorem h_seq_mem {γ : Th} {t : Node} {ξ : Om1} {y : PCode}
    (h : (S.h γ).seq t ξ = some y) : y ∈ S.M.pcodes := by
  rw [S.h_apply] at h
  simp only [Datum.iUnion] at h
  split_ifs at h with hex
  · have hgi : S.g (Nat.find hex) γ ≠ Datum.empty := by
      intro he
      have := Nat.find_spec hex
      rw [he] at this
      exact this rfl
    exact S.g_objs hgi (Or.inr ⟨t, ξ, y, h, rfl⟩)

/-! ### The cuts -/

theorem hc_apply (ℓ : WithTop Th) (ξ : Th) :
    S.hc ℓ ξ = if S.h ξ = Datum.empty then Datum.empty else Datum.cut (S.J ℓ) (S.h ξ) := rfl

/-- Cutting an entry of a condition of `C_α` at the stage `ξ` only depends on `J ∩ D_{≤ξ}`. -/
theorem datum_cut_congr {α : WithTop Th} {p : Cond} (hp : p ∈ Cs α) (ξ : Th)
    {J J' : Set Node} (hJ : ∀ n ∈ Dlt (ξ.succ : WithTop Th), n ∈ J ↔ n ∈ J') :
    Datum.cut J (p ξ) = Datum.cut J' (p ξ) := by
  obtain ⟨hl, hs, -, hF⟩ := entry_facts hp ξ
  have hD : ∀ n ∈ D ξ, n ∈ J ↔ n ∈ J' := fun n hn => hJ n (D_subset_Dlt_succ ξ hn)
  have hDlt : ∀ n ∈ Dlt (ξ : WithTop Th), n ∈ J ↔ n ∈ J' := fun n hn =>
    hJ n (Dlt_mono (Th.coe_le_coe.2 (Th.lt_succ ξ).le) hn)
  refine Datum.ext' ?_ rfl ?_ ?_
  · ext n
    simp only [Datum.cut, Set.mem_inter_iff]
    exact ⟨fun h => ⟨h.1, (hD n (hl h.1)).1 h.2⟩, fun h => ⟨h.1, (hD n (hl h.1)).2 h.2⟩⟩
  · intro t ζ
    simp only [Datum.cut]
    by_cases hn : (p ξ).seq t ζ = none
    · simp [hn]
    · have := hD t (hl (hs t ζ hn).1)
      by_cases ht : t ∈ J
      · rw [ite_eq_left ht, ite_eq_left (this.1 ht)]
      · rw [ite_eq_right ht, ite_eq_right (fun h => ht (this.2 h))]
  · ext F
    simp only [Datum.cut, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hF', h⟩
      exact ⟨hF', fun n hn => (hDlt n ((hF F hF').2 hn)).1 (h hn)⟩
    · rintro ⟨hF', h⟩
      exact ⟨hF', fun n hn => (hDlt n ((hF F hF').2 hn)).2 (h hn)⟩

theorem Datum.cut_univ (x : Datum) : Datum.cut Set.univ x = x :=
  Datum.ext' (Set.inter_univ _) rfl (fun t ζ => by simp [Datum.cut])
    (by ext F; simp [Datum.cut])

/-- Cutting a condition of `C_α` below `β ≤ α` only depends on `J ∩ D_{<β}`. -/
theorem cut_res_congr {α β : WithTop Th} {p : Cond} (hp : p ∈ Cs α)
    {J J' : Set Node} (hJ : ∀ n ∈ Dlt β, n ∈ J ↔ n ∈ J') :
    Cond.res (Cond.cut p J) β = Cond.res (Cond.cut p J') β := by
  funext ξ
  simp only [Cond.res, Cond.cut]
  split_ifs with h1 h2
  · rfl
  · exact datum_cut_congr hp ξ fun n hn => hJ n (Dlt_mono (Th.succ_le_of_coe_lt h1) hn)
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
    rw [datum_cut_congr hp ξ (J := J) (J' := Set.univ) fun n hn =>
      ⟨fun _ => trivial, fun _ => hJ (Dlt_mono (Th.succ_le_of_coe_lt hξ) hn)⟩, Datum.cut_univ]

theorem cut_res_comm (p : Cond) (J : Set Node) (β : WithTop Th) :
    Cond.cut (Cond.res p β) J = Cond.res (Cond.cut p J) β := by
  funext ξ
  by_cases h : (ξ : WithTop Th) < β
  · simp only [Cond.res, Cond.cut, ite_eq_left h]
  · simp only [Cond.res, Cond.cut, ite_eq_right h, ite_true]

/-- `h^α = h`. -/
theorem hc_top : S.hc S.α = S.h := cut_eq_self S.h_mem Set.subset_union_right

theorem J_mono {ν ℓ : WithTop Th} (h : ν ≤ ℓ) : S.J ν ⊆ S.J ℓ :=
  Set.union_subset_union_right _ (Dlt_mono h)

theorem I_subset_J (ℓ : WithTop Th) : S.I ⊆ S.J ℓ := Set.subset_union_left

theorem J_down (ℓ : WithTop Th) : DownClosed (S.J ℓ) := DownClosed.union S.I_down (Dlt_downClosed ℓ)

/-- The successor of a cut below `α` is a cut. -/
theorem succ_cut {b : Th} (hb : S.IsCut b) (hbα : (b : WithTop Th) < S.α) :
    S.IsCut (b.succ : WithTop Th) :=
  ⟨Th.succ_le_of_coe_lt hbα, S.M.succ_mem hb.2⟩

theorem cuts_countable : {ξ : WithTop Th | S.IsCut ξ}.Countable :=
  (S.M.countable.preimage fun _ _ h => Obj.lay.inj h).mono fun _ hξ => hξ.2

theorem zero_cut : S.IsCut (Th.zero : WithTop Th) :=
  ⟨by
    cases h : S.α with
    | top => exact le_top
    | coe a => exact Th.coe_le_coe.2 (Th.zero_le a), S.M.zero_mem_lay⟩

theorem alpha_cut : S.IsCut S.α := ⟨le_rfl, S.α_mem⟩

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

theorem copyClosed_inter {I : Set Node} (hI : CopyClosed I) (γ : WithTop Th) :
    CopyClosed (I ∩ Dlt γ) := by
  intro ξ j i i' h h'
  refine ⟨hI ξ j i i' h.1 h', ?_⟩
  obtain ⟨η, hη, hn⟩ := h.2
  have : η = ξ := (layer_of_mem_D hn).symm
  subst this
  exact ⟨η, hη, h'⟩

/-- The setting restricted to a cut `γ`: length `γ`, `I ∩ D_{<γ}`, the same model, `g_i|γ`. -/
def restrict (γ : WithTop Th) (hγ : S.IsCut γ) : Setting 𝒬 where
  α := γ
  I := S.I ∩ Dlt γ
  I_sub := Set.inter_subset_right
  I_down := DownClosed.inter S.I_down (Dlt_downClosed γ)
  I_copy := copyClosed_inter S.I_copy γ
  M := S.M
  α_mem := hγ.2
  I_mem := S.M.nset_inter_mem S.I_mem hγ.2
  g := fun i => Cond.res (S.g i) γ
  good := S.restrict_good γ hγ
  kinds := S.kinds

@[simp] theorem restrict_α (γ : WithTop Th) (hγ : S.IsCut γ) : (S.restrict γ hγ).α = γ := rfl

@[simp] theorem restrict_I (γ : WithTop Th) (hγ : S.IsCut γ) :
    (S.restrict γ hγ).I = S.I ∩ Dlt γ := rfl

@[simp] theorem restrict_M (γ : WithTop Th) (hγ : S.IsCut γ) : (S.restrict γ hγ).M = S.M := rfl

@[simp] theorem restrict_η (γ : WithTop Th) (hγ : S.IsCut γ) : (S.restrict γ hγ).η = S.η := rfl

@[simp] theorem restrict_g (γ : WithTop Th) (hγ : S.IsCut γ) (i : ℕ) :
    (S.restrict γ hγ).g i = Cond.res (S.g i) γ := rfl

/-- `h|γ` is the `h` of the restricted setting. -/
theorem restrict_h (γ : WithTop Th) (hγ : S.IsCut γ) : (S.restrict γ hγ).h = Cond.res S.h γ := by
  funext ξ
  show Cond.glb (fun i => Cond.res (S.g i) γ) ξ = Cond.res (Cond.glb S.g) γ ξ
  by_cases h : (ξ : WithTop Th) < γ
  · simp only [Cond.glb_apply, Cond.res, ite_eq_left h]
  · simp only [Cond.glb_apply, Cond.res, ite_eq_right h]
    exact Datum.iUnion_empty

/-- `h^λ|γ` is the cut `min λ γ` of the restricted setting. -/
theorem restrict_hc (γ : WithTop Th) (hγ : S.IsCut γ) (ℓ : WithTop Th) :
    (S.restrict γ hγ).hc (min ℓ γ) = Cond.res (S.hc ℓ) γ := by
  show Cond.cut (S.restrict γ hγ).h ((S.I ∩ Dlt γ) ∪ Dlt (min ℓ γ)) =
    Cond.res (Cond.cut S.h (S.I ∪ Dlt ℓ)) γ
  rw [restrict_h, cut_res_comm]
  refine cut_res_congr S.h_mem fun n hn => ?_
  obtain ⟨η, hη, hnη⟩ := hn
  constructor
  · rintro (⟨hI, -⟩ | hm)
    · exact Or.inl hI
    · exact Or.inr (Dlt_mono (min_le_left ℓ γ) hm)
  · rintro (hI | hm)
    · exact Or.inl ⟨hI, η, hη, hnη⟩
    · exact Or.inr ((mem_Dlt_iff hnη).2 (lt_min ((mem_Dlt_iff hnη).1 hm) hη))

theorem restrict_isCut (γ : WithTop Th) (hγ : S.IsCut γ) {ℓ : WithTop Th} (hℓ : S.IsCut ℓ)
    (hℓγ : ℓ ≤ γ) : (S.restrict γ hγ).IsCut ℓ := ⟨hℓγ, hℓ.2⟩

theorem restrict_J (γ : WithTop Th) (hγ : S.IsCut γ) {ℓ : WithTop Th} (hℓγ : ℓ ≤ γ) :
    (S.restrict γ hγ).J ℓ = S.J ℓ ∩ Dlt γ := by
  show (S.I ∩ Dlt γ) ∪ Dlt ℓ = (S.I ∪ Dlt ℓ) ∩ Dlt γ
  rw [Set.union_inter_distrib_right, Set.inter_eq_left.2 (Dlt_mono hℓγ)]

end Setting

end

end Comp

end OCA
