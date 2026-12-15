import OCA.One.Count
import OCA.Construction.Tables

/-!
# §7: the set `W`, `κ = W ∩ θ` and `I = W ∩ D_{<θ}`

`W` is taken as in the proof of Lemma 4.3: a set of atoms (nodes and stages) of size at most `μ`, built in
`ω₁` steps; an object belongs to `W` when all its nodes and stages are atoms of `W`, so `W` is
closed under countable sequences automatically.  Each step adds the predecessors, the stage and
all copies of every node, all smaller stages and the successor of every stage, and, for every
parameter `(b, E)` (a condition and a sequence of colors using only atoms of the current set), the
atoms of a chosen witness `(r, y)` of the existential statement (19) of the proof of
Proposition 7.1. We do this for every table in a given family of cardinality at most `μ`.
Each step still has size at most `μ`. Every countable set of parameters occurs at one step, so
the resulting set is closed under all the witness functions simultaneously.
-/

namespace OCA

open Cardinal OCA.Count

noncomputable section

namespace One

/-! ## Closing a set under a step function along `ω₁` -/

section Chain

variable {U : Type} (S0 : Set U) (Φ : Set U → Set U)

/-- The `ω₁`-chain: `chain i = S0 ∪ ⋃_{j < i} Φ (chain j)`. -/
def chain : Om1 → Set U :=
  (wellFounded_lt (α := Om1)).fix fun i IH =>
    S0 ∪ ⋃ (j : Om1) (h : j ∈ Set.Iio i), Φ (IH j h)

theorem chain_eq (i : Om1) :
    chain S0 Φ i = S0 ∪ ⋃ (j : Om1) (_ : j ∈ Set.Iio i), Φ (chain S0 Φ j) :=
  WellFounded.fix_eq _ _ _

/-- The closure. -/
def closure : Set U := ⋃ i, chain S0 Φ i

variable {S0 Φ}

theorem S0_sub_chain (i : Om1) : S0 ⊆ chain S0 Φ i := by
  rw [chain_eq]
  exact Set.subset_union_left

theorem step_sub_chain {j i : Om1} (h : j < i) : Φ (chain S0 Φ j) ⊆ chain S0 Φ i := by
  rw [chain_eq S0 Φ i]
  exact Set.subset_union_of_subset_right
    (Set.subset_iUnion₂ (s := fun j (_ : j ∈ Set.Iio i) => Φ (chain S0 Φ j)) j h) _

theorem chain_mono (hΦ : ∀ S, S ⊆ Φ S) {j i : Om1} (h : j ≤ i) :
    chain S0 Φ j ⊆ chain S0 Φ i := by
  rcases h.lt_or_eq with h | rfl
  · exact (hΦ _).trans (step_sub_chain h)
  · exact Set.Subset.refl _

theorem chain_sub_closure (i : Om1) : chain S0 Φ i ⊆ closure S0 Φ :=
  Set.subset_iUnion (fun i => chain S0 Φ i) i

theorem S0_sub_closure : S0 ⊆ closure S0 Φ :=
  (S0_sub_chain Om1.zero).trans (chain_sub_closure _)

theorem exists_chain_of_countable (hΦ : ∀ S, S ⊆ Φ S) {C : Set U} (hC : C.Countable)
    (hCW : C ⊆ closure S0 Φ) : ∃ i, C ⊆ chain S0 Φ i := by
  have := hC.to_subtype
  choose f hf using fun c : C => Set.mem_iUnion.1 (hCW c.2)
  obtain ⟨k, hk⟩ := Om1.exists_gt (Set.countable_range f)
  exact ⟨k, fun c hc => chain_mono hΦ (hk _ ⟨⟨c, hc⟩, rfl⟩).le (hf ⟨c, hc⟩)⟩

theorem step_sub_closure (i : Om1) : Φ (chain S0 Φ i) ⊆ closure S0 Φ := by
  obtain ⟨k, hk⟩ := Om1.exists_gt (Set.countable_singleton i)
  exact (step_sub_chain (hk i rfl)).trans (chain_sub_closure k)

/-- Whatever one step adds to a set containing a countable part of the closure lies in the
closure. -/
theorem step_closed (hΦ : ∀ S, S ⊆ Φ S) {C : Set U} (hC : C.Countable)
    (hCW : C ⊆ closure S0 Φ) : ∃ S, C ⊆ S ∧ S ⊆ closure S0 Φ ∧ Φ S ⊆ closure S0 Φ := by
  obtain ⟨i, hi⟩ := exists_chain_of_countable hΦ hC hCW
  exact ⟨chain S0 Φ i, hi, chain_sub_closure i, step_sub_closure i⟩

theorem mk_chain_le {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (h0 : #S0 ≤ κ)
    (hΦc : ∀ S : Set U, #S ≤ κ → #(Φ S) ≤ κ) (i : Om1) : #(chain S0 Φ i) ≤ κ := by
  induction i using WellFoundedLT.induction with
  | _ i IH =>
  rw [chain_eq]
  refine (mk_union_le _ _).trans (add_le_of_le hκ h0 ?_)
  refine (mk_biUnion_le _ _).trans (mul_le_of_le hκ ?_ ?_)
  · exact (le_aleph0_iff_set_countable.2 (Om1.countable_Iio i)).trans hκ
  · exact ciSup_le' fun j => hΦc _ (IH j.1 j.2)

theorem mk_closure_le {κ : Cardinal.{0}} (hκ1 : ℵ₁ ≤ κ) (h0 : #S0 ≤ κ)
    (hΦc : ∀ S : Set U, #S ≤ κ → #(Φ S) ≤ κ) : #(closure S0 Φ) ≤ κ := by
  have hκ := aleph0_le_of_aleph_one_le hκ1
  refine (mk_iUnion_le _).trans (mul_le_of_le hκ (Om1.mk_eq ▸ hκ1) ?_)
  exact ciSup_le' fun i => mk_chain_le hκ h0 hΦc i

end Chain

/-! ## Atoms -/

/-- The nodes among a set of atoms. -/
def atN (S : Set (Node ⊕ Th)) : Set Node := Sum.inl ⁻¹' S

/-- The stages among a set of atoms. -/
def atL (S : Set (Node ⊕ Th)) : Set Th := Sum.inr ⁻¹' S

theorem mk_atN_le (S : Set (Node ⊕ Th)) : #(atN S) ≤ #S :=
  mk_preimage_of_injective _ _ Sum.inl_injective

theorem mk_atL_le (S : Set (Node ⊕ Th)) : #(atL S) ≤ #S :=
  mk_preimage_of_injective _ _ Sum.inr_injective

theorem mk_Iio_Th_le (ξ : Th) : #(Set.Iio ξ) ≤ μc := by
  have h := mk_Iio_lt ξ (by rw [mk_Th]; exact (Ordinal.type_toType _).symm)
  rw [mk_Th] at h
  exact Order.lt_succ_iff.1 h

theorem mk_predDec_le (j : Dl) : #(predDec j) ≤ μc := by
  unfold predDec
  split
  · next h => exact (Classical.choose h).2
  · simp

theorem mk_pred_le (n : Node) : #n.pred ≤ μc := by
  cases n with
  | cohen i => simp [Node.pred]
  | node γ j i => exact mk_predDec_le j

/-- The copies of a node (itself for a Cohen node). -/
def copiesOf : Node → Set Node
  | .cohen i => {Node.cohen i}
  | .node γ j _ => Set.range (Node.node γ j)

theorem mk_copiesOf_le (n : Node) : #(copiesOf n) ≤ μc := by
  cases n with
  | cohen i =>
    exact (mk_singleton _).le.trans (one_le_aleph0.trans aleph0_le_μc)
  | node γ j i => exact mk_range_le.trans (Om1.mk_eq ▸ aleph_one_le_μc)

theorem mem_copiesOf (γ : Th) (j : Dl) (i i' : Om1) : Node.node γ j i' ∈ copiesOf (Node.node γ j i) :=
  ⟨i', rfl⟩

/-! ## The Skolem function for (19) -/

/-- A table of conditions and point codes representing a name for a set of vertices. -/
abbrev Table := Set (PP × PCode)


/-- `⋀_j y ∉ E_j` in `ℙ`. -/
def avoidP (y : PCode) (E : ℕ → CCode) : RO PP :=
  ⨅ j, (memF (P := PP) wordAtom (E j) (fun _ => codeBits y)).valᶜ

/-- Below each condition, one can realize a vertex of the table outside any given
countable family of unary colors. -/
def Uncolorable (𝒳 : Table) : Prop :=
  ∀ c₀ : PP, ∀ E : ℕ → CCode, (∀ j, UnaryColor (E j)) →
    ∃ c ≤ c₀, ∃ e ∈ 𝒳, c ≤ e.1 ∧ c ⊩ avoidP e.2 E

/-- The same assertion below a specified condition. -/
def UncolorableBelow (𝒳 : Table) (p : PP) : Prop :=
  ∀ c₀ ≤ p, ∀ E : ℕ → CCode, (∀ j, UnaryColor (E j)) →
    ∃ c ≤ c₀, ∃ e ∈ 𝒳, c ≤ e.1 ∧ c ⊩ avoidP e.2 E

/-- The parameters `(b, E)` using only the given atoms. -/
def Params (A : Set Node) (L : Set Th) : Set (Cond × (ℕ → CCode)) := condOn A L ×ˢ seqOn A

theorem mk_Params_le {A : Set Node} (hA : #A ≤ μc) {L : Set Th} (hL : #L ≤ μc) :
    #(Params A L) ≤ μc :=
  mk_prodSet_le aleph0_le_μc (mk_condOn_le aleph_one_le_μc μc_power_aleph0 hA hL)
    (mk_seqOn_le aleph_one_le_μc μc_power_aleph0 hA)

/-- The existential statement (19) with witness `(r, y)`: `r ≤ b` in `C_θ`, `y` a point code
on actual nodes, and `r ⊩_{C_θ} 1_{S_θ} ⊩ y ∈ X(𝒳) ∖ ⋃_j E_j`. -/
def SkGood (𝒳 : Table) (x : Cond × (ℕ → CCode)) (w : Cond × PCode) : Prop :=
  w.1 ∈ Cs ⊤ ∧ Cle ⊤ w.1 x.1 ∧ w.2.Ctbl ∧ (∀ v ∈ w.2.words, v.Fin) ∧ w.2.nodes ⊆ Dlt ⊤ ∧
    ∀ z : PP, Cle ⊤ z.val.1 w.1 → z ⊩ tableMem 𝒳 (codeBits w.2) ⊓ avoidP w.2 x.2

/-- The atoms of a witness. -/
def witAtoms (w : Cond × PCode) : Set (Node ⊕ Th) :=
  Sum.inl '' (w.1.nodes ∪ w.2.nodes) ∪ Sum.inr '' w.1.supp

open Classical in
/-- The atoms of the chosen witness. -/
def skAtoms (𝒳 : Table) (x : Cond × (ℕ → CCode)) : Set (Node ⊕ Th) :=
  if h : ∃ w, SkGood 𝒳 x w then witAtoms (Classical.choose h) else ∅

theorem witAtoms_countable {𝒳 : Table} {x : Cond × (ℕ → CCode)} {w : Cond × PCode}
    (hw : SkGood 𝒳 x w) : (witAtoms w).Countable := by
  have hp : w.1.Small := hw.1.1
  exact (((cond_nodes_countable hp).union (pcode_nodes_countable hw.2.2.1 hw.2.2.2.1)).image _).union
    (hp.1.image _)

/-! ## The construction of `W` -/

/-- The initial atoms: the stage `0`. -/
def initW : Set (Node ⊕ Th) := {Sum.inr Th.zero}

/-- One closure step. -/
def stepW (𝒜 : Set Table) (S : Set (Node ⊕ Th)) : Set (Node ⊕ Th) :=
  S ∪ (⋃ n ∈ atN S, (Sum.inl '' (n.pred ∪ copiesOf n) ∪ {Sum.inr n.layer})) ∪
    (⋃ ξ ∈ atL S, (Sum.inr '' Set.Iio ξ ∪ {Sum.inr ξ.succ})) ∪
    ⋃ 𝒳 ∈ 𝒜, ⋃ x ∈ Params (atN S) (atL S), skAtoms 𝒳 x

theorem sub_stepW (𝒜 : Set Table) (S : Set (Node ⊕ Th)) : S ⊆ stepW 𝒜 S :=
  fun _ h => Or.inl (Or.inl (Or.inl h))

/-- `W`. -/
def Wset (𝒜 : Set Table) : Set (Node ⊕ Th) := closure initW (stepW 𝒜)

section W

variable {𝒜 : Set Table}

theorem mk_stepW_le (h𝒜 : #𝒜 ≤ μc) (S : Set (Node ⊕ Th)) (hS : #S ≤ μc) : #(stepW 𝒜 S) ≤ μc := by
  have hκ := aleph0_le_μc
  have hN := (mk_atN_le S).trans hS
  have hL := (mk_atL_le S).trans hS
  have h1 : (1 : Cardinal) ≤ μc := one_le_aleph0.trans hκ
  refine (mk_union_le _ _).trans (add_le_of_le hκ ((mk_union_le _ _).trans (add_le_of_le hκ
    ((mk_union_le _ _).trans (add_le_of_le hκ hS ?_)) ?_)) ?_)
  · refine (mk_biUnion_le _ _).trans (mul_le_of_le hκ hN (ciSup_le' fun n => ?_))
    refine (mk_union_le _ _).trans (add_le_of_le hκ (mk_image_le.trans ?_)
      ((mk_singleton _).le.trans h1))
    exact (mk_union_le _ _).trans (add_le_of_le hκ (mk_pred_le _) (mk_copiesOf_le _))
  · refine (mk_biUnion_le _ _).trans (mul_le_of_le hκ hL (ciSup_le' fun ξ => ?_))
    exact (mk_union_le _ _).trans (add_le_of_le hκ (mk_image_le.trans (mk_Iio_Th_le _))
      ((mk_singleton _).le.trans h1))
  · refine (mk_biUnion_le _ _).trans (mul_le_of_le hκ h𝒜 (ciSup_le' fun _ => ?_))
    refine (mk_biUnion_le _ _).trans (mul_le_of_le hκ (mk_Params_le hN hL) (ciSup_le' fun x => ?_))
    unfold skAtoms
    split
    · next h =>
      exact (le_aleph0_iff_set_countable.2
        (witAtoms_countable (Classical.choose_spec h))).trans hκ
    · simp

theorem mk_Wset_le (h𝒜 : #𝒜 ≤ μc) : #(Wset 𝒜) ≤ μc :=
  mk_closure_le aleph_one_le_μc ((mk_singleton _).le.trans (one_le_aleph0.trans aleph0_le_μc))
    (mk_stepW_le h𝒜)

theorem mk_atN_Wset_le (h𝒜 : #𝒜 ≤ μc) : #(atN (Wset 𝒜)) ≤ μc := (mk_atN_le _).trans (mk_Wset_le h𝒜)

theorem mk_atL_Wset_le (h𝒜 : #𝒜 ≤ μc) : #(atL (Wset 𝒜)) ≤ μc := (mk_atL_le _).trans (mk_Wset_le h𝒜)

theorem Wset_zero : Th.zero ∈ atL (Wset 𝒜) :=
  S0_sub_closure (show Sum.inr Th.zero ∈ initW from rfl)

theorem Wset_node {n : Node} (hn : n ∈ atN (Wset 𝒜)) :
    n.pred ⊆ atN (Wset 𝒜) ∧ copiesOf n ⊆ atN (Wset 𝒜) ∧ n.layer ∈ atL (Wset 𝒜) := by
  obtain ⟨S, hS, -, hΦ⟩ := step_closed (sub_stepW 𝒜) (Set.countable_singleton (Sum.inl n))
    (Set.singleton_subset_iff.2 hn)
  have hnS : n ∈ atN S := hS rfl
  have hsub : Sum.inl '' (n.pred ∪ copiesOf n) ∪ {Sum.inr n.layer} ⊆ stepW 𝒜 S := fun a ha =>
    Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.2 ⟨n, hnS, ha⟩)))
  exact ⟨fun m hm => hΦ (hsub (Or.inl ⟨m, Or.inl hm, rfl⟩)),
    fun m hm => hΦ (hsub (Or.inl ⟨m, Or.inr hm, rfl⟩)), hΦ (hsub (Or.inr rfl))⟩

theorem Wset_layer {ξ : Th} (hξ : ξ ∈ atL (Wset 𝒜)) :
    Set.Iio ξ ⊆ atL (Wset 𝒜) ∧ ξ.succ ∈ atL (Wset 𝒜) := by
  obtain ⟨S, hS, -, hΦ⟩ := step_closed (sub_stepW 𝒜) (Set.countable_singleton (Sum.inr ξ))
    (Set.singleton_subset_iff.2 hξ)
  have hξS : ξ ∈ atL S := hS rfl
  have hsub : Sum.inr '' Set.Iio ξ ∪ {Sum.inr ξ.succ} ⊆ stepW 𝒜 S := fun a ha =>
    Or.inl (Or.inr (Set.mem_iUnion₂.2 ⟨ξ, hξS, ha⟩))
  exact ⟨fun η hη => hΦ (hsub (Or.inl ⟨η, hη, rfl⟩)), hΦ (hsub (Or.inr rfl))⟩

/-- The atoms of a parameter. -/
def paramAtoms (x : Cond × (ℕ → CCode)) : Set (Node ⊕ Th) :=
  Sum.inl '' (x.1.nodes ∪ ⋃ j, (x.2 j).nodes) ∪ Sum.inr '' x.1.supp

theorem paramAtoms_countable {A : Set Node} {L : Set Th} {x : Cond × (ℕ → CCode)}
    (hx : x ∈ Params A L) : (paramAtoms x).Countable := by
  obtain ⟨⟨hp, -, -⟩, hE⟩ := hx
  exact (((cond_nodes_countable hp).union
    (Set.countable_iUnion fun j => ccode_nodes_countable (hE j).1 (hE j).2.1)).image _).union
    (hp.1.image _)

theorem paramAtoms_sub {S : Set (Node ⊕ Th)} {x : Cond × (ℕ → CCode)}
    (hx : x ∈ Params (atN S) (atL S)) : paramAtoms x ⊆ S := by
  obtain ⟨⟨-, hpN, hpL⟩, hE⟩ := hx
  rintro a (⟨n, (hn | hn), rfl⟩ | ⟨ξ, hξ, rfl⟩)
  · exact hpN hn
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hn
    exact (hE j).2.2 hj
  · exact hpL hξ

theorem mem_Params_of_sub {S T : Set (Node ⊕ Th)} {x : Cond × (ℕ → CCode)}
    (hx : x ∈ Params (atN S) (atL S)) (hT : paramAtoms x ⊆ T) : x ∈ Params (atN T) (atL T) := by
  obtain ⟨⟨hp, -, -⟩, hE⟩ := hx
  refine ⟨⟨hp, fun n hn => hT (Or.inl ⟨n, Or.inl hn, rfl⟩),
    fun ξ hξ => hT (Or.inr ⟨ξ, hξ, rfl⟩)⟩,
    fun j => ⟨(hE j).1, (hE j).2.1, fun n hn =>
      hT (Or.inl ⟨n, Or.inr (Set.mem_iUnion.2 ⟨j, hn⟩), rfl⟩)⟩⟩

/-- Closure of `W` under the Skolem function. -/
theorem Wset_skolem {𝒳 : Table} (h𝒳 : 𝒳 ∈ 𝒜) {x : Cond × (ℕ → CCode)}
    (hx : x ∈ Params (atN (Wset 𝒜)) (atL (Wset 𝒜)))
    (hex : ∃ w, SkGood 𝒳 x w) : ∃ w, SkGood 𝒳 x w ∧ witAtoms w ⊆ Wset 𝒜 := by
  obtain ⟨S, hS, -, hΦ⟩ := step_closed (sub_stepW 𝒜) (paramAtoms_countable hx)
    (paramAtoms_sub hx)
  have hxS := mem_Params_of_sub hx hS
  refine ⟨Classical.choose hex, Classical.choose_spec hex, fun a ha => hΦ ?_⟩
  refine Or.inr (Set.mem_iUnion₂.2 ⟨𝒳, h𝒳, Set.mem_iUnion₂.2 ⟨x, hxS, ?_⟩⟩)
  unfold skAtoms
  rw [dite_eq_left hex]
  exact ha

theorem witAtoms_sub {w : Cond × PCode} {S : Set (Node ⊕ Th)} (h : witAtoms w ⊆ S) :
    w.1.nodes ⊆ atN S ∧ w.2.nodes ⊆ atN S ∧ w.1.supp ⊆ atL S :=
  ⟨fun n hn => h (Or.inl ⟨n, Or.inl hn, rfl⟩), fun n hn => h (Or.inl ⟨n, Or.inr hn, rfl⟩),
    fun ξ hξ => h (Or.inr ⟨ξ, hξ, rfl⟩)⟩

/-! ## The stage `κ` -/

theorem exists_kappa (h𝒜 : #𝒜 ≤ μc) : ∃ κ : Th, atL (Wset 𝒜) = Set.Iio κ ∧ Th.zero < κ := by
  set L := atL (Wset 𝒜) with hL
  have hne : (Lᶜ).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    have h1 := mk_atL_Wset_le h𝒜
    rw [← hL, h, mk_univ, mk_Th] at h1
    exact absurd h1 (not_le.2 (Order.lt_succ_of_not_isMax (not_isMax μc)))
  obtain ⟨κ, hκ, hmin⟩ := (wellFounded_lt (α := Th)).has_min _ hne
  have hIio : L = Set.Iio κ := by
    ext ξ
    constructor
    · intro hξ
      by_contra hlt
      rcases (not_lt.1 (show ¬ ξ < κ from hlt)).lt_or_eq with h | h
      · exact hκ ((Wset_layer hξ).1 h)
      · exact hκ (h ▸ hξ)
    · intro hξ
      by_contra hn
      exact hmin ξ hn hξ
  refine ⟨κ, hIio, ?_⟩
  have : Th.zero ∈ L := Wset_zero
  rw [hIio] at this
  exact this

end W

end One

end

end OCA
