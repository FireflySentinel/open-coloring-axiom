import OCA.Sec7.Count

/-!
# PROOF.md §7: the set `W` (closure of a set of atoms under explicit functions)

`W` is a set of atoms (nodes and layers) of size `μ`, built in `ω₁` steps.  Each step adds the
predecessors and the layer of every node, all smaller layers and the successor of every layer, and,
for every parameter `(h, s, E)` (a condition, a finite word and a sequence of color codes, all
using only atoms of the current set), the atoms of a chosen entry of `𝒳` witnessing the
existential statement used at the end of the proof of Lemma 8, when such an entry exists.  An
object belongs to `W` when all its nodes and layers are atoms of `W`; countable closedness is then
automatic, and closure under the Skolem function follows because every countable set of atoms
appears at some step.
-/

namespace OCA

open Cardinal OCA.Count

noncomputable section

namespace Sec7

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

/-- Closure property: whatever one step adds to a set containing a countable part of the closure
lies in the closure. -/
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

/-! ## Layer ranks -/

theorem rank_lt_rank' {ξ η : Th} : ξ.rank < η.rank ↔ ξ < η :=
  Ordinal.typein_lt_typein (α := θc.ord.ToType) (· < ·)

theorem rank_ofRank' (o : Ordinal.{0}) (h : o < θc.ord) : (Th.ofRank o h).rank = o :=
  Ordinal.typein_enum _ _

theorem rank_zero' : Th.zero.rank = 0 := rank_ofRank' _ _

theorem rank_succ' (γ : Th) : γ.succ.rank = Order.succ γ.rank := rank_ofRank' _ _

/-! ## Atoms -/

/-- The nodes among a set of atoms. -/
def atN (S : Set (Node ⊕ Th)) : Set Node := Sum.inl ⁻¹' S

/-- The layers among a set of atoms. -/
def atL (S : Set (Node ⊕ Th)) : Set Th := Sum.inr ⁻¹' S

theorem mk_atN_le (S : Set (Node ⊕ Th)) : #(atN S) ≤ #S :=
  mk_preimage_of_injective _ _ Sum.inl_injective

theorem mk_atL_le (S : Set (Node ⊕ Th)) : #(atL S) ≤ #S :=
  mk_preimage_of_injective _ _ Sum.inr_injective

theorem atN_mono {S T : Set (Node ⊕ Th)} (h : S ⊆ T) : atN S ⊆ atN T := fun _ hx => h hx

theorem atL_mono {S T : Set (Node ⊕ Th)} (h : S ⊆ T) : atL S ⊆ atL T := fun _ hx => h hx

theorem μc_aleph0 : ℵ₀ ≤ μc := aleph0_le_μc

theorem mk_Iio_Th_le (ξ : Th) : #(Set.Iio ξ) ≤ μc := by
  have h := mk_Iio_lt ξ (by rw [mk_Th]; exact (Ordinal.type_toType _).symm)
  rw [mk_Th] at h
  exact Order.lt_succ_iff.1 h

theorem mk_typeImage_le (j : Dl) : #(typeImage j) ≤ μc := by
  unfold typeImage
  split
  · exact mk_range_le
  · simp

theorem mk_pred_le (n : Node) : #n.pred ≤ μc := by
  cases n with
  | cohen i => simp [Node.pred]
  | parent γ j i => exact mk_typeImage_le j
  | rnode γ j i k =>
    exact (mk_insert_le).trans (add_le_of_le μc_aleph0 (mk_typeImage_le j)
      (one_le_aleph0.trans μc_aleph0))

/-! ## The Skolem function -/

/-- `⋀_j y ∉ E_j` in `ℙ`. -/
def avoidP (y : PCode) (E : ℕ → CCode) : RO PP :=
  ⨅ j, (memF (P := PP) wordAtom (E j) (fun _ => codeBits y)).valᶜ

/-- The parameters of the Skolem function using only the given atoms. -/
def Params (A : Set Node) (L : Set Th) : Set (Cond × Word × (ℕ → CCode)) :=
  condOn A L ×ˢ {w : Word | w.Fin ∧ w.supp ⊆ A} ×ˢ seqOn A

theorem mk_Params_le {A : Set Node} (hA : #A ≤ μc) {L : Set Th} (hL : #L ≤ μc) :
    #(Params A L) ≤ μc :=
  mk_prodSet_le μc_aleph0 (mk_condOn_le aleph_one_le_μc μc_power_aleph0 hA hL)
    (mk_prodSet_le μc_aleph0 (mk_finWords_le aleph_one_le_μc μc_power_aleph0 hA)
      (mk_seqOn_le aleph_one_le_μc μc_power_aleph0 hA))

/-- The atoms of an entry `((p, s), y)` of a table. -/
def entryAtoms (e : PP × PCode) : Set (Node ⊕ Th) :=
  Sum.inl '' (e.1.val.1.nodes ∪ e.1.val.2.supp ∪ e.2.nodes) ∪ Sum.inr '' e.1.val.1.supp

theorem entryAtoms_countable {e : PP × PCode} (he : e.2.Ctbl ∧ ∀ w ∈ e.2.words, w.Fin) :
    (entryAtoms e).Countable := by
  have hp : e.1.val.1.Small := e.1.mem.1.1
  have hs : e.1.val.2.Fin := e.1.mem.2.1
  exact ((((cond_nodes_countable hp).union (word_supp_finite hs).countable).union
    (pcode_nodes_countable he.1 he.2)).image _).union (hp.1.image _)

/-- The existential statement of the end of the proof of Lemma 8, with witness `e`: some
condition below `(h, s)` lies below the pair of `e` and forces its point to avoid all `E_j`. -/
def SkGood (𝒳 : Set (PP × PCode)) (x : Cond × Word × (ℕ → CCode)) (e : PP × PCode) : Prop :=
  e ∈ 𝒳 ∧ ∃ c : PP, Cle ⊤ c.val.1 x.1 ∧ c.val.2 ≤ x.2.1 ∧ c ≤ e.1 ∧ c ⊩ avoidP e.2 x.2.2

open Classical in
/-- The atoms of the chosen witness. -/
def skAtoms (𝒳 : Set (PP × PCode)) (x : Cond × Word × (ℕ → CCode)) : Set (Node ⊕ Th) :=
  if h : ∃ e, SkGood 𝒳 x e then entryAtoms (Classical.choose h) else ∅

/-! ## The construction of `W` -/

/-- An injection of `μ` into the Cohen indices. -/
def cohIdx : Mu ↪ Dl :=
  Classical.choice ((Cardinal.le_def _ _).mp ((Order.le_succ μc).trans θc_lt_δ.le))

/-- The initial atoms: `μ` Cohen nodes and the layer `0`. -/
def initW : Set (Node ⊕ Th) :=
  Sum.inl '' Set.range (fun x : Mu => Node.cohen (cohIdx x)) ∪ {Sum.inr Th.zero}

/-- One closure step. -/
def stepW (𝒳 : Set (PP × PCode)) (S : Set (Node ⊕ Th)) : Set (Node ⊕ Th) :=
  S ∪ (⋃ n ∈ atN S, (Sum.inl '' n.pred ∪ {Sum.inr n.layer})) ∪
    (⋃ ξ ∈ atL S, (Sum.inr '' Set.Iio ξ ∪ {Sum.inr ξ.succ})) ∪
    ⋃ x ∈ Params (atN S) (atL S), skAtoms 𝒳 x

theorem sub_stepW (𝒳 : Set (PP × PCode)) (S : Set (Node ⊕ Th)) : S ⊆ stepW 𝒳 S :=
  fun _ h => Or.inl (Or.inl (Or.inl h))

/-- `W`. -/
def Wset (𝒳 : Set (PP × PCode)) : Set (Node ⊕ Th) := closure initW (stepW 𝒳)

section W

variable {𝒳 : Set (PP × PCode)}

theorem mk_initW_le : #initW ≤ μc :=
  (mk_union_le _ _).trans (add_le_of_le μc_aleph0 (mk_image_le.trans mk_range_le)
    ((mk_singleton _).le.trans (one_le_aleph0.trans μc_aleph0)))

theorem mk_stepW_le (h𝒳 : ∀ e ∈ 𝒳, e.2.Ctbl ∧ ∀ w ∈ e.2.words, w.Fin) (S : Set (Node ⊕ Th))
    (hS : #S ≤ μc) : #(stepW 𝒳 S) ≤ μc := by
  have hκ := μc_aleph0
  have hN := (mk_atN_le S).trans hS
  have hL := (mk_atL_le S).trans hS
  have h1 : (1 : Cardinal) ≤ μc := one_le_aleph0.trans hκ
  refine (mk_union_le _ _).trans (add_le_of_le hκ ((mk_union_le _ _).trans (add_le_of_le hκ
    ((mk_union_le _ _).trans (add_le_of_le hκ hS ?_)) ?_)) ?_)
  · refine (mk_biUnion_le _ _).trans (mul_le_of_le hκ hN (ciSup_le' fun n => ?_))
    exact (mk_union_le _ _).trans (add_le_of_le hκ (mk_image_le.trans (mk_pred_le _))
      ((mk_singleton _).le.trans h1))
  · refine (mk_biUnion_le _ _).trans (mul_le_of_le hκ hL (ciSup_le' fun ξ => ?_))
    exact (mk_union_le _ _).trans (add_le_of_le hκ (mk_image_le.trans (mk_Iio_Th_le _))
      ((mk_singleton _).le.trans h1))
  · refine (mk_biUnion_le _ _).trans (mul_le_of_le hκ (mk_Params_le hN hL) (ciSup_le' fun x => ?_))
    unfold skAtoms
    split
    · next h =>
      exact (le_aleph0_iff_set_countable.2
        (entryAtoms_countable (h𝒳 _ (Classical.choose_spec h).1))).trans hκ
    · simp

theorem mk_Wset_le (h𝒳 : ∀ e ∈ 𝒳, e.2.Ctbl ∧ ∀ w ∈ e.2.words, w.Fin) : #(Wset 𝒳) ≤ μc :=
  mk_closure_le aleph_one_le_μc mk_initW_le (mk_stepW_le h𝒳)

theorem mk_atN_Wset_le (h𝒳 : ∀ e ∈ 𝒳, e.2.Ctbl ∧ ∀ w ∈ e.2.words, w.Fin) :
    #(atN (Wset 𝒳)) ≤ μc := (mk_atN_le _).trans (mk_Wset_le h𝒳)

theorem mk_atL_Wset_le (h𝒳 : ∀ e ∈ 𝒳, e.2.Ctbl ∧ ∀ w ∈ e.2.words, w.Fin) :
    #(atL (Wset 𝒳)) ≤ μc := (mk_atL_le _).trans (mk_Wset_le h𝒳)

theorem Wset_cohen (x : Mu) : Node.cohen (cohIdx x) ∈ atN (Wset 𝒳) :=
  S0_sub_closure (Or.inl ⟨_, ⟨x, rfl⟩, rfl⟩)

theorem Wset_zero : Th.zero ∈ atL (Wset 𝒳) :=
  S0_sub_closure (Or.inr rfl)

theorem Wset_node {n : Node} (hn : n ∈ atN (Wset 𝒳)) :
    n.pred ⊆ atN (Wset 𝒳) ∧ n.layer ∈ atL (Wset 𝒳) := by
  obtain ⟨S, hS, -, hΦ⟩ := step_closed (sub_stepW 𝒳) (Set.countable_singleton (Sum.inl n))
    (Set.singleton_subset_iff.2 hn)
  have hnS : n ∈ atN S := hS rfl
  have hsub : Sum.inl '' n.pred ∪ {Sum.inr n.layer} ⊆ stepW 𝒳 S := fun a ha =>
    Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.2 ⟨n, hnS, ha⟩)))
  exact ⟨fun m hm => hΦ (hsub (Or.inl ⟨m, hm, rfl⟩)), hΦ (hsub (Or.inr rfl))⟩

theorem Wset_layer {ξ : Th} (hξ : ξ ∈ atL (Wset 𝒳)) :
    Set.Iio ξ ⊆ atL (Wset 𝒳) ∧ ξ.succ ∈ atL (Wset 𝒳) := by
  obtain ⟨S, hS, -, hΦ⟩ := step_closed (sub_stepW 𝒳) (Set.countable_singleton (Sum.inr ξ))
    (Set.singleton_subset_iff.2 hξ)
  have hξS : ξ ∈ atL S := hS rfl
  have hsub : Sum.inr '' Set.Iio ξ ∪ {Sum.inr ξ.succ} ⊆ stepW 𝒳 S := fun a ha =>
    Or.inl (Or.inr (Set.mem_iUnion₂.2 ⟨ξ, hξS, ha⟩))
  exact ⟨fun η hη => hΦ (hsub (Or.inl ⟨η, hη, rfl⟩)), hΦ (hsub (Or.inr rfl))⟩

/-- The atoms of a parameter. -/
def paramAtoms (x : Cond × Word × (ℕ → CCode)) : Set (Node ⊕ Th) :=
  Sum.inl '' (x.1.nodes ∪ x.2.1.supp ∪ ⋃ j, (x.2.2 j).nodes) ∪ Sum.inr '' x.1.supp

theorem paramAtoms_countable {A : Set Node} {L : Set Th} {x : Cond × Word × (ℕ → CCode)}
    (hx : x ∈ Params A L) : (paramAtoms x).Countable := by
  obtain ⟨⟨hp, -, -⟩, ⟨hs, -⟩, hE⟩ := hx
  exact ((((cond_nodes_countable hp).union (word_supp_finite hs).countable).union
    (Set.countable_iUnion fun j => ccode_nodes_countable (hE j).1 (hE j).2.1)).image _).union
    (hp.1.image _)

theorem paramAtoms_sub {S : Set (Node ⊕ Th)} {x : Cond × Word × (ℕ → CCode)}
    (hx : x ∈ Params (atN S) (atL S)) : paramAtoms x ⊆ S := by
  obtain ⟨⟨-, hpN, hpL⟩, ⟨-, hsN⟩, hE⟩ := hx
  rintro a (⟨n, (⟨hn | hn⟩ | hn), rfl⟩ | ⟨ξ, hξ, rfl⟩)
  · exact hpN hn
  · exact hsN hn
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hn
    exact (hE j).2.2 hj
  · exact hpL hξ

theorem mem_Params_of_sub {S T : Set (Node ⊕ Th)} {x : Cond × Word × (ℕ → CCode)}
    (hx : x ∈ Params (atN S) (atL S)) (hT : paramAtoms x ⊆ T) : x ∈ Params (atN T) (atL T) := by
  obtain ⟨⟨hp, -, -⟩, ⟨hs, -⟩, hE⟩ := hx
  refine ⟨⟨hp, fun n hn => hT (Or.inl ⟨n, Or.inl (Or.inl hn), rfl⟩),
    fun ξ hξ => hT (Or.inr ⟨ξ, hξ, rfl⟩)⟩, ⟨hs, fun n hn => hT (Or.inl ⟨n, Or.inl (Or.inr hn), rfl⟩)⟩,
    fun j => ⟨(hE j).1, (hE j).2.1, fun n hn =>
      hT (Or.inl ⟨n, Or.inr (Set.mem_iUnion.2 ⟨j, hn⟩), rfl⟩)⟩⟩

/-- Closure of `W` under the Skolem function. -/
theorem Wset_skolem {x : Cond × Word × (ℕ → CCode)} (hx : x ∈ Params (atN (Wset 𝒳)) (atL (Wset 𝒳)))
    (hex : ∃ e, SkGood 𝒳 x e) : ∃ e, SkGood 𝒳 x e ∧ entryAtoms e ⊆ Wset 𝒳 := by
  obtain ⟨S, hS, -, hΦ⟩ := step_closed (sub_stepW 𝒳) (paramAtoms_countable hx)
    (paramAtoms_sub hx)
  have hxS := mem_Params_of_sub hx hS
  refine ⟨Classical.choose hex, Classical.choose_spec hex, fun a ha => hΦ ?_⟩
  refine Or.inr (Set.mem_iUnion₂.2 ⟨x, hxS, ?_⟩)
  unfold skAtoms
  rw [dif_pos hex]
  exact ha

/-! ## The layer `κ` -/

theorem exists_kappa (h𝒳 : ∀ e ∈ 𝒳, e.2.Ctbl ∧ ∀ w ∈ e.2.words, w.Fin) :
    ∃ κ : Th, atL (Wset 𝒳) = Set.Iio κ ∧ κ.IsT := by
  set L := atL (Wset 𝒳) with hL
  have hne : (Lᶜ).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    have h1 := mk_atL_Wset_le h𝒳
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
  have hz : Th.zero < κ := by
    have : Th.zero ∈ L := Wset_zero
    rw [hIio] at this
    exact this
  refine ⟨not_isMin_iff.2 ⟨0, ?_⟩, Order.isSuccPrelimit_of_succ_lt fun a ha => ?_⟩
  · rw [← rank_zero']
    exact rank_lt_rank'.2 hz
  · have haθ : a < θc.ord := ha.trans (Ordinal.typein_lt_self (o := θc.ord) κ)
    set ξ := Th.ofRank a haθ
    have hξ : ξ < κ := by
      rw [← rank_lt_rank', rank_ofRank']
      exact ha
    have hξL : ξ ∈ L := by rw [hIio]; exact hξ
    have hs : ξ.succ ∈ L := (Wset_layer hξL).2
    rw [hIio] at hs
    have := rank_lt_rank'.2 hs
    rwa [rank_succ', rank_ofRank'] at this

end W

/-! ## The table `𝒴` -/

/-- Delete from a point code the entries whose word uses a node that is not a node of the
construction (such words never lie in the generic filter). -/
def normCode (y : PCode) : PCode := ⟨{x ∈ y.entries | x.2.2.supp ⊆ Dlt ⊤}⟩

/-- The entries of `𝒳` all of whose atoms lie in `W`. -/
def tabW (𝒳 : Set (PP × PCode)) : Set (PP × PCode) := {e | e ∈ 𝒳 ∧ entryAtoms e ⊆ Wset 𝒳}

/-- An entry as a triple `(p, s, y)`. -/
def toTriple (e : PP × PCode) : Cond × Word × PCode := (e.1.val.1, e.1.val.2, normCode e.2)

/-- `𝒴 = 𝒳 ∩ W`, as triples. -/
def tabY (𝒳 : Set (PP × PCode)) : Set (Cond × Word × PCode) := toTriple '' tabW 𝒳

theorem PP_ext {a b : PP} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  cases h
  rfl

theorem entryAtoms_nodes {e : PP × PCode} {S : Set (Node ⊕ Th)} (h : entryAtoms e ⊆ S) :
    e.1.val.1.nodes ⊆ atN S ∧ e.1.val.1.supp ⊆ atL S ∧ e.1.val.2.supp ⊆ atN S ∧
      e.2.nodes ⊆ atN S :=
  ⟨fun n hn => h (Or.inl ⟨n, Or.inl (Or.inl hn), rfl⟩), fun ξ hξ => h (Or.inr ⟨ξ, hξ, rfl⟩),
    fun n hn => h (Or.inl ⟨n, Or.inl (Or.inr hn), rfl⟩), fun n hn => h (Or.inl ⟨n, Or.inr hn, rfl⟩)⟩

theorem mk_tabW_le {𝒳 : Set (PP × PCode)} (h𝒳 : ∀ e ∈ 𝒳, e.2.Ctbl ∧ ∀ w ∈ e.2.words, w.Fin) :
    #(tabW 𝒳) ≤ μc := by
  have hκ := μc_aleph0
  have hN := mk_atN_Wset_le h𝒳
  have hL := mk_atL_Wset_le h𝒳
  refine (mk_le_of_injOn (f := fun e : PP × PCode => (e.1.val.1, e.1.val.2, e.2))
    (T := condOn (atN (Wset 𝒳)) (atL (Wset 𝒳)) ×ˢ {w : Word | w.Fin ∧ w.supp ⊆ atN (Wset 𝒳)} ×ˢ
      {y : PCode | y.Ctbl ∧ (∀ w ∈ y.words, w.Fin) ∧ y.nodes ⊆ atN (Wset 𝒳)}) ?_ ?_).trans
    (mk_prodSet_le hκ (mk_condOn_le aleph_one_le_μc μc_power_aleph0 hN hL)
      (mk_prodSet_le hκ (mk_finWords_le aleph_one_le_μc μc_power_aleph0 hN)
        (mk_codes_le aleph_one_le_μc μc_power_aleph0 hN)))
  · rintro ⟨a, y⟩ - ⟨b, y'⟩ - h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    subst h3
    rw [PP_ext (Prod.ext h1 h2)]
  · intro e he
    obtain ⟨hN', hL', hS', hY'⟩ := entryAtoms_nodes he.2
    exact ⟨⟨e.1.mem.1.1, hN', hL'⟩, ⟨e.1.mem.2.1, hS'⟩, (h𝒳 e he.1).1, (h𝒳 e he.1).2, hY'⟩

theorem mk_tabY_le {𝒳 : Set (PP × PCode)} (h𝒳 : ∀ e ∈ 𝒳, e.2.Ctbl ∧ ∀ w ∈ e.2.words, w.Fin) :
    #(tabY 𝒳) ≤ μc :=
  mk_image_le.trans (mk_tabW_le h𝒳)

end Sec7

end

end OCA
