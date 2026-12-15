import OCA.Construction.API

/-!
# Lemma 3 (PROOF.md §3): `C_θ` has the `θ`-chain condition

The elementary submodel `W` of PROOF.md is replaced by a set of *atoms* (layers and listed nodes)
of size `μ`, closed under the following Skolem function: for every countable piece of data on the
atoms of the set that is realized by some member of the antichain, a member realizing it is
chosen and all its atoms are added (built in `ω₁` steps, `closure` below).  A member `β` of the
antichain that was never chosen is compared with the member `α` chosen for the record of `β` on the
closed set: the atoms of `α` lie in the set, so the common atoms of `α` and `β` carry the same data
(common layers have equal heights, common listed nodes have equal stems or strings).  The layerwise
union of two such conditions is a common extension (`compat_of_agree`), which contradicts the
antichain.
-/

namespace OCA

open Cardinal Classical OCA.Count

noncomputable section

namespace L3

/-! ## A closure argument replacing the elementary submodel -/

section Closure

variable {ι U V : Type} (A : Set ι) (X : ι → Set U) (D : ι → U → V)

/-- `i ∈ A` realizes the countable record `t` (pairs atom–datum). -/
def Realizes (t : Set (U × V)) (i : ι) : Prop := i ∈ A ∧ ∀ x ∈ t, x.1 ∈ X i ∧ D i x.1 = x.2

/-- The data realized at an atom. -/
def vals (u : U) : Set V := {v | ∃ i ∈ A, u ∈ X i ∧ D i u = v}

/-- The data realized at the atoms of a set. -/
def valsOn (S : Set U) : Set V := ⋃ u ∈ S, vals A X D u

/-- Countable realized records on a set of atoms. -/
def records (S : Set U) : Set (Set (U × V)) :=
  {t | t ⊆ S ×ˢ valsOn A X D S ∧ t.Countable ∧ ∃ i, Realizes A X D t i}

variable [Nonempty ι]

/-- The Skolem function: a chosen realizer. -/
def pick (t : Set (U × V)) : ι := Classical.epsilon (Realizes A X D t)

theorem pick_spec {t : Set (U × V)} {i : ι} (h : Realizes A X D t i) :
    Realizes A X D t (pick A X D t) :=
  Classical.epsilon_spec ⟨i, h⟩

/-- One closure step. -/
def step (S : Set U) : Set U := ⋃ t ∈ records A X D S, X (pick A X D t)

/-- The `ω₁`-chain. -/
def wr : Om1 → Set U :=
  WellFounded.fix (wellFounded_lt (α := Om1)) fun i IH =>
    ⋃ (j : Om1) (h : j ∈ Set.Iio i), (IH j h ∪ step A X D (IH j h))

theorem wr_eq (i : Om1) : wr A X D i = ⋃ j ∈ Set.Iio i, (wr A X D j ∪ step A X D (wr A X D j)) :=
  WellFounded.fix_eq _ _ _

theorem wr_mono {j i : Om1} (h : j < i) : wr A X D j ∪ step A X D (wr A X D j) ⊆ wr A X D i := by
  rw [wr_eq A X D i]
  exact Set.subset_biUnion_of_mem (u := fun j => wr A X D j ∪ step A X D (wr A X D j)) h

/-- The closed set. -/
def wAll : Set U := ⋃ i, wr A X D i

variable {A X D}
variable {κ : Cardinal.{0}} (hκ1 : ℵ₁ ≤ κ) (hκω : κ ^ ℵ₀ = κ) (hX : ∀ i ∈ A, (X i).Countable)
  (hV : ∀ u, #(vals A X D u) ≤ κ)

include hκ1 hV in
theorem mk_valsOn_le {S : Set U} (hS : #S ≤ κ) : #(valsOn A X D S) ≤ κ := by
  have hκ := aleph0_le_of_aleph_one_le hκ1
  refine (mk_biUnion_le _ _).trans (mul_le_of_le hκ hS ?_)
  exact ciSup_le' fun u => hV u.1

include hκ1 hκω hV in
theorem mk_records_le {S : Set U} (hS : #S ≤ κ) : #(records A X D S) ≤ κ := by
  have hκ := aleph0_le_of_aleph_one_le hκ1
  exact (mk_le_mk_of_subset (t := {t : Set (U × V) | t.Countable ∧ t ⊆ S ×ˢ valsOn A X D S})
    fun t (ht : t ∈ records A X D S) => ⟨ht.2.1, ht.1⟩).trans
    (mk_ctblSub_le _ hκ hκω (mk_prodSet_le hκ hS (mk_valsOn_le hκ1 hV hS)))

include hκ1 hκω hX hV in
theorem mk_step_le {S : Set U} (hS : #S ≤ κ) : #(step A X D S) ≤ κ := by
  have hκ := aleph0_le_of_aleph_one_le hκ1
  refine (mk_biUnion_le _ _).trans (mul_le_of_le hκ (mk_records_le hκ1 hκω hV hS) ?_)
  refine ciSup_le' fun t => ?_
  obtain ⟨i, hi⟩ := t.2.2.2
  exact (le_aleph0_iff_set_countable.2 (hX _ (pick_spec A X D hi).1)).trans hκ

include hκ1 hκω hX hV in
theorem mk_wr_le (i : Om1) : #(wr A X D i) ≤ κ := by
  have hκ := aleph0_le_of_aleph_one_le hκ1
  induction i using WellFoundedLT.induction with
  | ind i IH =>
  rw [wr_eq A X D i]
  refine (mk_biUnion_le _ _).trans (mul_le_of_le hκ ?_ ?_)
  · exact (le_aleph0_iff_set_countable.2 (Om1.countable_Iio i)).trans hκ
  · refine ciSup_le' fun j => ?_
    refine (mk_union_le _ _).trans (add_le_of_le hκ (IH j.1 j.2) ?_)
    exact mk_step_le hκ1 hκω hX hV (IH j.1 j.2)

include hκ1 hκω hX hV in
theorem mk_wAll_le : #(wAll A X D) ≤ κ := by
  have hκ := aleph0_le_of_aleph_one_le hκ1
  refine (mk_iUnion_le _).trans (mul_le_of_le hκ (mk_Om1_le hκ1) ?_)
  exact ciSup_le' fun i => mk_wr_le hκ1 hκω hX hV i

/-- Closure of `wAll` under the Skolem function. -/
theorem pick_subset_wAll {t : Set (U × V)} (ht : t.Countable) {i : ι} (hi : Realizes A X D t i)
    (htW : ∀ x ∈ t, x.1 ∈ wAll A X D) : X (pick A X D t) ⊆ wAll A X D := by
  have hex : ∀ x : t, ∃ k, x.1.1 ∈ wr A X D k := fun x => Set.mem_iUnion.1 (htW x.1 x.2)
  choose f hf using hex
  haveI := ht.to_subtype
  obtain ⟨k, hk⟩ := Om1.exists_gt (Set.countable_range f)
  have htk : t ∈ records A X D (wr A X D k) := by
    refine ⟨fun x hx => ⟨?_, ?_⟩, ht, i, hi⟩
    · exact (wr_mono A X D (hk _ ⟨⟨x, hx⟩, rfl⟩)) (Or.inl (hf ⟨x, hx⟩))
    · have hx1 : x.1 ∈ wr A X D k := (wr_mono A X D (hk _ ⟨⟨x, hx⟩, rfl⟩)) (Or.inl (hf ⟨x, hx⟩))
      exact Set.mem_biUnion hx1 ⟨i, hi.1, (hi.2 x hx).1, (hi.2 x hx).2⟩
  obtain ⟨k', hk'⟩ := Om1.exists_gt (Set.countable_singleton k)
  have h1 : X (pick A X D t) ⊆ step A X D (wr A X D k) :=
    Set.subset_biUnion_of_mem (u := fun t => X (pick A X D t)) htk
  have h2 : step A X D (wr A X D k) ⊆ wr A X D k' :=
    fun x hx => wr_mono A X D (hk' k rfl) (Or.inr hx)
  exact fun x hx => Set.mem_iUnion.2 ⟨k', h2 (h1 hx)⟩

end Closure

/-- Among more than `κ` members of a family with countable atom sets, some two distinct members
carry the same data on all their common atoms (`κ ≥ ℵ₁`, `κ ^ ℵ₀ = κ`, at most `κ` data per
atom). -/
theorem exists_pair_agree {ι U V : Type} (A : Set ι) (X : ι → Set U) (D : ι → U → V)
    {κ : Cardinal.{0}} (hκ1 : ℵ₁ ≤ κ) (hκω : κ ^ ℵ₀ = κ) (hX : ∀ i ∈ A, (X i).Countable)
    (hV : ∀ u, #(vals A X D u) ≤ κ) (hA : κ < #A) :
    ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ ∀ u ∈ X i, u ∈ X j → D i u = D j u := by
  obtain ⟨i₀, -⟩ : A.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    simp at hA
  haveI : Nonempty ι := ⟨i₀⟩
  have hW := mk_wAll_le hκ1 hκω hX hV
  have hΛ : #(pick A X D '' records A X D (wAll A X D)) ≤ κ :=
    mk_image_le.trans (mk_records_le hκ1 hκω hV hW)
  obtain ⟨β, hβ, hβΛ⟩ : ∃ β ∈ A, β ∉ pick A X D '' records A X D (wAll A X D) := by
    by_contra h
    push Not at h
    exact absurd ((mk_le_mk_of_subset h).trans hΛ) (not_le.2 hA)
  set t : Set (U × V) := (fun u => (u, D β u)) '' (X β ∩ wAll A X D) with ht_def
  have htR : Realizes A X D t β := ⟨hβ, by rintro _ ⟨u, ⟨hu, -⟩, rfl⟩; exact ⟨hu, rfl⟩⟩
  have htc : t.Countable := ((hX β hβ).mono Set.inter_subset_left).image _
  have htrec : t ∈ records A X D (wAll A X D) := by
    refine ⟨?_, htc, β, htR⟩
    rintro _ ⟨u, ⟨hu, huW⟩, rfl⟩
    exact ⟨huW, Set.mem_biUnion huW ⟨β, hβ, hu, rfl⟩⟩
  have hαR := pick_spec A X D htR
  have hαW : X (pick A X D t) ⊆ wAll A X D :=
    pick_subset_wAll htc htR (by rintro _ ⟨u, ⟨-, huW⟩, rfl⟩; exact huW)
  refine ⟨pick A X D t, hαR.1, β, hβ, ?_, ?_⟩
  · rintro h
    exact hβΛ ⟨t, htrec, h⟩
  · intro u hu hu'
    exact (hαR.2 (u, D β u) ⟨u, ⟨hu', hαW hu⟩, rfl⟩).2

/-! ## Restriction, smallness, the unfolding of `spec` -/

namespace Cond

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

end Cond

theorem TData.empty_small : TData.empty.Small :=
  ⟨Set.countable_empty, Set.countable_empty, fun _ _ h => absurd rfl h,
    fun _ _ _ h => by simp [TData.empty] at h, fun _ hs => by simp [TData.empty] at hs⟩

theorem RData.empty_small : RData.empty.Small :=
  ⟨Set.countable_empty, fun _ _ h => by simp [RData.empty] at h⟩

theorem LDatum.empty_small : LDatum.empty.t.Small ∧ LDatum.empty.r.Small :=
  ⟨TData.empty_small, RData.empty_small⟩

theorem Cond.restrict_small {p : Cond} (hp : p.Small) (α : Th) : (p.restrict α).Small := by
  refine ⟨hp.1.mono fun ξ hξ => ?_, fun ξ => ?_⟩
  · by_contra h
    exact hξ (by rw [Cond.restrict_not_lt (fun h' => h (by
      show p ξ ≠ LDatum.empty
      intro h''
      exact hξ (by rw [Cond.restrict_lt h', h'']))) ])
  · by_cases h : ξ < α
    · rw [Cond.restrict_lt h]; exact hp.2 ξ
    · rw [Cond.restrict_not_lt h]; exact LDatum.empty_small

/-- The history used to build the layer `ξ`. -/
def Hs (ξ : Th) : Th → LayerSpec := fun η => if h : η < ξ then spec η else default

theorem Hs_of_lt {ξ η : Th} (h : η < ξ) : Hs ξ η = spec η := dif_pos h

theorem spec_eq (ξ : Th) : spec ξ = buildLayer (Hs ξ) ξ := by
  show WellFounded.fix _ _ ξ = _
  rw [WellFounded.fix_eq]
  rfl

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

/-- A condition of `C_θ` restricted below `ξ` is a condition of `C_ξ` (for the history `Hs ξ`). -/
theorem mem_Cset_Hs {r : Cond} {ξ : Th} (hs : r.Small)
    (hl : ∀ η < ξ, r.restrict η ∈ (spec η).legal (r η)) : r.restrict ξ ∈ Cset (Hs ξ) ξ := by
  refine ⟨Cond.restrict_small hs ξ, fun η hη => Cond.restrict_not_lt ?_, fun η hη => ?_⟩
  · exact fun h => hη (WithTop.coe_lt_coe.2 h)
  · have h := WithTop.coe_lt_coe.1 hη
    rw [Cond.restrict_restrict h.le, Cond.restrict_lt h, Hs_of_lt h]
    exact hl η h

theorem restrict_mem_Cset_Hs {p : Cond} (hp : p ∈ Cs ⊤) (ξ : Th) :
    p.restrict ξ ∈ Cset (Hs ξ) ξ :=
  mem_Cset_Hs hp.1 fun η _ => hp.2.2 η (WithTop.coe_lt_top η)

theorem rle_Hs {r r₀ : Cond} {ξ : Th}
    (h : ∀ η < ξ, r.restrict η ∈ (spec η).le (r η) (r₀ η)) :
    Rle (Hs ξ) ξ (r.restrict ξ) (r₀.restrict ξ) := by
  intro η hη
  have h' := WithTop.coe_lt_coe.1 hη
  rw [Cond.restrict_restrict h'.le, Cond.restrict_lt h', Cond.restrict_lt h', Hs_of_lt h']
  exact h η h'

/-! ## Monotonicity of `forcedOne` and of legality -/

theorem Word.empty_restrict (J : Set Node) : Word.empty.restrict J = Word.empty := by
  simp only [Word.restrict, Word.empty, ite_self]

theorem forcedOne_mono {H : Th → LayerSpec} {γ : Th} {φ : RO (PG H γ)} {p p' : Cond}
    (hp' : p' ∈ Cset H γ) (hp : p ∈ Cset H γ) (hle : (⟨p', hp'⟩ : CT H γ) ≤ ⟨p, hp⟩)
    (h : p ∈ forcedOne H γ φ) : p' ∈ forcedOne H γ φ := by
  obtain ⟨hmem, hf⟩ := h
  have hmem' : (p', Word.empty) ∈ PSet H (cliqueVal H) γ γ :=
    ⟨hp', hmem.2.1, hmem.2.2.1, hmem.2.2.2.1, fun ρ _ _ hne => absurd (Word.empty_restrict _) hne⟩
  refine ⟨hmem', Forces.mono hf ?_⟩
  exact ⟨hle, le_rfl⟩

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

theorem stem_nodes {ξ : Th} {r : Cond} {x : LDatum} (h : r ∈ (spec ξ).legal x) {t : Node}
    {ζ : Om1} {y : PCode} (hy : x.t.stem t ζ = some y) : y.nodes ⊆ imageOf t := by
  rw [spec_legal] at h
  split_ifs at h
  · exact (h.2.2.2.2.1 t ζ y hy).1
  · rw [h.2.1] at hy
    simp [TData.empty] at hy
  · rw [h.2] at hy
    simp [LDatum.empty, TData.empty] at hy

/-! ## Extension of a layer without new heights -/

/-- `x'` extends `x` (a `T` datum) without raising the height above any old side item. -/
def ExtT (x' x : TData) : Prop :=
  x.parents ⊆ x'.parents ∧ x.height ≤ x'.height ∧ (∀ t ∈ x.parents, ∀ ζ, x'.stem t ζ = x.stem t ζ) ∧
    x.side ⊆ x'.side ∧ ∀ s ∈ x.side, x'.height ≤ x.height

/-- `x'` extends `x` (an `R` datum) without new heights for old nodes. -/
def ExtR (x' x : RData) : Prop :=
  x.nodes ⊆ x'.nodes ∧ x.height ≤ x'.height ∧ (∀ r ∈ x.nodes, ∀ ζ, x'.str r ζ = x.str r ζ) ∧
    ∀ r ∈ x.nodes, x'.height ≤ x.height

theorem tRules_forced {H : Th → LayerSpec} {γ : Th} {x' x : TData}
    (hx : ∀ s ∈ x.side, s.d.Nonempty ∧ x'.height ≤ x.height) (c : CT H γ) :
    c ⊩ tRules H γ x' x := by
  unfold tRules
  refine forces_iInf.2 fun s => forces_iInf.2 fun hs => forces_inf.2 ⟨?_, ?_⟩
  · refine forces_iInf.2 fun ξs => forces_iInf.2 fun hN => ?_
    exfalso
    obtain ⟨i, hi⟩ := (hx s hs).1
    have h := hN.1 i hi
    exact absurd (h.2.1.trans_le (hx s hs).2) (not_lt.2 h.1)
  · refine forces_iInf.2 fun e => forces_iInf.2 fun he => forces_iInf.2 fun _ =>
      forces_iInf.2 fun ξs => forces_iInf.2 fun hN => ?_
    exfalso
    obtain ⟨i, hi⟩ := he
    have h := hN.1 i hi
    exact absurd (h.2.1.trans_le (hx s hs).2) (not_lt.2 h.1)

theorem le_of_ext {ξ : Th} {r : Cond} {x' x : LDatum} (hr : r ∈ Cset (Hs ξ) ξ)
    (hside : ∀ s ∈ x.t.side, s.d.Nonempty) (hT : ExtT x'.t x.t) (hR : ExtR x'.r x.r) :
    r ∈ (spec ξ).le x' x := by
  rw [spec_le]
  split_ifs
  · exact ⟨hr, hT.1, hT.2.1, fun t ht ζ _ => hT.2.2.1 t ht ζ, hT.2.2.2.1,
      tRules_forced (fun s hs => ⟨hside s hs, hT.2.2.2.2 s hs⟩) _⟩
  · refine ⟨hr, hR.1, hR.2.1, fun r' hr' ζ _ => hR.2.2.1 r' hr' ζ, ?_⟩
    intro r' hr' _ _ _ ζ h1 h2
    exact absurd (h2.trans_le (hR.2.2.2 r' hr')) (not_lt.2 h1)
  · exact hr

theorem ExtT.refl (x : TData) : ExtT x x :=
  ⟨subset_rfl, le_rfl, fun _ _ _ => rfl, subset_rfl, fun _ _ => le_rfl⟩

theorem ExtR.refl (x : RData) : ExtR x x :=
  ⟨subset_rfl, le_rfl, fun _ _ _ => rfl, fun _ _ => le_rfl⟩

theorem ExtT.of_empty (x : TData) : ExtT x TData.empty :=
  ⟨fun _ h => by simp [TData.empty] at h, Om1.zero_le _, fun _ h => by simp [TData.empty] at h,
    fun _ h => by simp [TData.empty] at h, fun _ h => by simp [TData.empty] at h⟩

theorem ExtR.of_empty (x : RData) : ExtR x RData.empty :=
  ⟨fun _ h => by simp [RData.empty] at h, Om1.zero_le _, fun _ h => by simp [RData.empty] at h,
    fun _ h => by simp [RData.empty] at h⟩

theorem le_refl_of_legal {ξ : Th} {r r₀ : Cond} {x : LDatum} (hr : r ∈ Cset (Hs ξ) ξ)
    (h : r₀ ∈ (spec ξ).legal x) : r ∈ (spec ξ).le x x :=
  le_of_ext hr (side_nonempty h) (ExtT.refl _) (ExtR.refl _)

theorem le_empty {ξ : Th} {r : Cond} {x' : LDatum} (hr : r ∈ Cset (Hs ξ) ξ) :
    r ∈ (spec ξ).le x' LDatum.empty :=
  le_of_ext hr (fun _ h => by simp [LDatum.empty, TData.empty] at h) (ExtT.of_empty _)
    (ExtR.of_empty _)

/-! ## The layerwise union -/

/-- Union of two `T` data (the height is taken from the first). -/
def mergeT (x y : TData) : TData :=
  ⟨x.parents ∪ y.parents, x.height, fun t ζ => if t ∈ x.parents then x.stem t ζ else y.stem t ζ,
    x.side ∪ y.side⟩

/-- Union of two `R` data (the height is taken from the first). -/
def mergeR (x y : RData) : RData :=
  ⟨x.nodes ∪ y.nodes, x.height, fun r ζ => if r ∈ x.nodes then x.str r ζ else y.str r ζ⟩

/-- Union of two layer data. -/
def mergeL (x y : LDatum) : LDatum := ⟨mergeT x.t y.t, mergeR x.r y.r⟩

/-- The layerwise union of two conditions. -/
def mergeC (p q : Cond) : Cond := fun ξ =>
  if p ξ = LDatum.empty then q ξ else if q ξ = LDatum.empty then p ξ else mergeL (p ξ) (q ξ)

/-- Agreement on common layers and common listed nodes. -/
structure Agree (p q : Cond) : Prop where
  ht : ∀ ξ, p ξ ≠ LDatum.empty → q ξ ≠ LDatum.empty → (p ξ).t.height = (q ξ).t.height
  hr : ∀ ξ, p ξ ≠ LDatum.empty → q ξ ≠ LDatum.empty → (p ξ).r.height = (q ξ).r.height
  stem : ∀ ξ t, t ∈ (p ξ).t.parents → t ∈ (q ξ).t.parents → ∀ ζ,
    (p ξ).t.stem t ζ = (q ξ).t.stem t ζ
  str : ∀ ξ r, r ∈ (p ξ).r.nodes → r ∈ (q ξ).r.nodes → ∀ ζ, (p ξ).r.str r ζ = (q ξ).r.str r ζ

theorem mergeC_left {p q : Cond} {ξ : Th} (h : p ξ = LDatum.empty) : mergeC p q ξ = q ξ :=
  if_pos h

theorem mergeC_right {p q : Cond} {ξ : Th} (h1 : p ξ ≠ LDatum.empty) (h2 : q ξ = LDatum.empty) :
    mergeC p q ξ = p ξ := by
  simp only [mergeC, if_neg h1, if_pos h2]

theorem mergeC_both {p q : Cond} {ξ : Th} (h1 : p ξ ≠ LDatum.empty) (h2 : q ξ ≠ LDatum.empty) :
    mergeC p q ξ = mergeL (p ξ) (q ξ) := by
  simp only [mergeC, if_neg h1, if_neg h2]

theorem mergeT_empty : mergeT TData.empty TData.empty = TData.empty := by
  unfold mergeT TData.empty
  congr 1
  · exact Set.union_self _
  · funext t ζ
    split_ifs <;> rfl
  · exact Set.union_self _

theorem mergeR_empty : mergeR RData.empty RData.empty = RData.empty := by
  unfold mergeR RData.empty
  congr 1
  · exact Set.union_self _
  · funext r ζ
    split_ifs <;> rfl

theorem mergeT_small {x y : TData} (hx : x.Small) (hy : y.Small) (hh : x.height = y.height) :
    (mergeT x y).Small := by
  refine ⟨hx.1.union hy.1, hx.2.1.union hy.2.1, fun t ζ h => ?_, fun t ζ z h => ?_, ?_⟩
  · simp only [mergeT] at h ⊢
    split_ifs at h with ht
    · exact ⟨Or.inl ht, (hx.2.2.1 t ζ h).2⟩
    · exact ⟨Or.inr (hy.2.2.1 t ζ h).1, hh ▸ (hy.2.2.1 t ζ h).2⟩
  · simp only [mergeT] at h
    split_ifs at h
    · exact hx.2.2.2.1 t ζ z h
    · exact hy.2.2.2.1 t ζ z h
  · rintro s (hs | hs)
    · exact hx.2.2.2.2 s hs
    · exact hy.2.2.2.2 s hs

theorem mergeR_small {x y : RData} (hx : x.Small) (hy : y.Small) (hh : x.height = y.height) :
    (mergeR x y).Small := by
  refine ⟨hx.1.union hy.1, fun r ζ h => ?_⟩
  simp only [mergeR] at h ⊢
  split_ifs at h with hr
  · exact ⟨Or.inl hr, (hx.2 r ζ h).2⟩
  · exact ⟨Or.inr (hy.2 r ζ h).1, hh ▸ (hy.2 r ζ h).2⟩

theorem mergeC_small {p q : Cond} (hp : p.Small) (hq : q.Small) (hag : Agree p q) :
    (mergeC p q).Small := by
  refine ⟨(hp.1.union hq.1).mono fun ξ (hξ : mergeC p q ξ ≠ LDatum.empty) => ?_, fun ξ => ?_⟩
  · by_cases h1 : p ξ = LDatum.empty
    · right
      show q ξ ≠ LDatum.empty
      rwa [mergeC_left h1] at hξ
    · exact Or.inl h1
  · by_cases h1 : p ξ = LDatum.empty
    · rw [mergeC_left h1]; exact hq.2 ξ
    · by_cases h2 : q ξ = LDatum.empty
      · rw [mergeC_right h1 h2]; exact hp.2 ξ
      · rw [mergeC_both h1 h2]
        exact ⟨mergeT_small (hp.2 ξ).1 (hq.2 ξ).1 (hag.ht ξ h1 h2),
          mergeR_small (hp.2 ξ).2 (hq.2 ξ).2 (hag.hr ξ h1 h2)⟩

theorem legal_merge {ξ : Th} {r rp rq : Cond} {x y : LDatum} (hr : r ∈ Cset (Hs ξ) ξ)
    (hrp : rp ∈ Cset (Hs ξ) ξ) (hrq : rq ∈ Cset (Hs ξ) ξ)
    (hlp : (⟨r, hr⟩ : CT (Hs ξ) ξ) ≤ ⟨rp, hrp⟩) (hlq : (⟨r, hr⟩ : CT (Hs ξ) ξ) ≤ ⟨rq, hrq⟩)
    (hx : rp ∈ (spec ξ).legal x) (hy : rq ∈ (spec ξ).legal y) (hxe : x ≠ LDatum.empty)
    (hht : x.t.height = y.t.height) (hhr : x.r.height = y.r.height) :
    r ∈ (spec ξ).legal (mergeL x y) := by
  rw [spec_legal] at hx hy ⊢
  split_ifs at hx hy ⊢
  · obtain ⟨-, hx1, hx2, hx3, hx4, hx5⟩ := hx
    obtain ⟨-, hy1, hy2, hy3, hy4, hy5⟩ := hy
    refine ⟨hr, ?_, mergeT_small hx2 hy2 hht, Set.union_subset hx3 hy3, ?_, ?_⟩
    · show mergeR x.r y.r = RData.empty
      rw [hx1, hy1, mergeR_empty]
    · intro t ζ z hz
      simp only [mergeL, mergeT] at hz
      split_ifs at hz
      · exact ⟨(hx4 t ζ z hz).1, forcedOne_mono hr hrp hlp (hx4 t ζ z hz).2⟩
      · exact ⟨(hy4 t ζ z hz).1, forcedOne_mono hr hrq hlq (hy4 t ζ z hz).2⟩
    · rintro s (hs | hs)
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hx5 s hs
        exact ⟨h1, fun i => Set.mem_union_left _ (h2 i), h3, h4,
          fun e he1 he2 σ τ hc => Set.mem_union_left _ (h5 e he1 he2 σ τ hc)⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hy5 s hs
        exact ⟨h1, fun i => Set.mem_union_right _ (h2 i), h3, h4,
          fun e he1 he2 σ τ hc => Set.mem_union_right _ (h5 e he1 he2 σ τ hc)⟩
  · obtain ⟨-, hx1, hx2, hx3⟩ := hx
    obtain ⟨-, hy1, hy2, hy3⟩ := hy
    refine ⟨hr, ?_, mergeR_small hx2 hy2 hhr, Set.union_subset hx3 hy3⟩
    show mergeT x.t y.t = TData.empty
    rw [hx1, hy1, mergeT_empty]
  · exact absurd hx.2 hxe

/-- The main induction: the layerwise union is legal at every layer and extends both conditions
there. -/
theorem merge_layers {p q : Cond} (hp : p ∈ Cs ⊤) (hq : q ∈ Cs ⊤) (hag : Agree p q) (ξ : Th) :
    (mergeC p q).restrict ξ ∈ (spec ξ).legal (mergeC p q ξ) ∧
      (mergeC p q).restrict ξ ∈ (spec ξ).le (mergeC p q ξ) (p ξ) ∧
      (mergeC p q).restrict ξ ∈ (spec ξ).le (mergeC p q ξ) (q ξ) := by
  induction ξ using WellFoundedLT.induction with
  | ind ξ IH =>
  set m := mergeC p q with hm_def
  have hmS : m.Small := mergeC_small hp.1 hq.1 hag
  have hmC : m.restrict ξ ∈ Cset (Hs ξ) ξ := mem_Cset_Hs hmS fun η h => (IH η h).1
  have hpC := restrict_mem_Cset_Hs hp ξ
  have hqC := restrict_mem_Cset_Hs hq ξ
  have hmp : (⟨m.restrict ξ, hmC⟩ : CT (Hs ξ) ξ) ≤ ⟨p.restrict ξ, hpC⟩ :=
    Relation.ReflTransGen.single (rle_Hs fun η h => (IH η h).2.1)
  have hmq : (⟨m.restrict ξ, hmC⟩ : CT (Hs ξ) ξ) ≤ ⟨q.restrict ξ, hqC⟩ :=
    Relation.ReflTransGen.single (rle_Hs fun η h => (IH η h).2.2)
  have hpL : p.restrict ξ ∈ (spec ξ).legal (p ξ) := hp.2.2 ξ (WithTop.coe_lt_top ξ)
  have hqL : q.restrict ξ ∈ (spec ξ).legal (q ξ) := hq.2.2 ξ (WithTop.coe_lt_top ξ)
  by_cases h1 : p ξ = LDatum.empty
  · have hmξ : m ξ = q ξ := mergeC_left h1
    rw [hmξ, h1]
    exact ⟨legal_mono hmC hqC hmq hqL, le_empty hmC, le_refl_of_legal hmC hqL⟩
  · by_cases h2 : q ξ = LDatum.empty
    · have hmξ : m ξ = p ξ := mergeC_right h1 h2
      rw [hmξ, h2]
      exact ⟨legal_mono hmC hpC hmp hpL, le_refl_of_legal hmC hpL, le_empty hmC⟩
    · have hmξ : m ξ = mergeL (p ξ) (q ξ) := mergeC_both h1 h2
      have hht := hag.ht ξ h1 h2
      have hhr := hag.hr ξ h1 h2
      rw [hmξ]
      refine ⟨legal_merge hmC hpC hqC hmp hmq hpL hqL h1 hht hhr, ?_, ?_⟩
      · refine le_of_ext hmC (side_nonempty hpL) ?_ ?_
        · exact ⟨Set.subset_union_left, le_rfl, fun t ht ζ => if_pos ht, Set.subset_union_left,
            fun _ _ => le_rfl⟩
        · exact ⟨Set.subset_union_left, le_rfl, fun r hr ζ => if_pos hr, fun _ _ => le_rfl⟩
      · refine le_of_ext hmC (side_nonempty hqL) ?_ ?_
        · refine ⟨Set.subset_union_right, hht.ge, fun t ht ζ => ?_, Set.subset_union_right,
            fun _ _ => hht.le⟩
          show (if t ∈ (p ξ).t.parents then (p ξ).t.stem t ζ else (q ξ).t.stem t ζ) = _
          split_ifs with htp
          · exact hag.stem ξ t htp ht ζ
          · rfl
        · refine ⟨Set.subset_union_right, hhr.ge, fun r hr ζ => ?_, fun _ _ => hhr.le⟩
          show (if r ∈ (p ξ).r.nodes then (p ξ).r.str r ζ else (q ξ).r.str r ζ) = _
          split_ifs with hrp
          · exact hag.str ξ r hrp hr ζ
          · rfl

/-- Two conditions of `C_θ` agreeing on their common layers and listed nodes are compatible. -/
theorem compat_of_agree (p q : C ⊤) (hag : Agree p.val q.val) : Compat p q := by
  have hm : mergeC p.val q.val ∈ Cs ⊤ :=
    ⟨mergeC_small p.mem.1 q.mem.1 hag, fun η h => absurd (WithTop.coe_lt_top η) h,
      fun η _ => (merge_layers p.mem q.mem hag η).1⟩
  exact ⟨⟨_, hm⟩, Relation.ReflTransGen.single fun η _ => (merge_layers p.mem q.mem hag η).2.1,
    Relation.ReflTransGen.single fun η _ => (merge_layers p.mem q.mem hag η).2.2⟩

/-! ## Atoms and their data -/

/-- Atoms: layers, listed parent nodes, listed `R` nodes. -/
inductive Atom : Type
  | lay (ξ : Th)
  | par (ξ : Th) (t : Node)
  | rn (ξ : Th) (r : Node)

/-- Data at an atom: the heights, the stems of a parent node, the string of an `R` node. -/
inductive AVal : Type
  | ht (a b : Om1)
  | st (f : Om1 → Option PCode)
  | sb (f : Om1 → Bool)

/-- The atoms used by a condition. -/
def atomIn (p : Cond) : Atom → Prop
  | .lay ξ => p ξ ≠ LDatum.empty
  | .par ξ t => t ∈ (p ξ).t.parents
  | .rn ξ r => r ∈ (p ξ).r.nodes

/-- The data of a condition at an atom. -/
def atomVal (p : Cond) : Atom → AVal
  | .lay ξ => .ht (p ξ).t.height (p ξ).r.height
  | .par ξ t => .st fun ζ => (p ξ).t.stem t ζ
  | .rn ξ r => .sb fun ζ => (p ξ).r.str r ζ

def atoms (p : Cond) : Set Atom := {a | atomIn p a}

theorem atoms_countable {p : Cond} (hp : p.Small) : (atoms p).Countable := by
  refine ((hp.1.image Atom.lay).union (hp.1.biUnion fun ξ _ =>
    (((hp.2 ξ).1.1.image (Atom.par ξ)).union ((hp.2 ξ).2.1.image (Atom.rn ξ))))).mono ?_
  intro a ha
  cases a with
  | lay ξ => exact Or.inl ⟨ξ, ha, rfl⟩
  | par ξ t =>
    have hξ : p ξ ≠ LDatum.empty := fun h => by
      have ha' : t ∈ (p ξ).t.parents := ha
      rw [h] at ha'
      simp [LDatum.empty, TData.empty] at ha'
    exact Or.inr (Set.mem_biUnion hξ (Or.inl ⟨t, ha, rfl⟩))
  | rn ξ r =>
    have hξ : p ξ ≠ LDatum.empty := fun h => by
      have ha' : r ∈ (p ξ).r.nodes := ha
      rw [h] at ha'
      simp [LDatum.empty, RData.empty] at ha'
    exact Or.inr (Set.mem_biUnion hξ (Or.inr ⟨r, ha, rfl⟩))

theorem agree_of_atoms {p q : Cond}
    (h : ∀ a ∈ atoms p, a ∈ atoms q → atomVal p a = atomVal q a) : Agree p q where
  ht ξ hp hq := (AVal.ht.inj (h (.lay ξ) hp hq)).1
  hr ξ hp hq := (AVal.ht.inj (h (.lay ξ) hp hq)).2
  stem ξ t hp hq ζ := congrFun (AVal.st.inj (h (.par ξ t) hp hq)) ζ
  str ξ r hp hq ζ := congrFun (AVal.sb.inj (h (.rn ξ r) hp hq)) ζ

/-! ## Counting the data at an atom -/

theorem mk_imageOf_le (t : Node) : #(imageOf t) ≤ μc := by
  unfold imageOf
  split
  · exact mk_range_le
  · simp

theorem mk_vals_le (A : Set (C ⊤)) (a : Atom) :
    #(vals A (fun p => atoms p.val) (fun p => atomVal p.val) a) ≤ μc := by
  have h1 := aleph_one_le_μc
  have hω := μc_power_aleph0
  have hκ := aleph0_le_of_aleph_one_le h1
  cases a with
  | lay ξ =>
    refine (mk_le_mk_of_subset (t := Set.range fun x : Om1 × Om1 => AVal.ht x.1 x.2) ?_).trans
      (mk_range_le.trans (mk_prod_le hκ (mk_Om1_le h1) (mk_Om1_le h1)))
    rintro _ ⟨p, -, -, rfl⟩
    exact ⟨((p.val ξ).t.height, (p.val ξ).r.height), rfl⟩
  | par ξ t =>
    have hF := mk_finSupp_le (κ := μc) (none : Option PCode) (Set.univ : Set Om1)
      (Option.some '' {y : PCode | y.Ctbl ∧ (∀ w ∈ y.words, w.Fin) ∧ y.nodes ⊆ imageOf t}) hκ hω
      (mk_univ_le (mk_Om1_le h1)) (mk_image_le.trans (mk_codes_le h1 hω (mk_imageOf_le t)))
    refine (mk_le_mk_of_subset (t := AVal.st '' {f : Om1 → Option PCode |
      {a | f a ≠ none}.Countable ∧ ∀ a, f a ≠ none → a ∈ (Set.univ : Set Om1) ∧
        f a ∈ Option.some '' {y : PCode | y.Ctbl ∧ (∀ w ∈ y.words, w.Fin) ∧ y.nodes ⊆ imageOf t}})
      ?_).trans (mk_image_le.trans hF)
    rintro _ ⟨p, -, -, rfl⟩
    have hs := (p.mem.1.2 ξ).1
    refine ⟨fun ζ => (p.val ξ).t.stem t ζ, ⟨(Om1.countable_Iio (p.val ξ).t.height).mono
      fun ζ h => (hs.2.2.1 t ζ h).2, fun ζ hζ => ⟨trivial, ?_⟩⟩, rfl⟩
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists.1 hζ
    have hy' : (p.val ξ).t.stem t ζ = some y := hy.symm
    exact ⟨y, ⟨(hs.2.2.2.1 t ζ y hy').1, (hs.2.2.2.1 t ζ y hy').2,
      stem_nodes (p.mem.2.2 ξ (WithTop.coe_lt_top ξ)) hy'⟩, hy⟩
  | rn ξ r =>
    have hF := mk_finSupp_le (κ := μc) false (Set.univ : Set Om1) (Set.univ : Set Bool) hκ hω
      (mk_univ_le (mk_Om1_le h1)) (mk_univ_le ((lt_aleph0_of_finite Bool).le.trans hκ))
    refine (mk_le_mk_of_subset (t := AVal.sb '' {f : Om1 → Bool | {a | f a ≠ false}.Countable ∧
      ∀ a, f a ≠ false → a ∈ (Set.univ : Set Om1) ∧ f a ∈ (Set.univ : Set Bool)}) ?_).trans
      (mk_image_le.trans hF)
    rintro _ ⟨p, -, -, rfl⟩
    exact ⟨fun ζ => (p.val ξ).r.str r ζ, ⟨(Om1.countable_Iio (p.val ξ).r.height).mono
      fun ζ h => ((p.mem.1.2 ξ).2.2 r ζ (Bool.not_eq_false _ ▸ h)).2, fun _ _ => ⟨trivial, trivial⟩⟩,
      rfl⟩

end L3

open L3 in
/-- Lemma 3. -/
theorem lemma3 : ChainCond θc (C ⊤) := by
  intro A hA
  by_contra hcon
  have hlt : μc < #A := lt_of_lt_of_le (Order.lt_succ μc) (not_lt.1 hcon)
  obtain ⟨p, hp, q, hq, hne, hag⟩ := exists_pair_agree A (fun p => atoms p.val)
    (fun p => atomVal p.val) aleph_one_le_μc μc_power_aleph0 (fun p _ => atoms_countable p.mem.1)
    (mk_vals_le A) hlt
  exact hA hp hq hne (compat_of_agree p q (agree_of_atoms hag))

end

end OCA
