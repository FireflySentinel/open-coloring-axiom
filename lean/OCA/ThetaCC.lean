import OCA.Construction.API

/-!
# Lemma 4.3: `C_θ` is `θ`-cc

The elementary submodel `W` of the proof is replaced by a set of *atoms* (stages and listed nodes)
of size `μ`, closed under the following Skolem function: for every countable record on the atoms of
the set that is realized by some member of the antichain, a member realizing it is chosen and all
its atoms are added (built in `ω₁` steps, `ThetaCC.wAll`).  The record of a condition on a set of
atoms consists of the heights at the stages of its support in the set and of the sequences at the
listed nodes in the set.  A member `p` of the antichain that was never chosen is compared with the
member `q` chosen for the record of `p` on the closed set: the atoms of `q` lie in the set, so on
common stages the heights agree and on common listed nodes the sequences agree.  The stagewise
union of the entries, with the colors closed under the formal projections and sections
(`ThetaCC.Clo`), is a common extension (`ThetaCC.compat_of_agree`): no height on a common stage
increases, so neither extension rule requires a test.
-/

namespace OCA

open Cardinal Classical OCA.Count

noncomputable section

namespace ThetaCC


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

omit [Nonempty ι] in
include hκ1 hV in
theorem mk_valsOn_le {S : Set U} (hS : #S ≤ κ) : #(valsOn A X D S) ≤ κ := by
  have hκ := aleph0_le_of_aleph_one_le hκ1
  refine (mk_biUnion_le _ _).trans (mul_le_of_le hκ hS ?_)
  exact ciSup_le' fun u => hV u.1

omit [Nonempty ι] in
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
  have := ht.to_subtype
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
  have : Nonempty ι := ⟨i₀⟩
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

theorem restrict_lt {p : Cond} {α η : Th} (h : η < α) : p.restrict α η = p η := ite_eq_left h

theorem restrict_not_lt {p : Cond} {α η : Th} (h : ¬ η < α) : p.restrict α η = Datum.empty :=
  ite_eq_right h

theorem restrict_restrict {p : Cond} {η α : Th} (h : η ≤ α) :
    (p.restrict α).restrict η = p.restrict η := by
  funext ξ
  simp only [Cond.restrict]
  split_ifs with h1 h2
  · rfl
  · exact absurd (lt_of_lt_of_le h1 h) h2
  · rfl

theorem empty_small : Datum.empty.Small :=
  ⟨Set.countable_empty, Set.countable_empty, fun _ _ h => absurd rfl h,
    fun _ _ _ h => by simp [Datum.empty] at h, fun _ hs => by simp [Datum.empty] at hs⟩

theorem restrict_small {p : Cond} (hp : p.Small) (α : Th) : (p.restrict α).Small := by
  refine ⟨hp.1.mono fun ξ hξ => ?_, fun ξ => ?_⟩
  · have hξ' : p.restrict α ξ ≠ Datum.empty := hξ
    show p ξ ≠ Datum.empty
    by_cases h : ξ < α
    · rwa [restrict_lt h] at hξ'
    · exact absurd (restrict_not_lt h) hξ'
  · by_cases h : ξ < α
    · rw [restrict_lt h]; exact hp.2 ξ
    · rw [restrict_not_lt h]; exact empty_small

/-- The history used to build the stage `ξ`. -/
def Hs (ξ : Th) : Th → LayerSpec := fun η => if _h : η < ξ then spec η else default

theorem Hs_of_lt {ξ η : Th} (h : η < ξ) : Hs ξ η = spec η := dite_eq_left h

theorem spec_eq (ξ : Th) : spec ξ = buildLayer (Hs ξ) ξ := by
  show WellFounded.fix _ _ ξ = _
  rw [WellFounded.fix_eq]
  rfl

theorem spec_nodes (ξ : Th) : (spec ξ).nodes = layerNodes (Hs ξ) ξ := by
  rw [spec_eq]; rfl

theorem spec_legal_zero {ξ : Th} (hz : ξ.IsZero) (x : Datum) :
    (spec ξ).legal x = {p | p ∈ Cset (Hs ξ) ξ ∧ x = Datum.empty} := by
  rw [spec_eq]; exact ite_eq_left hz

theorem spec_legal_pos {ξ : Th} (hz : ¬ ξ.IsZero) (x : Datum) :
    (spec ξ).legal x = posLegal (Hs ξ) ξ (layerNodes (Hs ξ) ξ) x := by
  rw [spec_eq]; exact ite_eq_right hz

theorem spec_le_zero {ξ : Th} (hz : ξ.IsZero) (x' x : Datum) :
    (spec ξ).le x' x = Cset (Hs ξ) ξ := by
  rw [spec_eq]; exact ite_eq_left hz

theorem spec_le_pos {ξ : Th} (hz : ¬ ξ.IsZero) (x' x : Datum) :
    (spec ξ).le x' x = posLe (Hs ξ) ξ x' x := by
  rw [spec_eq]; exact ite_eq_right hz

/-- A condition of `C_θ` restricted below `ξ` is a condition of `C_ξ` (for the history `Hs ξ`). -/
theorem mem_Cset_Hs {r : Cond} {ξ : Th} (hs : r.Small)
    (hl : ∀ η < ξ, r.restrict η ∈ (spec η).legal (r η)) : r.restrict ξ ∈ Cset (Hs ξ) ξ := by
  refine ⟨restrict_small hs ξ, fun η hη => restrict_not_lt ?_, fun η hη => ?_⟩
  · exact fun h => hη (WithTop.coe_lt_coe.2 h)
  · have h := WithTop.coe_lt_coe.1 hη
    rw [restrict_restrict h.le, restrict_lt h, Hs_of_lt h]
    exact hl η h

theorem rle_Hs {r r₀ : Cond} {ξ : Th}
    (h : ∀ η < ξ, r.restrict η ∈ (spec η).le (r η) (r₀ η)) :
    Rle (Hs ξ) ξ (r.restrict ξ) (r₀.restrict ξ) := by
  intro η hη
  have h' := WithTop.coe_lt_coe.1 hη
  rw [restrict_restrict h'.le, restrict_lt h', restrict_lt h', Hs_of_lt h']
  exact h η h'

/-! ## Legality and extension without new heights -/

theorem legal_mono {ξ : Th} {r r₀ : Cond} {x : Datum} (hr : r ∈ Cset (Hs ξ) ξ)
    (h : r₀ ∈ (spec ξ).legal x) : r ∈ (spec ξ).legal x := by
  by_cases hz : ξ.IsZero
  · rw [spec_legal_zero hz] at h ⊢
    exact ⟨hr, h.2⟩
  · rw [spec_legal_pos hz] at h ⊢
    exact ⟨hr, h.2⟩

theorem dim_nonempty {ξ : Th} {r : Cond} {x : Datum} (h : r ∈ (spec ξ).legal x) :
    ∀ F ∈ x.colors, F.dim.Nonempty := by
  by_cases hz : ξ.IsZero
  · rw [spec_legal_zero hz] at h
    intro F hF
    rw [h.2] at hF
    simp [Datum.empty] at hF
  · rw [spec_legal_pos hz] at h
    exact fun F hF => (h.2.2.2.2.1 F hF).1

theorem seq_nodes {ξ : Th} {r : Cond} {x : Datum} (h : r ∈ (spec ξ).legal x) {t : Node}
    {ζ : Om1} {c : PCode} (hc : x.seq t ζ = some c) : c.nodes ⊆ t.pred := by
  by_cases hz : ξ.IsZero
  · rw [spec_legal_zero hz] at h
    rw [h.2] at hc
    simp [Datum.empty] at hc
  · rw [spec_legal_pos hz] at h
    exact h.2.2.2.1 t ζ c hc

/-- Rule (ii) requires no test when the height does not increase. -/
theorem posRules_forced {H : Th → LayerSpec} {γ : Th} {x' x : Datum}
    (hdim : ∀ F ∈ x.colors, F.dim.Nonempty) (hh : x'.height ≤ x.height) (c : CT H γ) :
    c ⊩ posRules H γ x' x := by
  unfold posRules
  refine forces_iInf.2 fun F => forces_iInf.2 fun hF => forces_iInf.2 fun ts =>
    forces_iInf.2 fun ξs => forces_iInf.2 fun hN => ?_
  exfalso
  obtain ⟨i, hi⟩ := hdim F hF
  have h := hN.1 i hi
  exact absurd (h.2.2.1.trans_le hh) (not_lt.2 h.2.1)

theorem posRules_empty {H : Th → LayerSpec} {γ : Th} {x' : Datum} (c : CT H γ) :
    c ⊩ posRules H γ x' Datum.empty := by
  unfold posRules
  refine forces_iInf.2 fun F => forces_iInf.2 fun hF => ?_
  exact absurd hF (by simp [Datum.empty])

/-- An extension of an entry at unchanged height. -/
theorem le_of_ext {ξ : Th} {r : Cond} {x' x : Datum} (hr : r ∈ Cset (Hs ξ) ξ)
    (hdim : ∀ F ∈ x.colors, F.dim.Nonempty) (hl : x.listed ⊆ x'.listed)
    (hh : x'.height = x.height) (hs : ∀ t ∈ x.listed, ∀ ζ, x'.seq t ζ = x.seq t ζ)
    (hc : x.colors ⊆ x'.colors) : r ∈ (spec ξ).le x' x := by
  by_cases hz : ξ.IsZero
  · rw [spec_le_zero hz]
    exact hr
  · rw [spec_le_pos hz]
    exact ⟨hr, hl, hh.ge, fun t ht ζ _ => hs t ht ζ, hc,
      fun _ _ _ _ _ ζ h1 h2 => absurd (h2.trans_le hh.le) (not_lt.2 h1),
      posRules_forced hdim hh.le _⟩

theorem le_refl_of_legal {ξ : Th} {r r₀ : Cond} {x : Datum} (hr : r ∈ Cset (Hs ξ) ξ)
    (h : r₀ ∈ (spec ξ).legal x) : r ∈ (spec ξ).le x x :=
  le_of_ext hr (dim_nonempty h) subset_rfl rfl (fun _ _ _ => rfl) subset_rfl

theorem le_empty {ξ : Th} {r : Cond} {x' : Datum} (hr : r ∈ Cset (Hs ξ) ξ) :
    r ∈ (spec ξ).le x' Datum.empty := by
  by_cases hz : ξ.IsZero
  · rw [spec_le_zero hz]
    exact hr
  · rw [spec_le_pos hz]
    exact ⟨hr, fun _ h => by simp [Datum.empty] at h, Om1.zero_le _,
      fun _ h => by simp [Datum.empty] at h, fun _ h => by simp [Datum.empty] at h,
      fun _ h => by simp [Datum.empty] at h, posRules_empty _⟩

/-! ## Closing a set of colors under projections and sections -/

/-- The closure of a set `S` of colors under the formal projections (1) and under the formal
sections at tuples of point codes from `P` (the empty code off the section coordinates). -/
inductive Clo (S : Set CCode) (P : Set PCode) : CCode → Prop
  | base {F : CCode} : F ∈ S → Clo S P F
  | dop {F : CCode} (e : Finset ℕ) (σ τ : FStem (F.dim \ e)) : Clo S P F → e.Nonempty →
      Clo S P (ColorCode.dop F e σ.toStem τ.toStem)
  | sec {F : CCode} (e : Finset ℕ) (y : ℕ → PCode) : Clo S P F → e ⊂ F.dim →
      (∀ i ∈ e, y i ∈ P) → (∀ i, i ∉ e → y i = ⟨∅⟩) → Clo S P (ColorCode.sec F e y)

/-- Tuples of point codes from `P` on `e`, the empty code elsewhere. -/
def secSet (P : Set PCode) (e : Finset ℕ) : Set (ℕ → PCode) :=
  {y | (∀ i ∈ e, y i ∈ P) ∧ ∀ i, i ∉ e → y i = ⟨∅⟩}

/-- The colors obtained by at most `n` operations. -/
def cloLev (S : Set CCode) (P : Set PCode) : ℕ → Set CCode
  | 0 => S
  | n + 1 => cloLev S P n ∪
      (⋃ F ∈ cloLev S P n, ⋃ e : Finset ℕ,
        Set.range fun στ : FStem (F.dim \ e) × FStem (F.dim \ e) =>
          ColorCode.dop F e στ.1.toStem στ.2.toStem) ∪
      (⋃ F ∈ cloLev S P n, ⋃ e : Finset ℕ, (fun y => ColorCode.sec F e y) '' secSet P e)

theorem secSet_countable {P : Set PCode} (hP : P.Countable) (e : Finset ℕ) :
    (secSet P e).Countable := by
  have := hP.to_subtype
  refine (Set.countable_range fun f : (↥e → ↥P) =>
    fun i => if h : i ∈ e then (f ⟨i, h⟩).1 else (⟨∅⟩ : PCode)).mono ?_
  intro y hy
  refine ⟨fun i => ⟨y i.1, hy.1 i.1 i.2⟩, funext fun i => ?_⟩
  by_cases h : i ∈ e
  · simp [h]
  · simp [h, hy.2 i h]

theorem cloLev_countable {S : Set CCode} {P : Set PCode} (hS : S.Countable) (hP : P.Countable) :
    ∀ n, (cloLev S P n).Countable
  | 0 => hS
  | n + 1 => by
    have ih := cloLev_countable hS hP n
    refine (ih.union ?_).union ?_
    · exact ih.biUnion fun F _ => Set.countable_iUnion fun e => Set.countable_range _
    · exact ih.biUnion fun F _ => Set.countable_iUnion fun e => (secSet_countable hP e).image _

theorem clo_mem_lev {S : Set CCode} {P : Set PCode} {F : CCode} (h : Clo S P F) :
    ∃ n, F ∈ cloLev S P n := by
  induction h with
  | base hF => exact ⟨0, hF⟩
  | @dop F e σ τ _ _ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, ?_⟩
    show _ ∈ cloLev S P n ∪ _ ∪ _
    exact Or.inl (Or.inr (Set.mem_biUnion hn (Set.mem_iUnion.2 ⟨e, (σ, τ), rfl⟩)))
  | @sec F e y _ _ hy1 hy2 ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, ?_⟩
    show _ ∈ cloLev S P n ∪ _ ∪ _
    exact Or.inr (Set.mem_biUnion hn (Set.mem_iUnion.2 ⟨e, y, ⟨hy1, hy2⟩, rfl⟩))

theorem clo_countable {S : Set CCode} {P : Set PCode} (hS : S.Countable) (hP : P.Countable) :
    {F | Clo S P F}.Countable :=
  (Set.countable_iUnion (cloLev_countable hS hP)).mono fun _ hF =>
    Set.mem_iUnion.2 (clo_mem_lev hF)

theorem clo_dim {S : Set CCode} {P : Set PCode} (hS : ∀ F ∈ S, F.dim.Nonempty) {F : CCode}
    (h : Clo S P F) : F.dim.Nonempty := by
  induction h with
  | base hF => exact hS _ hF
  | @dop F e σ τ _ he _ =>
    show e.Nonempty
    exact he
  | @sec F e y _ he _ _ _ =>
    show (F.dim \ e).Nonempty
    obtain ⟨a, ha, hae⟩ := Finset.exists_of_ssubset he
    exact ⟨a, Finset.mem_sdiff.2 ⟨ha, hae⟩⟩

theorem empty_code_small : (⟨∅⟩ : PCode).Ctbl ∧ ∀ w ∈ (⟨∅⟩ : PCode).words, w.Fin := by
  refine ⟨Set.countable_empty, fun w hw => ?_⟩
  obtain ⟨_, _, h⟩ := hw
  exact absurd h (by simp)

theorem clo_small {S : Set CCode} {P : Set PCode} (hS : ∀ F ∈ S, F.Ctbl ∧ ∀ w ∈ F.words, w.Fin)
    (hP : ∀ c ∈ P, c.Ctbl ∧ ∀ w ∈ c.words, w.Fin) {F : CCode} (h : Clo S P F) :
    F.Ctbl ∧ ∀ w ∈ F.words, w.Fin := by
  induction h with
  | base hF => exact hS _ hF
  | @dop F e σ τ _ _ ih => exact ih
  | @sec F e y _ _ hy1 hy2 ih =>
    have hyi : ∀ i, (y i).Ctbl ∧ ∀ w ∈ (y i).words, w.Fin := by
      intro i
      by_cases hi : i ∈ e
      · exact hP _ (hy1 i hi)
      · rw [hy2 i hi]
        exact empty_code_small
    refine ⟨⟨ih.1, fun i => (hyi i).1⟩, ?_⟩
    intro w hw
    have hw' : w ∈ F.words ∪ ⋃ i, (y i).words := hw
    rcases hw' with hw' | hw'
    · exact ih.2 w hw'
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hw'
      exact (hyi i).2 w hi

theorem clo_nodes {S : Set CCode} {P : Set PCode} {N : Set Node} (hS : ∀ F ∈ S, F.nodes ⊆ N)
    (hP : ∀ c ∈ P, c.nodes ⊆ N) {F : CCode} (h : Clo S P F) : F.nodes ⊆ N := by
  induction h with
  | base hF => exact hS _ hF
  | @dop F e σ τ _ _ ih => exact ih
  | @sec F e y _ _ hy1 hy2 ih =>
    intro n hn
    have hn' : n ∈ ⋃ w ∈ (ColorCode.sec F e y).words, w.supp := hn
    obtain ⟨w, hw, hnw⟩ := Set.mem_iUnion₂.1 hn'
    have hw' : w ∈ F.words ∪ ⋃ i, (y i).words := hw
    rcases hw' with hw' | hw'
    · exact ih (Set.mem_biUnion hw' hnw)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hw'
      by_cases hie : i ∈ e
      · exact hP _ (hy1 i hie) (Set.mem_biUnion hi hnw)
      · rw [hy2 i hie] at hi
        obtain ⟨_, _, h⟩ := hi
        exact absurd h (by simp)

/-! ## The stagewise union -/

/-- Union of the sequences (those of the first entry at its listed nodes). -/
def mseq (x x₂ : Datum) : Node → Om1 → Option PCode :=
  fun t ζ => if t ∈ x.listed then x.seq t ζ else x₂.seq t ζ

/-- The point codes of the union of the sequences. -/
def mcodes (x x₂ : Datum) : Set PCode := {c | ∃ t ζ, mseq x x₂ t ζ = some c}

/-- The union of two entries (with the height of the first), the colors closed under projections
and sections. -/
def mergeD (x x₂ : Datum) : Datum :=
  ⟨x.listed ∪ x₂.listed, x.height, mseq x x₂, {F | Clo (x.colors ∪ x₂.colors) (mcodes x x₂) F}⟩

theorem mergeD_colors_left {x x₂ : Datum} {F : CCode} (h : F ∈ x.colors) :
    F ∈ (mergeD x x₂).colors := by
  show Clo (x.colors ∪ x₂.colors) (mcodes x x₂) F
  exact Clo.base (Or.inl h)

theorem mergeD_colors_right {x x₂ : Datum} {F : CCode} (h : F ∈ x₂.colors) :
    F ∈ (mergeD x x₂).colors := by
  show Clo (x.colors ∪ x₂.colors) (mcodes x x₂) F
  exact Clo.base (Or.inr h)

theorem mcodes_sub (x x₂ : Datum) : mcodes x x₂ ⊆ x.codes ∪ x₂.codes := by
  rintro c ⟨t, ζ, h⟩
  simp only [mseq] at h
  split_ifs at h
  · exact Or.inl ⟨t, ζ, h⟩
  · exact Or.inr ⟨t, ζ, h⟩

theorem codes_countable {x : Datum} (hx : x.Small) : x.codes.Countable := by
  refine ((hx.1.prod (Om1.countable_Iio x.height)).image
    fun a : Node × Om1 => (x.seq a.1 a.2).getD ⟨∅⟩).mono ?_
  rintro c ⟨t, ζ, h⟩
  have h' := hx.2.2.1 t ζ (by simp [h])
  exact ⟨(t, ζ), ⟨h'.1, h'.2⟩, by simp [h]⟩

theorem mergeD_small {x x₂ : Datum} (hx : x.Small) (hx₂ : x₂.Small) (hh : x.height = x₂.height) :
    (mergeD x x₂).Small := by
  have hP : ∀ c ∈ mcodes x x₂, c.Ctbl ∧ ∀ w ∈ c.words, w.Fin := by
    intro c hc
    rcases mcodes_sub x x₂ hc with ⟨t, ζ, h⟩ | ⟨t, ζ, h⟩
    · exact hx.2.2.2.1 t ζ c h
    · exact hx₂.2.2.2.1 t ζ c h
  have hS : ∀ F ∈ x.colors ∪ x₂.colors, F.Ctbl ∧ ∀ w ∈ F.words, w.Fin := by
    rintro F (hF | hF)
    · exact hx.2.2.2.2 F hF
    · exact hx₂.2.2.2.2 F hF
  refine ⟨hx.1.union hx₂.1, clo_countable (hx.2.1.union hx₂.2.1)
    (((codes_countable hx).union (codes_countable hx₂)).mono (mcodes_sub x x₂)),
    fun t ζ h => ?_, fun t ζ c h => ?_, fun F hF => clo_small hS hP hF⟩
  · have h' : mseq x x₂ t ζ ≠ none := h
    show t ∈ x.listed ∪ x₂.listed ∧ ζ < x.height
    simp only [mseq] at h'
    split_ifs at h' with ht
    · exact ⟨Or.inl ht, (hx.2.2.1 t ζ h').2⟩
    · exact ⟨Or.inr (hx₂.2.2.1 t ζ h').1, hh ▸ (hx₂.2.2.1 t ζ h').2⟩
  · have h' : mseq x x₂ t ζ = some c := h
    simp only [mseq] at h'
    split_ifs at h'
    · exact hx.2.2.2.1 t ζ c h'
    · exact hx₂.2.2.2.1 t ζ c h'

theorem pred_subset_nodesBelow {H : Th → LayerSpec} {ξ : Th} (hξ : ¬ ξ.IsZero) {t : Node}
    (ht : t ∈ layerNodes H ξ) : t.pred ⊆ nodesBelow H ξ := by
  unfold layerNodes at ht
  rw [ite_eq_right hξ] at ht
  obtain ⟨j, i, rfl, -, h, -⟩ := ht
  exact h

theorem legal_merge {ξ : Th} {r rp rq : Cond} {x x₂ : Datum} (hr : r ∈ Cset (Hs ξ) ξ)
    (hx : rp ∈ (spec ξ).legal x) (hx₂ : rq ∈ (spec ξ).legal x₂) (hxe : x ≠ Datum.empty)
    (hh : x.height = x₂.height) : r ∈ (spec ξ).legal (mergeD x x₂) := by
  by_cases hz : ξ.IsZero
  · rw [spec_legal_zero hz] at hx
    exact absurd hx.2 hxe
  · rw [spec_legal_pos hz] at hx hx₂ ⊢
    obtain ⟨-, hs1, hl1, hn1, hc1, -, -⟩ := hx
    obtain ⟨-, hs2, hl2, hn2, hc2, -, -⟩ := hx₂
    have hP : ∀ c ∈ mcodes x x₂, c.nodes ⊆ nodesBelow (Hs ξ) ξ := by
      rintro c ⟨t, ζ, h⟩
      simp only [mseq] at h
      split_ifs at h with ht
      · exact (hn1 t ζ c h).trans (pred_subset_nodesBelow hz (hl1 ht))
      · exact (hn2 t ζ c h).trans
          (pred_subset_nodesBelow hz (hl2 (hs2.2.2.1 t ζ (by simp [h])).1))
    refine ⟨hr, mergeD_small hs1 hs2 hh, Set.union_subset hl1 hl2, ?_, ?_, ?_, ?_⟩
    · intro t ζ c h
      have h' : mseq x x₂ t ζ = some c := h
      simp only [mseq] at h'
      split_ifs at h'
      · exact hn1 t ζ c h'
      · exact hn2 t ζ c h'
    · intro F hF
      have hF' : Clo (x.colors ∪ x₂.colors) (mcodes x x₂) F := hF
      refine ⟨clo_dim ?_ hF', clo_nodes ?_ hP hF'⟩
      · rintro F (hF | hF)
        · exact (hc1 F hF).1
        · exact (hc2 F hF).1
      · rintro F (hF | hF)
        · exact (hc1 F hF).2
        · exact (hc2 F hF).2
    · intro F hF e he _ σ τ _
      exact Clo.dop e σ τ hF he
    · intro F hF e _ hed c hc
      exact Clo.sec e c hF hed hc.1 hc.2

/-- The stagewise union of two conditions. -/
def mergeC (p q : Cond) : Cond := fun ξ =>
  if p ξ = Datum.empty then q ξ else if q ξ = Datum.empty then p ξ else mergeD (p ξ) (q ξ)

/-- Agreement on common stages (heights) and common listed nodes (sequences). -/
structure Agree (p q : Cond) : Prop where
  ht : ∀ ξ, p ξ ≠ Datum.empty → q ξ ≠ Datum.empty → (p ξ).height = (q ξ).height
  seq : ∀ ξ t, t ∈ (p ξ).listed → t ∈ (q ξ).listed → ∀ ζ, (p ξ).seq t ζ = (q ξ).seq t ζ

theorem mergeC_left {p q : Cond} {ξ : Th} (h : p ξ = Datum.empty) : mergeC p q ξ = q ξ :=
  ite_eq_left h

theorem mergeC_right {p q : Cond} {ξ : Th} (h1 : p ξ ≠ Datum.empty) (h2 : q ξ = Datum.empty) :
    mergeC p q ξ = p ξ := by
  simp only [mergeC, ite_eq_right h1, ite_eq_left h2]

theorem mergeC_both {p q : Cond} {ξ : Th} (h1 : p ξ ≠ Datum.empty) (h2 : q ξ ≠ Datum.empty) :
    mergeC p q ξ = mergeD (p ξ) (q ξ) := by
  simp only [mergeC, ite_eq_right h1, ite_eq_right h2]

theorem mergeC_small {p q : Cond} (hp : p.Small) (hq : q.Small) (hag : Agree p q) :
    (mergeC p q).Small := by
  refine ⟨(hp.1.union hq.1).mono fun ξ (hξ : mergeC p q ξ ≠ Datum.empty) => ?_, fun ξ => ?_⟩
  · by_cases h1 : p ξ = Datum.empty
    · right
      show q ξ ≠ Datum.empty
      rwa [mergeC_left h1] at hξ
    · exact Or.inl h1
  · by_cases h1 : p ξ = Datum.empty
    · rw [mergeC_left h1]; exact hq.2 ξ
    · by_cases h2 : q ξ = Datum.empty
      · rw [mergeC_right h1 h2]; exact hp.2 ξ
      · rw [mergeC_both h1 h2]
        exact mergeD_small (hp.2 ξ) (hq.2 ξ) (hag.ht ξ h1 h2)

/-- The main induction: the stagewise union is legal at every stage and extends both conditions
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
  have hpL : p.restrict ξ ∈ (spec ξ).legal (p ξ) := hp.2.2 ξ (WithTop.coe_lt_top ξ)
  have hqL : q.restrict ξ ∈ (spec ξ).legal (q ξ) := hq.2.2 ξ (WithTop.coe_lt_top ξ)
  by_cases h1 : p ξ = Datum.empty
  · have hmξ : m ξ = q ξ := mergeC_left h1
    rw [hmξ, h1]
    exact ⟨legal_mono hmC hqL, le_empty hmC, le_refl_of_legal hmC hqL⟩
  · by_cases h2 : q ξ = Datum.empty
    · have hmξ : m ξ = p ξ := mergeC_right h1 h2
      rw [hmξ, h2]
      exact ⟨legal_mono hmC hpL, le_refl_of_legal hmC hpL, le_empty hmC⟩
    · have hmξ : m ξ = mergeD (p ξ) (q ξ) := mergeC_both h1 h2
      have hht := hag.ht ξ h1 h2
      rw [hmξ]
      refine ⟨legal_merge hmC hpL hqL h1 hht, ?_, ?_⟩
      · exact le_of_ext hmC (dim_nonempty hpL) Set.subset_union_left rfl
          (fun t ht ζ => ite_eq_left ht) (fun F hF => mergeD_colors_left hF)
      · refine le_of_ext hmC (dim_nonempty hqL) Set.subset_union_right hht
          (fun t ht ζ => ?_) (fun F hF => mergeD_colors_right hF)
        show (if t ∈ (p ξ).listed then (p ξ).seq t ζ else (q ξ).seq t ζ) = _
        split_ifs with htp
        · exact hag.seq ξ t htp ht ζ
        · rfl

/-- Two conditions of `C_θ` agreeing on their common stages and listed nodes are compatible. -/
theorem compat_of_agree (p q : C ⊤) (hag : Agree p.val q.val) : Compat p q := by
  have hm : mergeC p.val q.val ∈ Cs ⊤ :=
    ⟨mergeC_small p.mem.1 q.mem.1 hag, fun η h => absurd (WithTop.coe_lt_top η) h,
      fun η _ => (merge_layers p.mem q.mem hag η).1⟩
  exact ⟨⟨_, hm⟩, Relation.ReflTransGen.single fun η _ => (merge_layers p.mem q.mem hag η).2.1,
    Relation.ReflTransGen.single fun η _ => (merge_layers p.mem q.mem hag η).2.2⟩

/-! ## Atoms and their data -/

/-- Atoms: stages and listed nodes. -/
inductive Atom : Type
  | lay (ξ : Th)
  | lis (ξ : Th) (t : Node)

/-- Data at an atom: the height at a stage, the sequence at a listed node. -/
inductive AVal : Type
  | ht (a : Om1)
  | sq (f : Om1 → Option PCode)

/-- The atoms used by a condition: the stages of its support and its listed nodes. -/
def atomIn (p : Cond) : Atom → Prop
  | .lay ξ => p ξ ≠ Datum.empty
  | .lis ξ t => t ∈ (p ξ).listed

/-- The data of a condition at an atom. -/
def atomVal (p : Cond) : Atom → AVal
  | .lay ξ => .ht (p ξ).height
  | .lis ξ t => .sq fun ζ => (p ξ).seq t ζ

def atoms (p : Cond) : Set Atom := {a | atomIn p a}

theorem atoms_countable {p : Cond} (hp : p.Small) : (atoms p).Countable := by
  refine ((hp.1.image Atom.lay).union (hp.1.biUnion fun ξ _ =>
    (hp.2 ξ).1.image (Atom.lis ξ))).mono ?_
  intro a ha
  cases a with
  | lay ξ => exact Or.inl ⟨ξ, ha, rfl⟩
  | lis ξ t =>
    have hξ : p ξ ≠ Datum.empty := fun h => by
      have ha' : t ∈ (p ξ).listed := ha
      rw [h] at ha'
      simp [Datum.empty] at ha'
    exact Or.inr (Set.mem_biUnion hξ ⟨t, ha, rfl⟩)

theorem agree_of_atoms {p q : Cond}
    (h : ∀ a ∈ atoms p, a ∈ atoms q → atomVal p a = atomVal q a) : Agree p q where
  ht ξ hp hq := AVal.ht.inj (h (.lay ξ) hp hq)
  seq ξ t hp hq ζ := congrFun (AVal.sq.inj (h (.lis ξ t) hp hq)) ζ

/-! ## Counting the data at an atom -/

theorem mk_pred_le (t : Node) : #t.pred ≤ μc := by
  cases t with
  | cohen i =>
    show #(∅ : Set Node) ≤ μc
    simp
  | node γ j i =>
    show #(predDec j) ≤ μc
    unfold predDec
    split_ifs with h
    · exact (Classical.choose h).2
    · simp

theorem mk_vals_le (A : Set (C ⊤)) (a : Atom) :
    #(vals A (fun p => atoms p.val) (fun p => atomVal p.val) a) ≤ μc := by
  have h1 := aleph_one_le_μc
  have hω := μc_power_aleph0
  have hκ := aleph0_le_of_aleph_one_le h1
  cases a with
  | lay ξ =>
    refine (mk_le_mk_of_subset (t := Set.range AVal.ht) ?_).trans
      (mk_range_le.trans (mk_Om1_le h1))
    rintro _ ⟨p, -, -, rfl⟩
    exact ⟨(p.val ξ).height, rfl⟩
  | lis ξ t =>
    have hF := mk_finSupp_le (κ := μc) (none : Option PCode) (Set.univ : Set Om1)
      (Option.some '' {y : PCode | y.Ctbl ∧ (∀ w ∈ y.words, w.Fin) ∧ y.nodes ⊆ t.pred}) hκ hω
      (mk_univ_le (mk_Om1_le h1)) (mk_image_le.trans (mk_codes_le h1 hω (mk_pred_le t)))
    refine (mk_le_mk_of_subset (t := AVal.sq '' {f : Om1 → Option PCode |
      {a | f a ≠ none}.Countable ∧ ∀ a, f a ≠ none → a ∈ (Set.univ : Set Om1) ∧
        f a ∈ Option.some '' {y : PCode | y.Ctbl ∧ (∀ w ∈ y.words, w.Fin) ∧ y.nodes ⊆ t.pred}})
      ?_).trans (mk_image_le.trans hF)
    rintro _ ⟨p, -, -, rfl⟩
    have hs := p.mem.1.2 ξ
    refine ⟨fun ζ => (p.val ξ).seq t ζ, ⟨(Om1.countable_Iio (p.val ξ).height).mono
      fun ζ h => (hs.2.2.1 t ζ h).2, fun ζ hζ => ⟨trivial, ?_⟩⟩, rfl⟩
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists.1 hζ
    have hy' : (p.val ξ).seq t ζ = some y := hy.symm
    exact ⟨y, ⟨(hs.2.2.2.1 t ζ y hy').1, (hs.2.2.2.1 t ζ y hy').2,
      seq_nodes (p.mem.2.2 ξ (WithTop.coe_lt_top ξ)) hy'⟩, hy⟩

end ThetaCC

open ThetaCC in
/-- Lemma 4.3. -/
theorem lemma_theta : ChainCond θc (C ⊤) := by
  intro A hA
  by_contra hcon
  have hlt : μc < #A := lt_of_lt_of_le (Order.lt_succ μc) (not_lt.1 hcon)
  obtain ⟨p, hp, q, hq, hne, hag⟩ := exists_pair_agree A (fun p => atoms p.val)
    (fun p => atomVal p.val) aleph_one_le_μc μc_power_aleph0 (fun p _ => atoms_countable p.mem.1)
    (mk_vals_le A) hlt
  exact hA hp hq hne (compat_of_agree p q (agree_of_atoms hag))

end

end OCA
