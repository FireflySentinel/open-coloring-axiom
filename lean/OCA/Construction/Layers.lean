import OCA.Construction.Order

/-!
# §3.2–§3.3: operations on preparation conditions and generic facts

Statements "in the generic" are written as ground statements (density below a condition) following
`BLUEPRINT.md`.  Legality and strengthening at a positive stage `γ` are `posLegal spec γ (D γ)` and
`posLe spec γ` (`spec_legal_pos`, `spec_le_pos` of `OCA/Construction/Unfold.lean`); the tests of
rule (ii) are `posRules spec γ`, in pointwise form `c ∈ forcedOne spec γ (…)ᶜ`
(`forces_posRules_iff`).

Operations (all inside an environment `C_α`, at positive stages `γ < α`):

* `Datum.extend x ζ N s S`: raise the height to `ζ` using blanks, list the nodes `N` (each new node
  `t` gets the initial sequence `s t` below `ζ`, its codes supported by `A_t`), add the colors `S`,
  and close the colors under (1) and under sections at the codes of the entry (`Datum.close`,
  `colorClosure`).  No test is required (`extend_legal_le`).  `Cond.extendAll` does this at
  countably many stages at once (`extendAll_mem_le`); the special cases are `raise_mem_le`,
  `addNodes_mem_le`, `dense_listed`.
* `Datum.write x ζ f`: write new terms `f` at the listed nodes on the interval `[ℓ, ζ)`, copies
  agreeing, the tests of rule (ii) forced by a stronger prefix `c` (`write_legal_le`,
  `write_mem_le`).  `Datum.writeAll x ζ A y`: the same code `y` at the index `ℓ` at all listed
  copies over `A`; only unary tests (`writeAll_mem_le`).
* Prefix substitution `splice_mem_le`, and `put_mem_le` (stronger prefix and new entry at `γ`).

Generic facts:

* `ext_of_cle`: listed nodes, heights, old sequences and colors are kept along the order, and any two
  copies agree from the height of a condition listing them both (`copies_agree_of_cle`);
* `dense_listed`: every node of `D(γ)` gets listed, with any countable height (so the generic gives
  a sequence of length `ω₁` at every positive-stage node);
* `avoid_of_le`, `avoid_of_cle`: formula (2) along one step and along the order;
* `tail_add`, `tail`: formula (3), the condition listing countably many given nodes and colors (`τ`
  its height); its form in `C_α * S_γ` is `tail_pt` (`OCA/Construction/Tail.lean`).

Short forms used elsewhere: `exists_list`, `exists_raise`, `exists_color`, `list_nodes`.
-/

namespace OCA

open Classical

noncomputable section

namespace Layers

/-! ## Prefixes -/

/-- A raw condition whose entries below `ξ` are legal over their prefixes has its prefix below `ξ`
in `C_ξ`. -/
theorem mem_Cset_of_layers {r : Cond} {ξ : Th} (hs : r.Small)
    (hl : ∀ η < ξ, r.restrict η ∈ (spec η).legal (r η)) : r.restrict ξ ∈ Cset spec ξ := by
  refine ⟨Cond.small_restrict hs ξ, fun η hη => Cond.restrict_of_not_lt r
    (fun h => hη (Th.coe_lt_coe.2 h)), fun η hη => ?_⟩
  have h := Th.coe_lt_coe.1 hη
  rw [Cond.restrict_restrict_of_le r h.le, Cond.restrict_of_lt r h]
  exact hl η h

theorem rle_restrict_of {r r₀ : Cond} {ξ : Th}
    (h : ∀ η < ξ, r.restrict η ∈ (spec η).le (r η) (r₀ η)) :
    Rle spec ξ (r.restrict ξ) (r₀.restrict ξ) := by
  intro η hη
  have h' := Th.coe_lt_coe.1 hη
  rw [Cond.restrict_restrict_of_le r h'.le, Cond.restrict_of_lt r h', Cond.restrict_of_lt r₀ h']
  exact h η h'

/-! ## Entries at a positive stage -/

/-- A color fit for the positive stage `γ`: nonempty set of coordinates, supported by `D_{<γ}`,
countable with finite words. -/
def ColorOK (γ : Th) (F : CCode) : Prop :=
  F.dim.Nonempty ∧ F.nodes ⊆ Dlt γ ∧ F.Ctbl ∧ ∀ w ∈ F.words, w.Fin

/-- A point code fit for the node `t`: countable, finite words, supported by `A_t`. -/
def CodeOK (t : Node) (y : PCode) : Prop := y.Ctbl ∧ (∀ w ∈ y.words, w.Fin) ∧ y.nodes ⊆ t.pred

/-- The requirements on an entry at a positive stage, except the closure of the colors. -/
structure PreLegal (γ : Th) (x : Datum) : Prop where
  listed_ctbl : x.listed.Countable
  colors_ctbl : x.colors.Countable
  seq_dom : ∀ t ξ, x.seq t ξ ≠ none → t ∈ x.listed ∧ ξ < x.height
  listed : x.listed ⊆ D γ
  codes : ∀ t ξ y, x.seq t ξ = some y → CodeOK t y
  colors : ∀ F ∈ x.colors, ColorOK γ F

/-- Closure of the colors of an entry under (1) and under sections at its codes. -/
structure Closed (x : Datum) : Prop where
  dop : ∀ F ∈ x.colors, ∀ e : Finset ℕ, e.Nonempty → e ⊂ F.dim → ∀ σ τ : FStem (F.dim \ e),
    Crossing (F.dim \ e) σ.toStem τ.toStem → ColorCode.dop F e σ.toStem τ.toStem ∈ x.colors
  sec : ∀ F ∈ x.colors, ∀ e : Finset ℕ, e.Nonempty → e ⊂ F.dim → ∀ y ∈ secCodes x e,
    ColorCode.sec F e y ∈ x.colors

/-- Legality at a positive stage. -/
theorem legal_iff {γ : Th} (hγ : ¬ γ.IsZero) {c : Cond} {x : Datum} :
    c ∈ (spec γ).legal x ↔ c ∈ Cset spec γ ∧ PreLegal γ x ∧ Closed x := by
  rw [spec_legal_pos hγ]
  constructor
  · rintro ⟨hc, hsm, hlist, hcodes, hcol, hdop, hsec⟩
    exact ⟨hc, ⟨hsm.1, hsm.2.1, hsm.2.2.1, hlist, fun t ξ y hy =>
      ⟨(hsm.2.2.2.1 t ξ y hy).1, (hsm.2.2.2.1 t ξ y hy).2, hcodes t ξ y hy⟩,
      fun F hF => ⟨(hcol F hF).1, (hcol F hF).2, (hsm.2.2.2.2 F hF).1, (hsm.2.2.2.2 F hF).2⟩⟩,
      ⟨hdop, hsec⟩⟩
  · rintro ⟨hc, hP, hC⟩
    exact ⟨hc, ⟨hP.listed_ctbl, hP.colors_ctbl, hP.seq_dom, fun t ξ y hy =>
      ⟨(hP.codes t ξ y hy).1, (hP.codes t ξ y hy).2.1⟩, fun F hF =>
      ⟨(hP.colors F hF).2.2.1, (hP.colors F hF).2.2.2⟩⟩, hP.listed,
      fun t ξ y hy => (hP.codes t ξ y hy).2.2, fun F hF => ⟨(hP.colors F hF).1,
      (hP.colors F hF).2.1⟩, hC.dop, hC.sec⟩

theorem PreLegal.small {γ : Th} {x : Datum} (h : PreLegal γ x) : x.Small :=
  ⟨h.listed_ctbl, h.colors_ctbl, h.seq_dom, fun t ξ y hy => ⟨(h.codes t ξ y hy).1,
    (h.codes t ξ y hy).2.1⟩, fun F hF => ⟨(h.colors F hF).2.2.1, (h.colors F hF).2.2.2⟩⟩

theorem PreLegal.seq_none {γ : Th} {x : Datum} (h : PreLegal γ x) {t : Node} {ξ : Om1}
    (hξ : x.height ≤ ξ) : x.seq t ξ = none := by
  by_contra hne
  exact absurd (h.seq_dom t ξ hne).2 (not_lt.2 hξ)

theorem PreLegal.seq_none_of_not_listed {γ : Th} {x : Datum} (h : PreLegal γ x) {t : Node}
    (ht : t ∉ x.listed) (ξ : Om1) : x.seq t ξ = none := by
  by_contra hne
  exact ht (h.seq_dom t ξ hne).1

theorem PreLegal.codes_ctbl {γ : Th} {x : Datum} (h : PreLegal γ x) : x.codes.Countable := by
  have : Countable x.listed := h.listed_ctbl.to_subtype
  have : Countable (Set.Iio x.height) := (Om1.countable_Iio _).to_subtype
  refine (Set.countable_range fun a : x.listed × Set.Iio x.height =>
    (x.seq a.1.1 a.2.1).getD ⟨∅⟩).mono ?_
  rintro y ⟨t, ξ, hy⟩
  have hd := h.seq_dom t ξ (by rw [hy]; exact Option.some_ne_none y)
  refine ⟨(⟨t, hd.1⟩, ⟨ξ, hd.2⟩), ?_⟩
  show (x.seq t ξ).getD ⟨∅⟩ = y
  rw [hy]
  rfl

theorem PreLegal.code_facts {γ : Th} {x : Datum} (h : PreLegal γ x) {y : PCode}
    (hy : y ∈ x.codes) : y.nodes ⊆ Dlt γ ∧ y.Ctbl ∧ ∀ w ∈ y.words, w.Fin := by
  obtain ⟨t, ξ, hty⟩ := hy
  have ht : t ∈ x.listed := (h.seq_dom t ξ (by rw [hty]; exact Option.some_ne_none y)).1
  have hok := h.codes t ξ y hty
  exact ⟨hok.2.2.trans (pred_subset_of_mem_spec_nodes (h.listed ht)), hok.1, hok.2.1⟩

/-- Legality does not depend on the prefix (beyond its being a condition). -/
theorem legal_of_mem {ξ : Th} {r r₀ : Cond} {x : Datum} (hr : r ∈ Cset spec ξ)
    (h : r₀ ∈ (spec ξ).legal x) : r ∈ (spec ξ).legal x := by
  rw [spec_legal] at h ⊢
  split_ifs at h ⊢
  · exact ⟨hr, h.2⟩
  · exact ⟨hr, h.2⟩

theorem colors_dim {ξ : Th} {r : Cond} {x : Datum} (h : r ∈ (spec ξ).legal x) :
    ∀ F ∈ x.colors, F.dim.Nonempty := by
  rw [spec_legal] at h
  split_ifs at h
  · intro F hF
    rw [h.2] at hF
    exact absurd hF (Set.notMem_empty F)
  · exact fun F hF => (h.2.2.2.2.1 F hF).1

/-- The forced rules hold when there are no nonblank new places on the old listed nodes. -/
theorem posRules_of_noNew {H : Th → LayerSpec} {γ : Th} {x' x : Datum}
    (hdim : ∀ F ∈ x.colors, F.dim.Nonempty)
    (hnew : ∀ t ∈ x.listed, ∀ ξ, x.height ≤ ξ → ξ < x'.height → x'.seq t ξ = none)
    (c : CT H γ) : c ⊩ posRules H γ x' x := by
  unfold posRules
  refine forces_iInf.2 fun F => forces_iInf.2 fun hF => forces_iInf.2 fun ts =>
    forces_iInf.2 fun ξs => forces_iInf.2 fun hN => ?_
  exfalso
  obtain ⟨i, hi⟩ := hdim F hF
  obtain ⟨h1, h2, h3, h4⟩ := hN.1 i hi
  exact h4 (hnew _ h1 _ h2 h3)

/-- The shape part of the strengthening relation at a positive stage (rule (i) included). -/
structure Ext (x' x : Datum) : Prop where
  listed : x.listed ⊆ x'.listed
  height : x.height ≤ x'.height
  seq : ∀ t ∈ x.listed, ∀ ξ < x.height, x'.seq t ξ = x.seq t ξ
  colors : x.colors ⊆ x'.colors
  copies : ∀ t ∈ x.listed, ∀ t' ∈ x.listed, t.pred = t'.pred →
    ∀ ξ, x.height ≤ ξ → ξ < x'.height → x'.seq t ξ = x'.seq t' ξ

theorem Ext.refl (x : Datum) : Ext x x :=
  ⟨subset_rfl, le_rfl, fun _ _ _ _ => rfl, subset_rfl,
    fun _ _ _ _ _ _ h1 h2 => absurd h2 (not_lt.2 h1)⟩

theorem Ext.trans {x'' x' x : Datum} (h2 : Ext x'' x') (h1 : Ext x' x) : Ext x'' x where
  listed := h1.listed.trans h2.listed
  height := h1.height.trans h2.height
  seq t ht ξ hξ :=
    (h2.seq t (h1.listed ht) ξ (lt_of_lt_of_le hξ h1.height)).trans (h1.seq t ht ξ hξ)
  colors := h1.colors.trans h2.colors
  copies t ht t' ht' hp ξ h1ξ h2ξ := by
    by_cases hξ : ξ < x'.height
    · rw [h2.seq t (h1.listed ht) ξ hξ, h2.seq t' (h1.listed ht') ξ hξ]
      exact h1.copies t ht t' ht' hp ξ h1ξ hξ
    · exact h2.copies t (h1.listed ht) t' (h1.listed ht') hp ξ (not_lt.1 hξ) h2ξ

/-- Strengthening at a positive stage. -/
theorem le_iff {γ : Th} (hγ : ¬ γ.IsZero) {c : Cond} {x' x : Datum} :
    c ∈ (spec γ).le x' x ↔ ∃ hc : c ∈ Cset spec γ, Ext x' x ∧
      (⟨c, hc⟩ : CT spec γ) ⊩ posRules spec γ x' x := by
  rw [spec_le_pos hγ]
  constructor
  · rintro ⟨hc, h1, h2, h3, h4, h5, h6⟩
    exact ⟨hc, ⟨h1, h2, h3, h4, h5⟩, h6⟩
  · rintro ⟨hc, ⟨h1, h2, h3, h4, h5⟩, h6⟩
    exact ⟨hc, h1, h2, h3, h4, h5, h6⟩

/-! ## Single steps of the order of `C_α`, prefix replacement -/

/-- Stagewise criterion for one step `r ≤ r'` of the order of `C_α`: at each stage `η < α`,
assuming that the prefix of `r` below `η` is a condition stronger than that of `r'`, the entry of
`r` at `η` is legal and strengthens that of `r'`. -/
theorem step_of_layers {α : WithTop Th} {r r' : Cond} (hr' : r' ∈ Cs α) (hs : r.Small)
    (hz : ∀ η : Th, ¬ (η : WithTop Th) < α → r η = Datum.empty)
    (h : ∀ η : Th, (η : WithTop Th) < α → r.restrict η ∈ Cset spec η →
      Cle η (r.restrict η) (r'.restrict η) →
      r.restrict η ∈ (spec η).legal (r η) ∧ r.restrict η ∈ (spec η).le (r η) (r' η)) :
    r ∈ Cs α ∧ Rle spec α r r' := by
  have key : ∀ η : Th, (η : WithTop Th) < α →
      r.restrict η ∈ (spec η).legal (r η) ∧ r.restrict η ∈ (spec η).le (r η) (r' η) := by
    intro η
    induction η using WellFoundedLT.induction with
    | _ η IH =>
      intro hηα
      have hlt : ∀ ξ < η, (ξ : WithTop Th) < α := fun ξ hξ =>
        lt_trans (Th.coe_lt_coe.2 hξ) hηα
      have hm : r.restrict η ∈ Cset spec η :=
        mem_Cset_of_layers hs fun ξ hξ => (IH ξ hξ (hlt ξ hξ)).1
      exact h η hηα hm (CLe_of_Rle hm (restrict_mem_Cset hr' hηα.le)
        (rle_restrict_of fun ξ hξ => (IH ξ hξ (hlt ξ hξ)).2))
  exact ⟨⟨hs, hz, fun η hη => (key η hη).1⟩, fun η hη => (key η hη).2⟩

/-- `c` below `γ`, the entry `x` at `γ`, `p` above `γ`. -/
def put (c p : Cond) (γ : Th) (x : Datum) : Cond :=
  fun ξ => if ξ < γ then c ξ else if ξ = γ then x else p ξ

theorem put_lt {c p : Cond} {γ ξ : Th} {x : Datum} (h : ξ < γ) : put c p γ x ξ = c ξ := ite_eq_left h

theorem put_self {c p : Cond} {γ : Th} {x : Datum} : put c p γ x γ = x := by
  simp [put]

theorem put_gt {c p : Cond} {γ ξ : Th} {x : Datum} (h : γ < ξ) : put c p γ x ξ = p ξ := by
  simp [put, not_lt.2 h.le, h.ne']

theorem put_restrict_of_le {c p : Cond} {γ η : Th} {x : Datum} (h : η ≤ γ) :
    (put c p γ x).restrict η = c.restrict η := by
  funext ξ
  by_cases hξ : ξ < η
  · rw [Cond.restrict_of_lt _ hξ, Cond.restrict_of_lt _ hξ, put_lt (lt_of_lt_of_le hξ h)]
  · rw [Cond.restrict_of_not_lt _ hξ, Cond.restrict_of_not_lt _ hξ]

theorem put_small {c p : Cond} (hc : c.Small) (hp : p.Small) (γ : Th) {x : Datum}
    (hx : x.Small) : (put c p γ x).Small := by
  refine ⟨((hc.1.union hp.1).union (Set.countable_singleton γ)).mono fun ξ hξ => ?_, fun ξ => ?_⟩
  · rcases lt_trichotomy ξ γ with h | h | h
    · left; left
      show c ξ ≠ Datum.empty
      rw [← put_lt (c := c) (p := p) (x := x) h]; exact hξ
    · right; exact h
    · left; right
      show p ξ ≠ Datum.empty
      rw [← put_gt (c := c) (p := p) (x := x) h]; exact hξ
  · rcases lt_trichotomy ξ γ with h | h | h
    · rw [put_lt h]; exact hc.2 ξ
    · rw [h, put_self]; exact hx
    · rw [put_gt h]; exact hp.2 ξ

/-- Replacing the prefix below `γ` by a stronger `c` and the entry at `γ` by an entry `x` that is
legal and strengthens `p γ` over `c` gives a condition of `C_α` below `p` (with
`splice_mem` for the substitution of a stronger prefix). -/
theorem put_mem_le {α : WithTop Th} {γ : Th} (hγα : (γ : WithTop Th) < α) {p : Cond}
    (hp : p ∈ Cs α) {c : Cond} (hcp : Cle γ c (p.restrict γ))
    {x : Datum} (hxs : x.Small) (hxl : c ∈ (spec γ).legal x)
    (hxle : c ∈ (spec γ).le x (p γ)) :
    put c p γ x ∈ Cs α ∧ Cle α (put c p γ x) p := by
  have hc : c ∈ Cset spec γ := hcp.1
  obtain ⟨hsm, hsle⟩ := splice_mem hγα.le hp hcp
  have hstep : put c p γ x ∈ Cs α ∧ Rle spec α (put c p γ x) (c.splice p γ) := by
    refine step_of_layers hsm (put_small hc.1 hp.1 γ hxs) ?_ ?_
    · intro η hη
      have hγη : γ < η := by
        by_contra h'
        exact hη (lt_of_le_of_lt (Th.coe_le_coe.2 (not_lt.1 h')) hγα)
      rw [put_gt hγη]
      exact hp.2.1 η hη
    · intro η hηα hη _
      rcases lt_trichotomy η γ with hlt | heq | hgt
      · rw [put_lt hlt, Cond.splice_of_lt c p hlt, put_restrict_of_le hlt.le]
        have hl : c.restrict η ∈ (spec η).legal (c η) := hc.2.2 η (Th.coe_lt_coe.2 hlt)
        exact ⟨hl, le_refl_of_legal hl⟩
      · subst heq
        rw [put_self, Cond.splice_of_not_lt c p (lt_irrefl _), put_restrict_of_le le_rfl,
          restrict_eq_self_of_mem hc le_rfl]
        exact ⟨hxl, hxle⟩
      · rw [put_gt hgt, Cond.splice_of_not_lt c p (not_lt.2 hgt.le)]
        have hl' : (c.splice p γ).restrict η ∈ (spec η).legal (p η) := by
          have := hsm.2.2 η hηα
          rwa [Cond.splice_of_not_lt c p (not_lt.2 hgt.le)] at this
        have hl := legal_of_mem hη hl'
        exact ⟨hl, le_refl_of_legal hl⟩
  exact ⟨hstep.1, CLe.trans (CLe_of_Rle hstep.1 hsm hstep.2) hsle⟩

theorem put_restrict_eq {p : Cond} {γ ξ : Th} {x : Datum} (h : ξ ≠ γ) :
    put (p.restrict γ) p γ x ξ = p ξ := by
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [put_lt h', Cond.restrict_of_lt _ h']
  · rw [put_gt h']

/-! ## Facts about codes -/

theorem PtCode.empty_words : (⟨∅⟩ : PCode).words = ∅ := by
  ext w
  simp [PtCode.words]

theorem PCode.empty_nodes : PCode.nodes (⟨∅⟩ : PCode) = ∅ := by
  ext n
  simp [PCode.nodes, PtCode.words]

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

/-! ## Closure of color sets under (1) and sections -/

/-- Tuples of point codes of `Y` at the coordinates `e`, the empty code elsewhere. -/
def secSet (Y : Set PCode) (e : Finset ℕ) : Set (ℕ → PCode) :=
  {y | (∀ i ∈ e, y i ∈ Y) ∧ ∀ i, i ∉ e → y i = ⟨∅⟩}

theorem secCodes_eq (x : Datum) (e : Finset ℕ) : secCodes x e = secSet x.codes e := rfl

/-- The colors obtained from `F` by one formal projection (1). -/
def dopItems (F : CCode) : Set CCode :=
  {G | ∃ e : Finset ℕ, e.Nonempty ∧ e ⊂ F.dim ∧ ∃ σ τ : FStem (F.dim \ e),
    Crossing (F.dim \ e) σ.toStem τ.toStem ∧ G = .dop F e σ.toStem τ.toStem}

/-- The colors obtained from `F` by one section at a tuple of codes of `Y`. -/
def secItems (Y : Set PCode) (F : CCode) : Set CCode :=
  {G | ∃ e : Finset ℕ, e.Nonempty ∧ e ⊂ F.dim ∧ ∃ y ∈ secSet Y e, G = .sec F e y}

/-- One closure step. -/
def colorStep (Y : Set PCode) (S : Set CCode) : Set CCode :=
  S ∪ ⋃ F ∈ S, (dopItems F ∪ secItems Y F)

/-- The closure of a set of colors under (1) and under sections at tuples of codes of `Y`. -/
def colorClosure (Y : Set PCode) (S : Set CCode) : Set CCode := ⋃ n : ℕ, (colorStep Y)^[n] S

theorem subset_colorClosure (Y : Set PCode) (S : Set CCode) : S ⊆ colorClosure Y S :=
  fun _ hF => Set.mem_iUnion.2 ⟨0, hF⟩

theorem step_subset_colorClosure {Y : Set PCode} {S : Set CCode} {F : CCode}
    (hF : F ∈ colorClosure Y S) : dopItems F ∪ secItems Y F ⊆ colorClosure Y S := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hF
  intro G hG
  refine Set.mem_iUnion.2 ⟨n + 1, ?_⟩
  rw [Function.iterate_succ_apply']
  exact Or.inr (Set.mem_biUnion hn hG)

theorem dop_mem_colorClosure {Y : Set PCode} {S : Set CCode} {F : CCode}
    (hF : F ∈ colorClosure Y S) {e : Finset ℕ} (he : e.Nonempty) (hes : e ⊂ F.dim)
    (σ τ : FStem (F.dim \ e)) (hc : Crossing (F.dim \ e) σ.toStem τ.toStem) :
    ColorCode.dop F e σ.toStem τ.toStem ∈ colorClosure Y S :=
  step_subset_colorClosure hF (Or.inl ⟨e, he, hes, σ, τ, hc, rfl⟩)

theorem sec_mem_colorClosure {Y : Set PCode} {S : Set CCode} {F : CCode}
    (hF : F ∈ colorClosure Y S) {e : Finset ℕ} (he : e.Nonempty) (hes : e ⊂ F.dim)
    {y : ℕ → PCode} (hy : y ∈ secSet Y e) : ColorCode.sec F e y ∈ colorClosure Y S :=
  step_subset_colorClosure hF (Or.inr ⟨e, he, hes, y, hy, rfl⟩)

theorem colorClosure_induction {Y : Set PCode} {S : Set CCode} {P : CCode → Prop}
    (hS : ∀ F ∈ S, P F) (hdop : ∀ F, P F → ∀ G ∈ dopItems F, P G)
    (hsec : ∀ F, P F → ∀ G ∈ secItems Y F, P G) : ∀ F ∈ colorClosure Y S, P F := by
  have key : ∀ n : ℕ, ∀ F ∈ (colorStep Y)^[n] S, P F := by
    intro n
    induction n with
    | zero => exact hS
    | succ n IH =>
      intro F hF
      rw [Function.iterate_succ_apply'] at hF
      rcases hF with hF | hF
      · exact IH F hF
      · obtain ⟨G, hG, hFG⟩ := Set.mem_iUnion₂.1 hF
        rcases hFG with h | h
        · exact hdop G (IH G hG) F h
        · exact hsec G (IH G hG) F h
  intro F hF
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hF
  exact key n F hn

theorem colorClosure_mono {Y Y' : Set PCode} {S S' : Set CCode} (hY : Y ⊆ Y') (hS : S ⊆ S') :
    colorClosure Y S ⊆ colorClosure Y' S' := fun F hF =>
  colorClosure_induction (P := fun F => F ∈ colorClosure Y' S')
    (fun F hF => subset_colorClosure Y' S' (hS hF))
    (fun F hF G hG => step_subset_colorClosure hF (Or.inl hG))
    (fun F hF G hG => by
      obtain ⟨e, he, hes, y, hy, rfl⟩ := hG
      exact sec_mem_colorClosure hF he hes ⟨fun i hi => hY (hy.1 i hi), hy.2⟩) F hF

theorem secSet_countable {Y : Set PCode} (hY : Y.Countable) (e : Finset ℕ) :
    (secSet Y e).Countable := by
  have : Countable Y := hY.to_subtype
  refine (Set.countable_range fun f : ↥e → Y => fun i =>
    if h : i ∈ e then (f ⟨i, h⟩).1 else (⟨∅⟩ : PCode)).mono ?_
  intro y hy
  refine ⟨fun i => ⟨y i.1, hy.1 i.1 i.2⟩, ?_⟩
  funext i
  by_cases h : i ∈ e
  · dsimp only
    rw [dite_eq_left h]
  · dsimp only
    rw [dite_eq_right h, hy.2 i h]

theorem dopItems_countable (F : CCode) : (dopItems F).Countable := by
  refine (Set.countable_iUnion fun e : Finset ℕ =>
    Set.countable_range fun στ : FStem (F.dim \ e) × FStem (F.dim \ e) =>
      (ColorCode.dop F e στ.1.toStem στ.2.toStem : CCode)).mono ?_
  rintro _ ⟨e, -, -, σ, τ, -, rfl⟩
  exact Set.mem_iUnion.2 ⟨e, (σ, τ), rfl⟩

theorem secItems_countable {Y : Set PCode} (hY : Y.Countable) (F : CCode) :
    (secItems Y F).Countable := by
  refine (Set.countable_iUnion fun e : Finset ℕ =>
    (secSet_countable hY e).image fun y => (ColorCode.sec F e y : CCode)).mono ?_
  rintro _ ⟨e, -, -, y, hy, rfl⟩
  exact Set.mem_iUnion.2 ⟨e, y, hy, rfl⟩

theorem colorClosure_countable {Y : Set PCode} {S : Set CCode} (hY : Y.Countable)
    (hS : S.Countable) : (colorClosure Y S).Countable := by
  refine Set.countable_iUnion fun n => ?_
  induction n with
  | zero => exact hS
  | succ n IH =>
    rw [Function.iterate_succ_apply']
    exact IH.union (IH.biUnion fun F _ => (dopItems_countable F).union (secItems_countable hY F))

/-- The entry with its colors closed under (1) and sections at its codes. -/
def _root_.OCA.Datum.close (x : Datum) : Datum :=
  ⟨x.listed, x.height, x.seq, colorClosure x.codes x.colors⟩

theorem PreLegal.secSet_facts {γ : Th} {x : Datum} (h : PreLegal γ x)
    {e : Finset ℕ} {y : ℕ → PCode} (hy : y ∈ secSet x.codes e) (i : ℕ) :
    (y i).nodes ⊆ Dlt γ ∧ (y i).Ctbl ∧ ∀ w ∈ (y i).words, w.Fin := by
  by_cases hi : i ∈ e
  · exact h.code_facts (hy.1 i hi)
  · rw [hy.2 i hi, PCode.empty_nodes, PtCode.empty_words]
    exact ⟨Set.empty_subset _, Set.countable_empty, fun w hw => hw.elim⟩

/-- Closing the colors of a pre-legal entry gives a legal entry. -/
theorem PreLegal.close {γ : Th} (_hγ : ¬ γ.IsZero) {x : Datum} (h : PreLegal γ x) :
    PreLegal γ x.close ∧ Closed x.close := by
  have hcl : ∀ F ∈ colorClosure x.codes x.colors, ColorOK γ F := by
    refine colorClosure_induction h.colors ?_ ?_
    · rintro F hF _ ⟨e, he, -, σ, τ, -, rfl⟩
      exact ⟨he, hF.2.1, hF.2.2.1, hF.2.2.2⟩
    · rintro F hF _ ⟨e, -, hes, y, hy, rfl⟩
      refine ⟨Finset.sdiff_nonempty.2 hes.2, ?_, ⟨hF.2.2.1, fun i => (h.secSet_facts hy i).2.1⟩,
        ?_⟩
      · rw [CCode.nodes_sec]
        exact Set.union_subset hF.2.1 (Set.iUnion_subset fun i => (h.secSet_facts hy i).1)
      · rintro w (hw | hw)
        · exact hF.2.2.2 w hw
        · obtain ⟨i, hw⟩ := Set.mem_iUnion.1 hw
          exact (h.secSet_facts hy i).2.2 w hw
  exact ⟨⟨h.listed_ctbl, colorClosure_countable h.codes_ctbl h.colors_ctbl, h.seq_dom, h.listed,
    h.codes, hcl⟩, ⟨fun F hF e he hes σ τ hc => dop_mem_colorClosure hF he hes σ τ hc,
    fun F hF e he hes y hy => sec_mem_colorClosure hF he hes hy⟩⟩

/-! ## Extending an entry without tests -/

/-- The sequences of `Datum.extend`: old listed nodes keep theirs (blank above the old height),
new nodes `t ∈ N` get `s t` below `ζ`. -/
def extSeq (x : Datum) (ζ : Om1) (N : Set Node) (s : Node → Om1 → Option PCode) (t : Node)
    (ξ : Om1) : Option PCode :=
  if t ∈ x.listed then x.seq t ξ else if t ∈ N ∧ ξ < ζ then s t ξ else none

/-- Raise the height to `ζ` using blanks, list the nodes `N` with the initial sequences `s`, add
the colors `S`, and take the closure. -/
def _root_.OCA.Datum.extend (x : Datum) (ζ : Om1) (N : Set Node) (s : Node → Om1 → Option PCode)
    (S : Set CCode) : Datum :=
  Datum.close ⟨x.listed ∪ N, ζ, extSeq x ζ N s, x.colors ∪ S⟩

section Extend

variable {x : Datum} {ζ : Om1} {N : Set Node} {s : Node → Om1 → Option PCode} {S : Set CCode}

theorem extend_listed : (x.extend ζ N s S).listed = x.listed ∪ N := rfl

theorem extend_height : (x.extend ζ N s S).height = ζ := rfl

theorem extend_seq : (x.extend ζ N s S).seq = extSeq x ζ N s := rfl

theorem extend_colors : (x.extend ζ N s S).colors =
    colorClosure (x.extend ζ N s S).codes (x.colors ∪ S) := rfl

theorem extSeq_old {t : Node} {ξ : Om1} (ht : t ∈ x.listed) : extSeq x ζ N s t ξ = x.seq t ξ := by
  unfold extSeq
  rw [ite_eq_left ht]

theorem extSeq_new {t : Node} {ξ : Om1} (ht : t ∉ x.listed) (htN : t ∈ N) (hξ : ξ < ζ) :
    extSeq x ζ N s t ξ = s t ξ := by
  unfold extSeq
  rw [ite_eq_right ht, ite_eq_left ⟨htN, hξ⟩]

theorem extSeq_none {t : Node} {ξ : Om1} (ht : t ∉ x.listed) (h : ¬ (t ∈ N ∧ ξ < ζ)) :
    extSeq x ζ N s t ξ = none := by
  unfold extSeq
  rw [ite_eq_right ht, ite_eq_right h]

theorem subset_extend_colors : x.colors ∪ S ⊆ (x.extend ζ N s S).colors :=
  subset_colorClosure _ _

end Extend

/-- The hypotheses of `Datum.extend` at a positive stage `γ`. -/
structure ExtOK (γ : Th) (x : Datum) (ζ : Om1) (N : Set Node) (s : Node → Om1 → Option PCode)
    (S : Set CCode) : Prop where
  height : x.height ≤ ζ
  nodes_ctbl : N.Countable
  nodes : N ⊆ D γ
  codes : ∀ t ∈ N, t ∉ x.listed → ∀ ξ < ζ, ∀ y, s t ξ = some y → CodeOK t y
  colors_ctbl : S.Countable
  colors : ∀ F ∈ S, ColorOK γ F

theorem extend_preLegal {γ : Th} (hγ : ¬ γ.IsZero) {x : Datum} (hx : PreLegal γ x) {ζ : Om1}
    {N : Set Node} {s : Node → Om1 → Option PCode} {S : Set CCode} (h : ExtOK γ x ζ N s S) :
    PreLegal γ (x.extend ζ N s S) ∧ Closed (x.extend ζ N s S) := by
  refine PreLegal.close hγ ⟨hx.listed_ctbl.union h.nodes_ctbl, hx.colors_ctbl.union h.colors_ctbl,
    fun t ξ hne => ?_, Set.union_subset hx.listed h.nodes, fun t ξ y hy => ?_, ?_⟩
  · show t ∈ x.listed ∪ N ∧ ξ < ζ
    by_cases ht : t ∈ x.listed
    · change extSeq x ζ N s t ξ ≠ none at hne
      rw [extSeq_old ht] at hne
      exact ⟨Or.inl ht, lt_of_lt_of_le (hx.seq_dom t ξ hne).2 h.height⟩
    · by_cases h2 : t ∈ N ∧ ξ < ζ
      · exact ⟨Or.inr h2.1, h2.2⟩
      · change extSeq x ζ N s t ξ ≠ none at hne
        exact absurd (extSeq_none ht h2) hne
  · change extSeq x ζ N s t ξ = some y at hy
    by_cases ht : t ∈ x.listed
    · rw [extSeq_old ht] at hy
      exact hx.codes t ξ y hy
    · by_cases h2 : t ∈ N ∧ ξ < ζ
      · rw [extSeq_new ht h2.1 h2.2] at hy
        exact h.codes t h2.1 ht ξ h2.2 y hy
      · rw [extSeq_none ht h2] at hy
        exact (Option.some_ne_none y hy.symm).elim
  · rintro F (hF | hF)
    · exact hx.colors F hF
    · exact h.colors F hF

theorem extend_ext {γ : Th} {x : Datum} (hx : PreLegal γ x) {ζ : Om1} {N : Set Node}
    {s : Node → Om1 → Option PCode} {S : Set CCode} (hζ : x.height ≤ ζ) :
    Ext (x.extend ζ N s S) x where
  listed := Set.subset_union_left
  height := hζ
  seq t ht _ _ := extSeq_old ht
  colors := Set.subset_union_left.trans subset_extend_colors
  copies t ht t' ht' _ ξ h1 _ := by
    show extSeq x ζ N s t ξ = extSeq x ζ N s t' ξ
    rw [extSeq_old ht, extSeq_old ht', hx.seq_none h1, hx.seq_none h1]

/-- §3.3: "at unchanged height we may list further nodes or add colors, taking the indicated
closure; we may increase heights using blanks".  No test is required. -/
theorem extend_legal_le {γ : Th} (hγ : ¬ γ.IsZero) {c : Cond} (hc : c ∈ Cset spec γ)
    {x : Datum} (hx : PreLegal γ x) {ζ : Om1} {N : Set Node} {s : Node → Om1 → Option PCode}
    {S : Set CCode} (h : ExtOK γ x ζ N s S) :
    c ∈ (spec γ).legal (x.extend ζ N s S) ∧ c ∈ (spec γ).le (x.extend ζ N s S) x := by
  obtain ⟨hP, hC⟩ := extend_preLegal hγ hx h
  refine ⟨(legal_iff hγ).2 ⟨hc, hP, hC⟩, (le_iff hγ).2 ⟨hc, extend_ext hx h.height, ?_⟩⟩
  refine posRules_of_noNew (fun F hF => (hx.colors F hF).1) (fun t ht ξ h1 _ => ?_) _
  show extSeq x ζ N s t ξ = none
  rw [extSeq_old ht, hx.seq_none h1]

/-! ## Extending at countably many stages at once -/

/-- At the stages of `U` apply `Datum.extend`; elsewhere keep `k`. -/
def _root_.OCA.Cond.extendAll (k : Cond) (U : Set Th) (ζ : Th → Om1) (N : Th → Set Node)
    (s : Th → Node → Om1 → Option PCode) (S : Th → Set CCode) : Cond :=
  fun γ => if γ ∈ U then (k γ).extend (ζ γ) (N γ) (s γ) (S γ) else k γ

section ExtendAll

variable {k : Cond} {U : Set Th} {ζ : Th → Om1} {N : Th → Set Node}
  {s : Th → Node → Om1 → Option PCode} {S : Th → Set CCode}

theorem extendAll_of_mem {γ : Th} (h : γ ∈ U) :
    k.extendAll U ζ N s S γ = (k γ).extend (ζ γ) (N γ) (s γ) (S γ) := ite_eq_left h

theorem extendAll_of_not_mem {γ : Th} (h : γ ∉ U) : k.extendAll U ζ N s S γ = k γ := ite_eq_right h

/-- PreLegal entries of a condition at positive stages. -/
theorem preLegal_of_mem {α : WithTop Th} {p : Cond} (hp : p ∈ Cs α) {γ : Th} (hγ : ¬ γ.IsZero)
    (hγα : (γ : WithTop Th) < α) : PreLegal γ (p γ) :=
  ((legal_iff hγ).1 (hp.2.2 γ hγα)).2.1

/-- §3.3: extending (raising heights with blanks, listing nodes with initial sequences, adding
colors, closing) at countably many positive stages at once gives a stronger condition. -/
theorem extendAll_mem_le {α : WithTop Th} (hk : k ∈ Cs α) (hU : U.Countable)
    (hok : ∀ γ ∈ U, (γ : WithTop Th) < α ∧ ¬ γ.IsZero ∧
      ExtOK γ (k γ) (ζ γ) (N γ) (s γ) (S γ)) :
    k.extendAll U ζ N s S ∈ Cs α ∧ Rle spec α (k.extendAll U ζ N s S) k := by
  refine step_of_layers hk ⟨(hk.1.1.union hU).mono fun η hη => ?_, fun η => ?_⟩ ?_ ?_
  · by_cases h : η ∈ U
    · exact Or.inr h
    · left
      show k η ≠ Datum.empty
      rw [← extendAll_of_not_mem (k := k) (ζ := ζ) (N := N) (s := s) (S := S) h]
      exact hη
  · by_cases h : η ∈ U
    · rw [extendAll_of_mem h]
      obtain ⟨hηα, hη0, hE⟩ := hok η h
      exact (extend_preLegal hη0 (preLegal_of_mem hk hη0 hηα) hE).1.small
    · rw [extendAll_of_not_mem h]
      exact hk.1.2 η
  · intro η hη
    have h : η ∉ U := fun h => hη (hok η h).1
    rw [extendAll_of_not_mem h]
    exact hk.2.1 η hη
  · intro η hηα hη _
    by_cases h : η ∈ U
    · rw [extendAll_of_mem h]
      obtain ⟨-, hη0, hE⟩ := hok η h
      exact extend_legal_le hη0 hη (preLegal_of_mem hk hη0 hηα) hE
    · rw [extendAll_of_not_mem h]
      have hl := legal_of_mem hη (hk.2.2 η hηα)
      exact ⟨hl, le_refl_of_legal hl⟩

theorem extendAll_mem_cle {α : WithTop Th} (hk : k ∈ Cs α) (hU : U.Countable)
    (hok : ∀ γ ∈ U, (γ : WithTop Th) < α ∧ ¬ γ.IsZero ∧
      ExtOK γ (k γ) (ζ γ) (N γ) (s γ) (S γ)) :
    k.extendAll U ζ N s S ∈ Cs α ∧ Cle α (k.extendAll U ζ N s S) k := by
  obtain ⟨h1, h2⟩ := extendAll_mem_le hk hU hok
  exact ⟨h1, CLe_of_Rle h1 hk h2⟩

end ExtendAll

/-- `Datum.extend` at a single positive stage `γ < α`; the other stages are unchanged. -/
theorem extend_mem_le {α : WithTop Th} {γ : Th} (hγ : ¬ γ.IsZero) (hγα : (γ : WithTop Th) < α)
    {p : Cond} (hp : p ∈ Cs α) {ζ : Om1} {N : Set Node} {s : Node → Om1 → Option PCode}
    {S : Set CCode} (h : ExtOK γ (p γ) ζ N s S) :
    ∃ q ∈ Cs α, Cle α q p ∧ q γ = (p γ).extend ζ N s S ∧ ∀ ξ, ξ ≠ γ → q ξ = p ξ := by
  obtain ⟨hq, hqp⟩ := extendAll_mem_cle (k := p) (U := {γ}) (ζ := fun _ => ζ) (N := fun _ => N)
    (s := fun _ => s) (S := fun _ => S) hp (Set.countable_singleton γ)
    (fun η hη => by rw [Set.mem_singleton_iff.1 hη]; exact ⟨hγα, hγ, h⟩)
  exact ⟨_, hq, hqp, extendAll_of_mem rfl,
    fun ξ hξ => extendAll_of_not_mem (Set.mem_singleton_iff.not.2 hξ)⟩

/-- §3.3: "we may increase heights using blanks". -/
theorem raise_mem_le {α : WithTop Th} {γ : Th} (hγ : ¬ γ.IsZero) (hγα : (γ : WithTop Th) < α)
    {p : Cond} (hp : p ∈ Cs α) {ζ : Om1} (hζ : (p γ).height ≤ ζ) :
    ∃ q ∈ Cs α, Cle α q p ∧ (q γ).listed = (p γ).listed ∧ (q γ).height = ζ ∧
      (∀ t ξ, (q γ).seq t ξ = (p γ).seq t ξ) ∧ (p γ).colors ⊆ (q γ).colors ∧
      ∀ ξ, ξ ≠ γ → q ξ = p ξ := by
  have hx := preLegal_of_mem hp hγ hγα
  obtain ⟨q, hq, hqp, hqγ, hqo⟩ := extend_mem_le (N := ∅) (s := fun _ _ => none) (S := ∅) hγ hγα hp
    ⟨hζ, Set.countable_empty, Set.empty_subset _, fun _ h => h.elim, Set.countable_empty,
      fun _ h => h.elim⟩
  refine ⟨q, hq, hqp, by rw [hqγ, extend_listed, Set.union_empty], by rw [hqγ]; rfl,
    fun t ξ => ?_, by rw [hqγ]; exact Set.subset_union_left.trans subset_extend_colors, hqo⟩
  rw [hqγ, extend_seq]
  by_cases ht : t ∈ (p γ).listed
  · exact extSeq_old ht
  · rw [extSeq_none ht (fun h => h.1), hx.seq_none_of_not_listed ht]

/-- §3.3: "at unchanged height we may list further nodes or add colors, taking the indicated
closure". -/
theorem addNodes_mem_le {α : WithTop Th} {γ : Th} (hγ : ¬ γ.IsZero) (hγα : (γ : WithTop Th) < α)
    {p : Cond} (hp : p ∈ Cs α) {N : Set Node} {s : Node → Om1 → Option PCode} {S : Set CCode}
    (hN : N.Countable) (hND : N ⊆ D γ)
    (hs : ∀ t ∈ N, t ∉ (p γ).listed → ∀ ξ < (p γ).height, ∀ y, s t ξ = some y → CodeOK t y)
    (hS : S.Countable) (hSok : ∀ F ∈ S, ColorOK γ F) :
    ∃ q ∈ Cs α, Cle α q p ∧ q γ = (p γ).extend (p γ).height N s S ∧ ∀ ξ, ξ ≠ γ → q ξ = p ξ :=
  extend_mem_le hγ hγα hp ⟨le_rfl, hN, hND, hs, hS, hSok⟩

/-! ## Writing new terms -/

/-- The sequences of `Datum.write`: unchanged below the old height, `f` on the listed nodes on the
new interval `[ℓ, ζ)`. -/
def wrSeq (x : Datum) (ζ : Om1) (f : Node → Om1 → Option PCode) (t : Node) (ξ : Om1) :
    Option PCode :=
  if ξ < x.height then x.seq t ξ else if t ∈ x.listed ∧ ξ < ζ then f t ξ else none

/-- Write the terms `f` at the listed nodes on the interval `[ℓ, ζ)` and close the colors. -/
def _root_.OCA.Datum.write (x : Datum) (ζ : Om1) (f : Node → Om1 → Option PCode) : Datum :=
  Datum.close ⟨x.listed, ζ, wrSeq x ζ f, x.colors⟩

section Write

variable {x : Datum} {ζ : Om1} {f : Node → Om1 → Option PCode}

theorem write_listed : (x.write ζ f).listed = x.listed := rfl

theorem write_height : (x.write ζ f).height = ζ := rfl

theorem write_seq : (x.write ζ f).seq = wrSeq x ζ f := rfl

theorem subset_write_colors : x.colors ⊆ (x.write ζ f).colors := subset_colorClosure _ _

theorem wrSeq_old {t : Node} {ξ : Om1} (hξ : ξ < x.height) : wrSeq x ζ f t ξ = x.seq t ξ := by
  unfold wrSeq
  rw [ite_eq_left hξ]

theorem wrSeq_new {t : Node} {ξ : Om1} (hξ : ¬ ξ < x.height) (ht : t ∈ x.listed) (hζ : ξ < ζ) :
    wrSeq x ζ f t ξ = f t ξ := by
  unfold wrSeq
  rw [ite_eq_right hξ, ite_eq_left ⟨ht, hζ⟩]

theorem wrSeq_none {t : Node} {ξ : Om1} (hξ : ¬ ξ < x.height) (h : ¬ (t ∈ x.listed ∧ ξ < ζ)) :
    wrSeq x ζ f t ξ = none := by
  unfold wrSeq
  rw [ite_eq_right hξ, ite_eq_right h]

end Write

/-- §3.2: writing new terms at the listed nodes on a new interval, copies agreeing (rule (i)),
codes supported by the predecessors, the tests of rule (ii) forced by the prefix `c`. -/
theorem write_legal_le {γ : Th} (hγ : ¬ γ.IsZero) {c : Cond} (hc : c ∈ Cset spec γ)
    {x : Datum} (hx : PreLegal γ x) {ζ : Om1} (hζ : x.height ≤ ζ)
    {f : Node → Om1 → Option PCode}
    (hcop : ∀ t ∈ x.listed, ∀ t' ∈ x.listed, t.pred = t'.pred →
      ∀ ξ, x.height ≤ ξ → ξ < ζ → f t ξ = f t' ξ)
    (hf : ∀ t ∈ x.listed, ∀ ξ, x.height ≤ ξ → ξ < ζ → ∀ y, f t ξ = some y → CodeOK t y)
    (hr : ∀ F ∈ x.colors, ∀ (ts : ℕ → Node) (ξs : ℕ → Om1),
      NewSlots (x.write ζ f) x F.dim ts ξs → c ∈ forcedOne spec γ
        (memF wordAtom F (fun i => codeBits (tupleCodes (x.write ζ f) ts ξs i))).valᶜ) :
    c ∈ (spec γ).legal (x.write ζ f) ∧ c ∈ (spec γ).le (x.write ζ f) x := by
  have hP : PreLegal γ (⟨x.listed, ζ, wrSeq x ζ f, x.colors⟩ : Datum) := by
    refine ⟨hx.listed_ctbl, hx.colors_ctbl, fun t ξ hne => ?_, hx.listed, fun t ξ y hy => ?_,
      hx.colors⟩
    · change wrSeq x ζ f t ξ ≠ none at hne
      show t ∈ x.listed ∧ ξ < ζ
      by_cases hξ : ξ < x.height
      · rw [wrSeq_old hξ] at hne
        exact ⟨(hx.seq_dom t ξ hne).1, lt_of_lt_of_le hξ hζ⟩
      · by_cases h2 : t ∈ x.listed ∧ ξ < ζ
        · exact h2
        · exact absurd (wrSeq_none hξ h2) hne
    · change wrSeq x ζ f t ξ = some y at hy
      by_cases hξ : ξ < x.height
      · rw [wrSeq_old hξ] at hy
        exact hx.codes t ξ y hy
      · by_cases h2 : t ∈ x.listed ∧ ξ < ζ
        · rw [wrSeq_new hξ h2.1 h2.2] at hy
          exact hf t h2.1 ξ (not_lt.1 hξ) h2.2 y hy
        · rw [wrSeq_none hξ h2] at hy
          exact (Option.some_ne_none y hy.symm).elim
  obtain ⟨hP', hC'⟩ := hP.close hγ
  refine ⟨(legal_iff hγ).2 ⟨hc, hP', hC'⟩, (le_iff hγ).2 ⟨hc, ⟨subset_rfl, hζ,
    fun t _ ξ hξ => wrSeq_old hξ, subset_write_colors, fun t ht t' ht' hp ξ h1 h2 => ?_⟩,
    (forces_posRules_iff ⟨c, hc⟩).2 hr⟩⟩
  show wrSeq x ζ f t ξ = wrSeq x ζ f t' ξ
  have h2' : ξ < ζ := h2
  rw [wrSeq_new (not_lt.2 h1) ht h2', wrSeq_new (not_lt.2 h1) ht' h2']
  exact hcop t ht t' ht' hp ξ h1 h2'

/-- Writing new terms at a stage `γ < α` over a stronger prefix `c`. -/
theorem write_mem_le {α : WithTop Th} {γ : Th} (hγ : ¬ γ.IsZero) (hγα : (γ : WithTop Th) < α)
    {p : Cond} (hp : p ∈ Cs α) {c : Cond} (hcp : Cle γ c (p.restrict γ))
    {ζ : Om1} (hζ : (p γ).height ≤ ζ) {f : Node → Om1 → Option PCode}
    (hcop : ∀ t ∈ (p γ).listed, ∀ t' ∈ (p γ).listed, t.pred = t'.pred →
      ∀ ξ, (p γ).height ≤ ξ → ξ < ζ → f t ξ = f t' ξ)
    (hf : ∀ t ∈ (p γ).listed, ∀ ξ, (p γ).height ≤ ξ → ξ < ζ → ∀ y, f t ξ = some y →
      CodeOK t y)
    (hr : ∀ F ∈ (p γ).colors, ∀ (ts : ℕ → Node) (ξs : ℕ → Om1),
      NewSlots ((p γ).write ζ f) (p γ) F.dim ts ξs → c ∈ forcedOne spec γ
        (memF wordAtom F (fun i => codeBits (tupleCodes ((p γ).write ζ f) ts ξs i))).valᶜ) :
    put c p γ ((p γ).write ζ f) ∈ Cs α ∧ Cle α (put c p γ ((p γ).write ζ f)) p := by
  have hx := preLegal_of_mem hp hγ hγα
  obtain ⟨hl, hle⟩ := write_legal_le hγ hcp.1 hx hζ hcop hf hr
  exact put_mem_le hγα hp hcp ((legal_iff hγ).1 hl).2.1.small hl hle

/-- The terms of `Datum.writeAll`: the code `y` at the index `ℓ` at the copies over `A`. -/
def allCode (x : Datum) (A : Set Node) (y : PCode) (t : Node) (ξ : Om1) : Option PCode :=
  if ξ = x.height ∧ t.pred = A then some y else none

/-- Write the same code `y` at the index `ℓ` (the old height) at every listed copy over `A`, raise
the height to `ζ` (blanks elsewhere) and close the colors. -/
def _root_.OCA.Datum.writeAll (x : Datum) (ζ : Om1) (A : Set Node) (y : PCode) : Datum :=
  x.write ζ (allCode x A y)

theorem writeAll_seq_eq {x : Datum} {ζ : Om1} {A : Set Node} {y : PCode} (hζ : x.height < ζ)
    {t : Node} (ht : t ∈ x.listed) (hA : t.pred = A) :
    (x.writeAll ζ A y).seq t x.height = some y := by
  show wrSeq x ζ (allCode x A y) t x.height = some y
  rw [wrSeq_new (lt_irrefl _) ht hζ]
  unfold allCode
  rw [ite_eq_left ⟨rfl, hA⟩]

/-- The tests for `Datum.writeAll` reduce to the unary tests: all new terms represent the single
position `(A, ℓ)`. -/
theorem writeAll_rules {H : Th → LayerSpec} {γ : Th} {x : Datum} (hdim : ∀ F ∈ x.colors,
    F.dim.Nonempty) {ζ : Om1} {A : Set Node} {y : PCode} {c : Cond}
    (hu : ∀ F ∈ x.colors, ∀ i, F.dim = {i} →
      c ∈ forcedOne H γ (memF wordAtom F (fun _ => codeBits y)).valᶜ) :
    ∀ F ∈ x.colors, ∀ (ts : ℕ → Node) (ξs : ℕ → Om1),
      NewSlots (x.writeAll ζ A y) x F.dim ts ξs → c ∈ forcedOne H γ
        (memF wordAtom F (fun i => codeBits (tupleCodes (x.writeAll ζ A y) ts ξs i))).valᶜ := by
  intro F hF ts ξs hN
  have hpos : ∀ j ∈ F.dim, ξs j = x.height ∧ (ts j).pred = A := by
    intro j hj
    obtain ⟨h1, h2, h3, h4⟩ := hN.1 j hj
    change wrSeq x ζ (allCode x A y) (ts j) (ξs j) ≠ none at h4
    rw [wrSeq_new (not_lt.2 h2) h1 (show ξs j < ζ from h3)] at h4
    unfold allCode at h4
    by_contra hc
    exact h4 (ite_eq_right hc)
  obtain ⟨i, hi⟩ := hdim F hF
  have hFi : F.dim = {i} := by
    ext j
    rw [Finset.mem_singleton]
    refine ⟨fun hj => ?_, fun hj => hj ▸ hi⟩
    by_contra hji
    apply hN.2 j hj i hi hji
    rw [(hpos j hj).1, (hpos j hj).2, (hpos i hi).1, (hpos i hi).2]
  have hcodes : ∀ j ∈ F.dim, codeBits (H := H) (cv := cliqueVal H) (α := (γ : WithTop Th))
      (β := (γ : WithTop Th)) (tupleCodes (x.writeAll ζ A y) ts ξs j) = codeBits y := by
    intro j hj
    obtain ⟨h1, h2, h3, -⟩ := hN.1 j hj
    unfold tupleCodes
    rw [show (x.writeAll ζ A y).seq (ts j) (ξs j) = some y by
      rw [(hpos j hj).1]; exact writeAll_seq_eq (lt_of_le_of_lt h2 h3) h1 (hpos j hj).2]
    rfl
  rw [memF_congr wordAtom hcodes]
  exact hu F hF i hFi

/-- Proposition 7.1: replace the prefix below `γ` by a stronger `c` and write the same code `y`
(supported by `A`) at the index `ℓ` at every listed copy over `A`, raising the height to `ζ > ℓ`;
only the unary colors have to be avoided. -/
theorem writeAll_mem_le {α : WithTop Th} {γ : Th} (hγ : ¬ γ.IsZero) (hγα : (γ : WithTop Th) < α)
    {p : Cond} (hp : p ∈ Cs α) {c : Cond} (hcp : Cle γ c (p.restrict γ))
    {ζ : Om1} (hζ : (p γ).height < ζ) {A : Set Node} {y : PCode}
    (hy : y.Ctbl ∧ (∀ w ∈ y.words, w.Fin) ∧ y.nodes ⊆ A)
    (hu : ∀ F ∈ (p γ).colors, ∀ i, F.dim = {i} →
      c ∈ forcedOne spec γ (memF wordAtom F (fun _ => codeBits y)).valᶜ) :
    put c p γ ((p γ).writeAll ζ A y) ∈ Cs α ∧ Cle α (put c p γ ((p γ).writeAll ζ A y)) p ∧
      put c p γ ((p γ).writeAll ζ A y) γ = (p γ).writeAll ζ A y := by
  have hx := preLegal_of_mem hp hγ hγα
  refine ⟨(write_mem_le hγ hγα hp hcp hζ.le ?_ ?_ ?_).1,
    (write_mem_le hγ hγα hp hcp hζ.le ?_ ?_ ?_).2, put_self⟩
  all_goals first
    | (intro t _ t' _ hpr ξ _ _
       unfold allCode
       rw [hpr])
    | (intro t _ ξ _ _ z hz
       unfold allCode at hz
       split_ifs at hz with h
       · cases hz
         exact ⟨hy.1, hy.2.1, h.2 ▸ hy.2.2⟩)
    | exact writeAll_rules (fun F hF => (hx.colors F hF).1) hu

/-! ## Along the order -/

/-- Listed nodes, heights, old sequences and colors are kept along the order of `C_α`, and copies
listed in the weaker condition agree on the new interval (rule (i)). -/
theorem ext_of_cle {α : WithTop Th} {γ : Th} (hγ : ¬ γ.IsZero) (hγα : (γ : WithTop Th) < α)
    {q p : Cond} (h : Cle α q p) : Ext (q γ) (p γ) := by
  obtain ⟨hq, hp, hle⟩ := h
  change Relation.ReflTransGen (fun a b : CT spec α => Rle spec α a.val b.val) ⟨q, hq⟩ ⟨p, hp⟩
    at hle
  suffices H : ∀ b : CT spec α,
      Relation.ReflTransGen (fun a b : CT spec α => Rle spec α a.val b.val) ⟨q, hq⟩ b →
        Ext (q γ) (b.val γ) from H _ hle
  intro b hb
  induction hb with
  | refl => exact Ext.refl _
  | tail _ hbc IH =>
    obtain ⟨-, hE, -⟩ := (le_iff hγ).1 (hbc γ hγα)
    exact Ext.trans IH hE

/-- §3.3: "any two copies agree from the height of a condition listing them both". -/
theorem copies_agree_of_cle {α : WithTop Th} {γ : Th} (hγ : ¬ γ.IsZero)
    (hγα : (γ : WithTop Th) < α) {q p : Cond} (h : Cle α q p) {t t' : Node}
    (ht : t ∈ (p γ).listed) (ht' : t' ∈ (p γ).listed) (hpr : t.pred = t'.pred) {ξ : Om1}
    (h1 : (p γ).height ≤ ξ) (h2 : ξ < (q γ).height) : (q γ).seq t ξ = (q γ).seq t' ξ :=
  (ext_of_cle hγ hγα h).copies t ht t' ht' hpr ξ h1 h2

/-- §3.3: every node of a positive stage gets listed, with any countable height: the generic gives
a sequence of length `ω₁` at every positive-stage node. -/
theorem dense_listed {α : WithTop Th} {γ : Th} (hγ : ¬ γ.IsZero) (hγα : (γ : WithTop Th) < α)
    {p : Cond} (hp : p ∈ Cs α) {T : Set Node} (hT : T.Countable) (hTD : T ⊆ D γ) (ζ : Om1) :
    ∃ q ∈ Cs α, Cle α q p ∧ T ⊆ (q γ).listed ∧ ζ ≤ (q γ).height ∧ ∀ ξ, ξ ≠ γ → q ξ = p ξ := by
  obtain ⟨q, hq, hqp, hqγ, hqo⟩ := extend_mem_le (ζ := max ζ (p γ).height) (N := T)
    (s := fun _ _ => none) (S := ∅) hγ hγα hp
    ⟨le_max_right _ _, hT, hTD, fun _ _ _ _ _ y h => (Option.some_ne_none y h.symm).elim, Set.countable_empty,
      fun _ h => h.elim⟩
  refine ⟨q, hq, hqp, ?_, ?_, hqo⟩
  · rw [hqγ, extend_listed]
    exact Set.subset_union_right
  · rw [hqγ, extend_height]
    exact le_max_left _ _

/-- Formula (2) along one step: if `r` strengthens the entry `x` to `x'` at the positive stage
`γ`, every tuple of nonblank new places of nodes listed in `x`, at distinct positions, avoids every
color of `x` of the same arity, as forced by the prefix `r`. -/
theorem avoid_of_le {γ : Th} (hγ : ¬ γ.IsZero) {r : Cond} {x' x : Datum}
    (h : r ∈ (spec γ).le x' x) {F : CCode} (hF : F ∈ x.colors)
    {ts : ℕ → Node} {ξs : ℕ → Om1} (hN : NewSlots x' x F.dim ts ξs) :
    r ∈ forcedOne spec γ (memF wordAtom F (fun i => codeBits (tupleCodes x' ts ξs i))).valᶜ := by
  obtain ⟨hr, -, hrule⟩ := (le_iff hγ).1 h
  exact (forces_posRules_iff ⟨r, hr⟩).1 hrule F hF ts ξs hN

/-- Formula (2) along the order of `C_α` (transitivity, `Rle_of_CLe`): if `r ≤ q`, every tuple
of nonblank places of `r` on nodes listed in `q`, from the height of `q` on, at distinct
positions, avoids every color of `q` at `γ` of the same arity, as forced by `r|γ`. -/
theorem avoid_of_cle {α : WithTop Th} {γ : Th} (hγ : ¬ γ.IsZero) (hγα : (γ : WithTop Th) < α)
    {r q : Cond} (h : Cle α r q) {F : CCode} (hF : F ∈ (q γ).colors)
    {ts : ℕ → Node} {ξs : ℕ → Om1} (hN : NewSlots (r γ) (q γ) F.dim ts ξs) :
    r.restrict γ ∈ forcedOne spec γ
      (memF wordAtom F (fun i => codeBits (tupleCodes (r γ) ts ξs i))).valᶜ :=
  avoid_of_le hγ (Rle_of_CLe h γ hγα) hF hN

/-- §3.3, formula (3), the condition: below any condition, countably many nodes `T ⊆ D(γ)` and colors
`Fs` on `D_{<γ}` are put into the entry at `γ` without raising the height; `τ` is its height. -/
theorem tail_add {α : WithTop Th} {γ : Th} (hγ : ¬ γ.IsZero) (hγα : (γ : WithTop Th) < α)
    {p : Cond} (hp : p ∈ Cs α) {T : Set Node} (hT : T.Countable) (hTD : T ⊆ D γ)
    {Fs : Set CCode} (hFs : Fs.Countable) (hFok : ∀ F ∈ Fs, ColorOK γ F) :
    ∃ q ∈ Cs α, Cle α q p ∧ T ⊆ (q γ).listed ∧ Fs ⊆ (q γ).colors ∧
      (q γ).height = (p γ).height ∧ ∀ ξ, ξ ≠ γ → q ξ = p ξ := by
  obtain ⟨q, hq, hqp, hqγ, hqo⟩ := addNodes_mem_le (s := fun _ _ => none) hγ hγα hp hT hTD
    (fun _ _ _ _ _ y h => (Option.some_ne_none y h.symm).elim) hFs hFok
  refine ⟨q, hq, hqp, ?_, ?_, by rw [hqγ]; rfl, hqo⟩
  · rw [hqγ, extend_listed]
    exact Set.subset_union_right
  · rw [hqγ]
    exact Set.subset_union_right.trans subset_extend_colors

/-- §3.3, formula (3): for countably many nodes `T ⊆ D(γ)` (in particular a finite list) and countably
many colors `Fs` on `D_{<γ}`, below any condition there is `q` (with `τ` its height at `γ`) such
that along every further strengthening `r ≤ q`, every tuple of nonblank places of nodes of `T`
with indices at least `τ` (below the height of `r`), at distinct positions, is forced by `r|γ`
(i.e. `r|γ ⊩_{C_γ} 1_{S_γ} ⊩`) to avoid each color of `Fs` of the same arity.  The copies of `T`
also agree from `τ` on (`copies_agree_of_cle`). -/
theorem tail {α : WithTop Th} {γ : Th} (hγ : ¬ γ.IsZero) (hγα : (γ : WithTop Th) < α)
    {p : Cond} (hp : p ∈ Cs α) {T : Set Node} (hT : T.Countable) (hTD : T ⊆ D γ)
    {Fs : Set CCode} (hFs : Fs.Countable) (hFok : ∀ F ∈ Fs, ColorOK γ F) :
    ∃ q ∈ Cs α, Cle α q p ∧ T ⊆ (q γ).listed ∧ Fs ⊆ (q γ).colors ∧
      (q γ).height = (p γ).height ∧ (∀ ξ, ξ ≠ γ → q ξ = p ξ) ∧
      ∀ r, Cle α r q → ∀ F ∈ Fs, ∀ (ts : ℕ → Node) (ξs : ℕ → Om1),
        (∀ i ∈ F.dim, ts i ∈ T ∧ (q γ).height ≤ ξs i ∧ ξs i < (r γ).height ∧
          (r γ).seq (ts i) (ξs i) ≠ none) →
        (∀ i ∈ F.dim, ∀ i' ∈ F.dim, i ≠ i' → ((ts i).pred, ξs i) ≠ ((ts i').pred, ξs i')) →
        r.restrict γ ∈ forcedOne spec γ
          (memF wordAtom F (fun i => codeBits (tupleCodes (r γ) ts ξs i))).valᶜ := by
  obtain ⟨q, hq, hqp, hT', hF', hh, ho⟩ := tail_add hγ hγα hp hT hTD hFs hFok
  refine ⟨q, hq, hqp, hT', hF', hh, ho, fun r hr F hF ts ξs h1 h2 => ?_⟩
  exact avoid_of_cle hγ hγα hr (hF' hF)
    ⟨fun i hi => ⟨hT' (h1 i hi).1, (h1 i hi).2.1, (h1 i hi).2.2.1, (h1 i hi).2.2.2⟩, h2⟩

/-! ## Short forms -/

/-- Listing a node of a positive stage (used by Lemma 6.1). -/
theorem exists_list {α : WithTop Th} {γ : Th} (hγ : ¬ γ.IsZero) (hγα : (γ : WithTop Th) < α)
    {q : Cond} (hq : q ∈ Cs α) {t : Node} (ht : t ∈ D γ) :
    ∃ q', Cle α q' q ∧ t ∈ (q' γ).listed := by
  obtain ⟨q', -, hq'q, hT, -, -⟩ := dense_listed hγ hγα hq (Set.countable_singleton t)
    (Set.singleton_subset_iff.2 ht) Om1.zero
  exact ⟨q', hq'q, hT (Set.mem_singleton t)⟩

/-- Raising a height (used by Lemma 6.1). -/
theorem exists_raise {α : WithTop Th} {γ : Th} (hγ : ¬ γ.IsZero) (hγα : (γ : WithTop Th) < α)
    {q : Cond} (hq : q ∈ Cs α) (ζ : Om1) :
    ∃ q', Cle α q' q ∧ ζ ≤ (q' γ).height := by
  obtain ⟨q', -, hq'q, -, hζ, -⟩ := dense_listed hγ hγα hq Set.countable_empty
    (Set.empty_subset _) ζ
  exact ⟨q', hq'q, hζ⟩

/-- Adding a color (used by Lemma 6.1). -/
theorem exists_color {α : WithTop Th} {γ : Th} (hγ : ¬ γ.IsZero) (hγα : (γ : WithTop Th) < α)
    {q : Cond} (hq : q ∈ Cs α) {F : CCode} (hF : ColorOK γ F) :
    ∃ q', Cle α q' q ∧ F ∈ (q' γ).colors := by
  obtain ⟨q', -, hq'q, -, hF', -, -⟩ := tail_add hγ hγα hq Set.countable_empty
    (Set.empty_subset _) (Set.countable_singleton F)
    (fun G hG => by rw [Set.mem_singleton_iff.1 hG]; exact hF)
  exact ⟨q', hq'q, hF' (Set.mem_singleton F)⟩

/-- At unchanged height further nodes can be listed (used by Proposition 4.2). -/
theorem list_nodes {α : WithTop Th} {γ : Th} (hγ : ¬ γ.IsZero) (hγα : (γ : WithTop Th) < α)
    (T : Set Node) (hT : T.Finite) (hTD : T ⊆ D γ) (p : C α) :
    ∃ p' ≤ p, T ⊆ (p'.val γ).listed := by
  obtain ⟨q, hq, hqp, hTq, -, -⟩ := dense_listed hγ hγα p.mem hT.countable hTD Om1.zero
  obtain ⟨_, _, hle⟩ := hqp
  exact ⟨⟨q, hq⟩, hle, hTq⟩

/-! ## Reading a term of the sequence -/

/-- Extension keeps the written places. -/
theorem seq_mono {α : WithTop Th} {q p : Cond} (h : Cle α q p) {ξ : Th} {t : Node} {ζ : Om1}
    {y : PCode} (hy : (p ξ).seq t ζ = some y) : (q ξ).seq t ζ = some y := by
  by_cases hξ : ξ.IsZero
  · rw [Cset.eq_empty_of_isZero h.2.1 hξ] at hy
    cases hy
  by_cases hξα : (ξ : WithTop Th) < α
  · have hE := ext_of_cle hξ hξα h
    obtain ⟨ht, hζ, -⟩ := (Cset.nodes_pos h.2.1 hξα hξ).2.1 t ζ y hy
    rw [hE.seq t ht ζ hζ, hy]
  · rw [h.2.1.2.1 ξ hξα] at hy
    cases hy

/-- `[w ∈ Ġ]` is downward closed. -/
theorem wordAtom_down {α β : WithTop Th} (w : Word) :
    ∀ a ∈ (wordAtom w : Set (Pt α β)), ∀ c ≤ a, c ∈ (wordAtom w : Set (Pt α β)) :=
  fun _ ha _ hc => le_trans hc.2 ha

theorem codeBits_down {α β : WithTop Th} (y : PCode) (n : ℕ) (b : Bool) :
    ∀ a ∈ (codeBits y : Bits (Pt α β)) n b, ∀ c ≤ a, c ∈ (codeBits y : Bits (Pt α β)) n b := by
  intro a ha c hc
  obtain ⟨w, hw, haw⟩ := Set.mem_iUnion₂.1 ha
  exact Set.mem_iUnion₂.2 ⟨w, hw, wordAtom_down w a haw c hc⟩

section Slots

variable {α β : WithTop Th}

theorem filledAtom_down {γ : Th} (t : Node) (ξ : Om1) :
    ∀ a ∈ (filledAtom γ t ξ : Set (Pt α β)), ∀ b ≤ a, b ∈ (filledAtom γ t ξ : Set (Pt α β)) := by
  intro a ha b hb
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (show (a.val.1 γ).seq t ξ ≠ none from ha)
  exact ne_of_eq_of_ne (seq_mono ⟨b.mem.1, a.mem.1, hb.1⟩ hy) (Option.some_ne_none y)

theorem slotBits_down {κ : Th} (t : Node) (ξ : Om1) (n : ℕ) (b : Bool) :
    ∀ a ∈ (slotBits κ t ξ : Bits (Pt α β)) n b, ∀ c ≤ a, c ∈ (slotBits κ t ξ : Bits (Pt α β)) n b := by
  rintro a ⟨y, hy, w, hw, haw⟩ c hc
  exact ⟨y, seq_mono ⟨c.mem.1, a.mem.1, hc.1⟩ hy, w, hw, le_trans hc.2 haw⟩

/-- Where a condition writes `y` at `(t, ξ)`, the name `w_{t,ξ}` equals `y`. -/
theorem forces_eqF_slot {κ : Th} {t : Node} {ξ : Om1} {y : PCode} {z : Pt α β}
    (hz : (z.val.1 κ).seq t ξ = some y) :
    z ⊩ (eqF (codeBits y : Bits (Pt α β)) (slotBits κ t ξ)).val := by
  refine forces_eqF_of_agree (codeBits_down y) (slotBits_down t ξ) fun n b u hu => ?_
  have hu' : (u.val.1 κ).seq t ξ = some y := seq_mono ⟨u.mem.1, z.mem.1, hu.1⟩ hz
  constructor
  · intro h
    obtain ⟨w, hw, huw⟩ := Set.mem_iUnion₂.1 h
    exact ⟨y, hu', w, hw, huw⟩
  · rintro ⟨y', hy', w, hw, huw⟩
    rw [hu'] at hy'
    cases hy'
    exact Set.mem_iUnion₂.2 ⟨w, hw, huw⟩

end Slots

end Layers

end

end OCA
