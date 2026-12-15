import OCA.Construction.API

/-!
# PROOF.md §7: supports and counting over a set of nodes and layers

The elementary submodel `W` of §7 is replaced by a set of atoms (nodes and layers) closed under
explicit functions.  An object belongs to `W` when all the nodes and layers it uses are atoms.
This file proves that the nodes used by countably determined objects form countable sets, and that
there are at most `κ` objects (words, codes, side items, conditions) using only `κ` atoms, when
`ℵ₁ ≤ κ = κ^{ℵ₀}`.
-/

namespace OCA

open Cardinal OCA.Count

noncomputable section

namespace Sec7

/-! ## Supports are countable -/

theorem word_supp_finite {w : Word} (hw : w.Fin) : w.supp.Finite := by
  refine ((hw.1.image fun i => Node.cohen i).union (hw.2.image Prod.fst)).subset ?_
  rintro n (⟨i, rfl, hi⟩ | ⟨k, hk⟩)
  · exact Or.inl ⟨i, hi, rfl⟩
  · exact Or.inr ⟨(n, k), hk, rfl⟩

theorem pcode_words_countable {y : PCode} (hy : y.Ctbl) : y.words.Countable := by
  refine ((show y.entries.Countable from hy).image fun e => e.2.2).mono ?_
  rintro w ⟨n, b, h⟩
  exact ⟨(n, b, w), h, rfl⟩

theorem pcode_nodes_countable {y : PCode} (hy : y.Ctbl) (hw : ∀ w ∈ y.words, w.Fin) :
    y.nodes.Countable :=
  (pcode_words_countable hy).biUnion fun w h => (word_supp_finite (hw w h)).countable

theorem ccode_words_countable : ∀ {F : CCode}, F.Ctbl → F.words.Countable
  | .tree _ T, h => by
    refine ((show T.Countable from h).image Prod.snd).mono ?_
    rintro w ⟨σ, hσ⟩
    exact ⟨(σ, w), hσ, rfl⟩
  | .dop F _ _ _, h => ccode_words_countable (F := F) h
  | .sec F _ y, h =>
    (ccode_words_countable (F := F) h.1).union
      (Set.countable_iUnion fun i => pcode_words_countable (h.2 i))

theorem ccode_nodes_countable {F : CCode} (hF : F.Ctbl) (hw : ∀ w ∈ F.words, w.Fin) :
    F.nodes.Countable :=
  (ccode_words_countable hF).biUnion fun w h => (word_supp_finite (hw w h)).countable

/-! ## Nodes of layer data and conditions -/

theorem tdata_parents_sub {x : TData} : x.parents ⊆ x.nodes := fun _ h => Or.inl (Or.inl h)

theorem tdata_stem_sub {x : TData} {t : Node} {ξ : Om1} {y : PCode} (h : x.stem t ξ = some y) :
    y.nodes ⊆ x.nodes := fun _ hn =>
  Or.inl (Or.inr (Set.mem_iUnion.2 ⟨t, Set.mem_iUnion.2 ⟨ξ, Set.mem_iUnion₂.2 ⟨y, h, hn⟩⟩⟩))

theorem tdata_side_sub {x : TData} {s : SideItem} (hs : s ∈ x.side) :
    Set.range s.par ∪ s.F.nodes ⊆ x.nodes := fun _ hn => Or.inr (Set.mem_iUnion₂.2 ⟨s, hs, hn⟩)

theorem cond_t_sub {p : Cond} (ξ : Th) : (p ξ).t.nodes ⊆ p.nodes := fun _ h =>
  Set.mem_iUnion.2 ⟨ξ, Or.inl h⟩

theorem cond_r_sub {p : Cond} (ξ : Th) : (p ξ).r.nodes ⊆ p.nodes := fun _ h =>
  Set.mem_iUnion.2 ⟨ξ, Or.inr h⟩

theorem tdata_nodes_countable {x : TData} (hx : x.Small) : x.nodes.Countable := by
  obtain ⟨hp, hs, hst, hy, hF⟩ := hx
  refine (hp.union ?_).union ?_
  · have hsub : (⋃ t, ⋃ ξ, ⋃ y ∈ x.stem t ξ, PCode.nodes y) ⊆
        ⋃ t ∈ x.parents, ⋃ ξ ∈ Set.Iio x.height, ⋃ y ∈ x.stem t ξ, PCode.nodes y := by
      intro n hn
      obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hn
      obtain ⟨ξ, hξ⟩ := Set.mem_iUnion.1 ht
      obtain ⟨y, hy', hn'⟩ := Set.mem_iUnion₂.1 hξ
      have hne : x.stem t ξ ≠ none := by
        rw [show x.stem t ξ = some y from hy']
        exact Option.some_ne_none y
      exact Set.mem_iUnion₂.2 ⟨t, (hst t ξ hne).1, Set.mem_iUnion₂.2 ⟨ξ, (hst t ξ hne).2,
        Set.mem_iUnion₂.2 ⟨y, hy', hn'⟩⟩⟩
    refine (hp.biUnion fun t _ => (Om1.countable_Iio _).biUnion fun ξ _ => ?_).mono hsub
    cases h : x.stem t ξ with
    | none => simp
    | some y =>
      refine (pcode_nodes_countable (hy t ξ y h).1 (hy t ξ y h).2).mono ?_
      intro n hn
      obtain ⟨y', hy', hn'⟩ := Set.mem_iUnion₂.1 hn
      have : y' = y := Option.some_injective _ (hy'.symm.trans rfl)
      subst this
      exact hn'
  · exact hs.biUnion fun s hs' => (Set.countable_range s.par).union
      (ccode_nodes_countable (hF s hs').1 (hF s hs').2)

theorem cond_nodes_countable {p : Cond} (hp : p.Small) : p.nodes.Countable := by
  have hsub : p.nodes ⊆ ⋃ ξ ∈ p.supp, ((p ξ).t.nodes ∪ (p ξ).r.nodes) := by
    intro n hn
    obtain ⟨ξ, hξ⟩ := Set.mem_iUnion.1 hn
    by_cases h : p ξ = LDatum.empty
    · rw [h] at hξ
      exfalso
      rcases hξ with hξ | hξ
      · simp [LDatum.empty, TData.empty, TData.nodes] at hξ
      · simp [LDatum.empty, RData.empty] at hξ
    · exact Set.mem_iUnion₂.2 ⟨ξ, h, hξ⟩
  exact (hp.1.biUnion fun ξ _ => (tdata_nodes_countable (hp.2 ξ).1).union (hp.2 ξ).2.1).mono hsub

/-! ## Counting -/

section Counting

variable {κ : Cardinal.{0}}

theorem mk_Stem_le' (hκ : ℵ₀ ≤ κ) (hκω : κ ^ ℵ₀ = κ) : #Stem ≤ κ :=
  mk_arrow_nat_le hκω ((mk_list_le_max _).trans
    (max_le hκ ((lt_aleph0_of_finite (Fin 3)).le.trans hκ)))

/-- Small color codes of depth at most `n` using only the nodes of `A`. -/
def ccOn (A : Set Node) : ℕ → Set CCode
  | 0 => {F | ∃ d T, F = .tree d T ∧
      T ∈ {T : Set (Stem × Word) | T.Countable ∧
        T ⊆ (Set.univ : Set Stem) ×ˢ {w : Word | w.Fin ∧ w.supp ⊆ A}}}
  | n + 1 => ccOn A n ∪
      Set.range (fun x : ccOn A n × Finset ℕ × Stem × Stem =>
        ColorCode.dop x.1.1 x.2.1 x.2.2.1 x.2.2.2) ∪
      Set.range (fun x : ccOn A n × Finset ℕ ×
          (ℕ → {y : PCode | y.Ctbl ∧ (∀ w ∈ y.words, w.Fin) ∧ y.nodes ⊆ A}) =>
        ColorCode.sec x.1.1 x.2.1 fun i => (x.2.2 i).1)

/-- Small color codes using only the nodes of `A`. -/
def ccAll (A : Set Node) : Set CCode := ⋃ n, ccOn A n

theorem mem_ccAll {A : Set Node} : ∀ (F : CCode), F.Ctbl → (∀ w ∈ F.words, w.Fin) →
    F.nodes ⊆ A → F ∈ ccAll A
  | .tree d T, hc, hw, hA => by
    refine Set.mem_iUnion.2 ⟨0, d, T, rfl, hc, fun x hx => ⟨trivial, hw x.2 ⟨x.1, hx⟩, ?_⟩⟩
    intro n hn
    exact hA (Set.mem_iUnion₂.2 ⟨x.2, ⟨x.1, hx⟩, hn⟩)
  | .dop F e σ τ, hc, hw, hA => by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (mem_ccAll F hc hw hA)
    exact Set.mem_iUnion.2 ⟨n + 1, Or.inl (Or.inr ⟨(⟨F, hn⟩, e, σ, τ), rfl⟩)⟩
  | .sec F e y, hc, hw, hA => by
    have hF : CCode.nodes F ⊆ A := fun n hn => by
      obtain ⟨w, hw', hn'⟩ := Set.mem_iUnion₂.1 hn
      exact hA (Set.mem_iUnion₂.2 ⟨w, Or.inl hw', hn'⟩)
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (mem_ccAll F hc.1 (fun w h => hw w (Or.inl h)) hF)
    refine Set.mem_iUnion.2 ⟨n + 1, Or.inr ⟨(⟨F, hn⟩, e, fun i => ⟨y i, hc.2 i,
      fun w h => hw w (Or.inr (Set.mem_iUnion.2 ⟨i, h⟩)), ?_⟩), rfl⟩⟩
    intro m hm
    obtain ⟨w, hw', hm'⟩ := Set.mem_iUnion₂.1 hm
    exact hA (Set.mem_iUnion₂.2 ⟨w, Or.inr (Set.mem_iUnion.2 ⟨i, hw'⟩), hm'⟩)

theorem mk_ccOn_le (hκ1 : ℵ₁ ≤ κ) (hκω : κ ^ ℵ₀ = κ) {A : Set Node} (hA : #A ≤ κ) (n : ℕ) :
    #(ccOn A n) ≤ κ := by
  have hκ := aleph0_le_of_aleph_one_le hκ1
  have hPC := mk_codes_le hκ1 hκω hA
  have hSt := mk_Stem_le' hκ hκω
  induction n with
  | zero =>
    have hT := mk_ctblSub_le ((Set.univ : Set Stem) ×ˢ {w : Word | w.Fin ∧ w.supp ⊆ A}) hκ hκω
      (mk_prodSet_le hκ (mk_univ_le hSt) (mk_finWords_le hκ1 hκω hA))
    refine (mk_le_mk_of_subset (t := Set.range fun x : Finset ℕ × {T : Set (Stem × Word) |
      T.Countable ∧ T ⊆ (Set.univ : Set Stem) ×ˢ {w : Word | w.Fin ∧ w.supp ⊆ A}} =>
        ColorCode.tree x.1 x.2.1) ?_).trans (mk_range_le.trans (mk_prod_le hκ
          (mk_le_aleph0.trans hκ) hT))
    rintro F ⟨d, T, rfl, hT⟩
    exact ⟨(d, ⟨T, hT⟩), rfl⟩
  | succ n ih =>
    refine (mk_union_le _ _).trans (add_le_of_le hκ ((mk_union_le _ _).trans
      (add_le_of_le hκ ih (mk_range_le.trans ?_))) (mk_range_le.trans ?_))
    · exact mk_prod_le hκ ih (mk_prod_le hκ (mk_le_aleph0.trans hκ) (mk_prod_le hκ hSt hSt))
    · exact mk_prod_le hκ ih (mk_prod_le hκ (mk_le_aleph0.trans hκ) (mk_arrow_nat_le hκω hPC))

theorem mk_ccAll_le (hκ1 : ℵ₁ ≤ κ) (hκω : κ ^ ℵ₀ = κ) {A : Set Node} (hA : #A ≤ κ) :
    #(ccAll A) ≤ κ := by
  have hκ := aleph0_le_of_aleph_one_le hκ1
  refine (mk_iUnion_le _).trans (mul_le_of_le hκ (mk_le_aleph0.trans hκ) ?_)
  exact ciSup_le' (mk_ccOn_le hκ1 hκω hA)

/-- Small side items using only the nodes of `A`. -/
def sideOn (A : Set Node) : Set SideItem :=
  {s | s.F.Ctbl ∧ (∀ w ∈ s.F.words, w.Fin) ∧ s.F.nodes ⊆ A ∧ Set.range s.par ⊆ A}

theorem mk_sideOn_le (hκ1 : ℵ₁ ≤ κ) (hκω : κ ^ ℵ₀ = κ) {A : Set Node} (hA : #A ≤ κ) :
    #(sideOn A) ≤ κ := by
  have hκ := aleph0_le_of_aleph_one_le hκ1
  refine (mk_le_mk_of_subset (t := Set.range fun x : Finset ℕ × (ℕ → A) × ccAll A =>
      (⟨x.1, fun i => (x.2.1 i : Node), x.2.2.1⟩ : SideItem)) ?_).trans
    (mk_range_le.trans (mk_prod_le hκ (mk_le_aleph0.trans hκ)
      (mk_prod_le hκ (mk_arrow_nat_le hκω hA) (mk_ccAll_le hκ1 hκω hA))))
  intro s hs
  refine ⟨(s.d, fun i => ⟨s.par i, hs.2.2.2 ⟨i, rfl⟩⟩, ⟨s.F, mem_ccAll s.F hs.1 hs.2.1 hs.2.2.1⟩),
    rfl⟩

/-- Small `T` data using only the nodes of `A`. -/
def tOn (A : Set Node) : Set TData := {x | x.Small ∧ x.nodes ⊆ A}

theorem mk_tOn_le (hκ1 : ℵ₁ ≤ κ) (hκω : κ ^ ℵ₀ = κ) {A : Set Node} (hA : #A ≤ κ) :
    #(tOn A) ≤ κ := by
  have hκ := aleph0_le_of_aleph_one_le hκ1
  have hP := mk_ctblSub_le A hκ hκω hA
  have hS := mk_ctblSub_le (sideOn A) hκ hκω (mk_sideOn_le hκ1 hκω hA)
  have hF := mk_finSupp_le (κ := κ) (none : Option PCode) (A ×ˢ (Set.univ : Set Om1))
    (Option.some '' {y : PCode | y.Ctbl ∧ (∀ w ∈ y.words, w.Fin) ∧ y.nodes ⊆ A}) hκ hκω
    (mk_prodSet_le hκ hA (mk_univ_le (mk_Om1_le hκ1)))
    (mk_image_le.trans (mk_codes_le hκ1 hκω hA))
  refine (mk_le_mk_of_subset (t := Set.range fun x : {P : Set Node | P.Countable ∧ P ⊆ A} ×
      Om1 × {f : Node × Om1 → Option PCode | {a | f a ≠ none}.Countable ∧ ∀ a, f a ≠ none →
        a ∈ A ×ˢ (Set.univ : Set Om1) ∧
        f a ∈ Option.some '' {y : PCode | y.Ctbl ∧ (∀ w ∈ y.words, w.Fin) ∧ y.nodes ⊆ A}} ×
      {S : Set SideItem | S.Countable ∧ S ⊆ sideOn A} =>
      (⟨x.1.1, x.2.1, Function.curry x.2.2.1.1, x.2.2.2.1⟩ : TData)) ?_).trans
    (mk_range_le.trans (mk_prod_le hκ hP (mk_prod_le hκ (mk_Om1_le hκ1) (mk_prod_le hκ hF hS))))
  intro x hx
  obtain ⟨hxs, hxA⟩ := hx
  refine ⟨(⟨x.parents, hxs.1, tdata_parents_sub.trans hxA⟩, x.height,
    ⟨Function.uncurry x.stem, ?_, fun a ha => ⟨⟨?_, trivial⟩, ?_⟩⟩,
    ⟨x.side, hxs.2.1, fun s hs => ⟨(hxs.2.2.2.2 s hs).1, (hxs.2.2.2.2 s hs).2,
      (Set.subset_union_right.trans (tdata_side_sub hs)).trans hxA,
      (Set.subset_union_left.trans (tdata_side_sub hs)).trans hxA⟩⟩), rfl⟩
  · refine (hxs.1.prod (Om1.countable_Iio x.height)).mono fun a ha => ?_
    exact hxs.2.2.1 a.1 a.2 ha
  · exact tdata_parents_sub.trans hxA (hxs.2.2.1 a.1 a.2 ha).1
  · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists.1 ha
    have hy' : x.stem a.1 a.2 = some y := hy.symm
    exact ⟨y, ⟨(hxs.2.2.2.1 a.1 a.2 y hy').1, (hxs.2.2.2.1 a.1 a.2 y hy').2,
      (tdata_stem_sub hy').trans hxA⟩, hy⟩

/-- Small `R` data using only the nodes of `A`. -/
def rOn (A : Set Node) : Set RData := {x | x.Small ∧ x.nodes ⊆ A}

theorem mk_rOn_le (hκ1 : ℵ₁ ≤ κ) (hκω : κ ^ ℵ₀ = κ) {A : Set Node} (hA : #A ≤ κ) :
    #(rOn A) ≤ κ := by
  have hκ := aleph0_le_of_aleph_one_le hκ1
  have hP := mk_ctblSub_le A hκ hκω hA
  have hF := mk_finSupp_le (κ := κ) false (A ×ˢ (Set.univ : Set Om1)) (Set.univ : Set Bool) hκ
    hκω (mk_prodSet_le hκ hA (mk_univ_le (mk_Om1_le hκ1)))
    (mk_univ_le ((lt_aleph0_of_finite Bool).le.trans hκ))
  refine (mk_le_mk_of_subset (t := Set.range fun x : {P : Set Node | P.Countable ∧ P ⊆ A} ×
      Om1 × {f : Node × Om1 → Bool | {a | f a ≠ false}.Countable ∧ ∀ a, f a ≠ false →
        a ∈ A ×ˢ (Set.univ : Set Om1) ∧ f a ∈ (Set.univ : Set Bool)} =>
      (⟨x.1.1, x.2.1, Function.curry x.2.2.1⟩ : RData)) ?_).trans
    (mk_range_le.trans (mk_prod_le hκ hP (mk_prod_le hκ (mk_Om1_le hκ1) hF)))
  intro x hx
  refine ⟨(⟨x.nodes, hx.1.1, hx.2⟩, x.height,
    ⟨Function.uncurry x.str, ?_, fun a ha => ⟨⟨?_, trivial⟩, trivial⟩⟩), rfl⟩
  · refine (hx.1.1.prod (Om1.countable_Iio x.height)).mono fun a ha => ?_
    exact hx.1.2 a.1 a.2 (Bool.not_eq_false _ ▸ ha)
  · exact hx.2 (hx.1.2 a.1 a.2 (Bool.not_eq_false _ ▸ ha)).1

/-- Small conditions using only the nodes of `A` and the layers of `L`. -/
def condOn (A : Set Node) (L : Set Th) : Set Cond := {p | p.Small ∧ p.nodes ⊆ A ∧ p.supp ⊆ L}

theorem mk_condOn_le (hκ1 : ℵ₁ ≤ κ) (hκω : κ ^ ℵ₀ = κ) {A : Set Node} (hA : #A ≤ κ)
    {L : Set Th} (hL : #L ≤ κ) : #(condOn A L) ≤ κ := by
  have hκ := aleph0_le_of_aleph_one_le hκ1
  have hD : #{x : LDatum | x.t ∈ tOn A ∧ x.r ∈ rOn A} ≤ κ := by
    refine (mk_le_mk_of_subset (t := Set.range fun x : tOn A × rOn A =>
      (⟨x.1.1, x.2.1⟩ : LDatum))
      fun x (hx : x ∈ {x : LDatum | x.t ∈ tOn A ∧ x.r ∈ rOn A}) =>
        ⟨(⟨x.t, hx.1⟩, ⟨x.r, hx.2⟩), rfl⟩).trans
      (mk_range_le.trans (mk_prod_le hκ (mk_tOn_le hκ1 hκω hA) (mk_rOn_le hκ1 hκω hA)))
  refine (mk_le_mk_of_subset (t := {f : Th → LDatum | {a | f a ≠ LDatum.empty}.Countable ∧
    ∀ a, f a ≠ LDatum.empty → a ∈ L ∧ f a ∈ {x : LDatum | x.t ∈ tOn A ∧ x.r ∈ rOn A}})
    fun p (hp : p ∈ condOn A L) => ⟨hp.1.1, fun a ha => ⟨hp.2.2 ha,
      ⟨(hp.1.2 a).1, (cond_t_sub a).trans hp.2.1⟩,
      ⟨(hp.1.2 a).2, (cond_r_sub a).trans hp.2.1⟩⟩⟩).trans ?_
  exact mk_finSupp_le _ _ _ hκ hκω hL hD

/-- Sequences of small color codes using only the nodes of `A`. -/
def seqOn (A : Set Node) : Set (ℕ → CCode) :=
  {E | ∀ j, (E j).Ctbl ∧ (∀ w ∈ (E j).words, w.Fin) ∧ (E j).nodes ⊆ A}

theorem mk_seqOn_le (hκ1 : ℵ₁ ≤ κ) (hκω : κ ^ ℵ₀ = κ) {A : Set Node} (hA : #A ≤ κ) :
    #(seqOn A) ≤ κ := by
  refine (mk_le_mk_of_subset (t := Set.range fun f : ℕ → ccAll A => fun j => (f j).1)
    fun E (hE : E ∈ seqOn A) =>
      ⟨fun j => ⟨E j, mem_ccAll (E j) (hE j).1 (hE j).2.1 (hE j).2.2⟩, rfl⟩).trans
    (mk_range_le.trans (mk_arrow_nat_le hκω (mk_ccAll_le hκ1 hκω hA)))

end Counting

end Sec7

end

end OCA
