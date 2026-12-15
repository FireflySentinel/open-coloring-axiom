import OCA.Construction.API

/-!
# §7: supports and counting over a set of nodes and layers

The model `W` of the proof of Lemma 4.3 (used again in §7) is replaced by a set of atoms (nodes
and layers) closed under explicit functions; an object belongs to `W` when all the nodes and
layers it uses are atoms.  This file proves that the nodes used by countably determined objects
form countable sets, and that there are at most `κ` objects (words, codes, entries, conditions,
sequences of colors) using only `κ` atoms, when `ℵ₁ ≤ κ = κ^{ℵ₀}`.
-/

namespace OCA

open Cardinal OCA.Count

noncomputable section

namespace One

/-! ## Supports are countable -/

theorem word_supp_finite {w : Word} (hw : w.Fin) : w.supp.Finite := by
  refine ((hw.1.image fun i => Node.cohen i).union hw.2).subset ?_
  rintro n (⟨i, rfl, hi⟩ | hn)
  · exact Or.inl ⟨i, hi, rfl⟩
  · exact Or.inr hn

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

/-! ## Nodes of entries and conditions -/

theorem datum_listed_sub {x : Datum} : x.listed ⊆ x.nodes := fun _ h => Or.inl (Or.inl h)

theorem datum_code_sub {x : Datum} {y : PCode} (hy : y ∈ x.codes) : y.nodes ⊆ x.nodes :=
  fun _ hn => Or.inl (Or.inr (Set.mem_iUnion₂.2 ⟨y, hy, hn⟩))

theorem datum_seq_sub {x : Datum} {t : Node} {ξ : Om1} {y : PCode} (h : x.seq t ξ = some y) :
    y.nodes ⊆ x.nodes := datum_code_sub ⟨t, ξ, h⟩

theorem datum_color_sub {x : Datum} {F : CCode} (hF : F ∈ x.colors) : F.nodes ⊆ x.nodes :=
  fun _ hn => Or.inr (Set.mem_iUnion₂.2 ⟨F, hF, hn⟩)

theorem cond_datum_sub {p : Cond} (ξ : Th) : (p ξ).nodes ⊆ p.nodes := fun _ h =>
  Set.mem_iUnion.2 ⟨ξ, h⟩

theorem datum_codes_countable {x : Datum} (hx : x.Small) : x.codes.Countable := by
  obtain ⟨hp, -, hst, -, -⟩ := hx
  have hsub : x.codes ⊆ ⋃ t ∈ x.listed, ⋃ ξ ∈ Set.Iio x.height, {y | x.seq t ξ = some y} := by
    rintro y ⟨t, ξ, h⟩
    have hne : x.seq t ξ ≠ none := by rw [h]; exact Option.some_ne_none y
    exact Set.mem_iUnion₂.2 ⟨t, (hst t ξ hne).1, Set.mem_iUnion₂.2 ⟨ξ, (hst t ξ hne).2, h⟩⟩
  refine (hp.biUnion fun t _ => (Om1.countable_Iio _).biUnion fun ξ _ => ?_).mono hsub
  refine Set.Subsingleton.countable fun y₁ (h₁ : x.seq t ξ = some y₁) y₂
    (h₂ : x.seq t ξ = some y₂) => Option.some_injective _ (h₁.symm.trans h₂)

theorem datum_nodes_countable {x : Datum} (hx : x.Small) : x.nodes.Countable := by
  refine (hx.1.union ?_).union ?_
  · exact (datum_codes_countable hx).biUnion fun y hy => by
      obtain ⟨t, ξ, h⟩ := hy
      exact pcode_nodes_countable (hx.2.2.2.1 t ξ y h).1 (hx.2.2.2.1 t ξ y h).2
  · exact hx.2.1.biUnion fun F hF => ccode_nodes_countable (hx.2.2.2.2 F hF).1
      (hx.2.2.2.2 F hF).2

theorem datum_nodes_empty : Datum.empty.nodes = ∅ := by
  ext n
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ((h | h) | h)
  · exact h
  · obtain ⟨y, ⟨t, ξ, hy⟩, -⟩ := Set.mem_iUnion₂.1 h
    cases hy
  · obtain ⟨F, hF, -⟩ := Set.mem_iUnion₂.1 h
    exact hF

theorem cond_nodes_countable {p : Cond} (hp : p.Small) : p.nodes.Countable := by
  have hsub : p.nodes ⊆ ⋃ ξ ∈ p.supp, (p ξ).nodes := by
    intro n hn
    obtain ⟨ξ, hξ⟩ := Set.mem_iUnion.1 hn
    by_cases h : p ξ = Datum.empty
    · rw [h, datum_nodes_empty] at hξ
      exact hξ.elim
    · exact Set.mem_iUnion₂.2 ⟨ξ, h, hξ⟩
  exact (hp.1.biUnion fun ξ _ => datum_nodes_countable (hp.2 ξ)).mono hsub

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

/-- Small entries using only the nodes of `A`. -/
def datumOn (A : Set Node) : Set Datum := {x | x.Small ∧ x.nodes ⊆ A}

theorem mk_datumOn_le (hκ1 : ℵ₁ ≤ κ) (hκω : κ ^ ℵ₀ = κ) {A : Set Node} (hA : #A ≤ κ) :
    #(datumOn A) ≤ κ := by
  have hκ := aleph0_le_of_aleph_one_le hκ1
  have hP := mk_ctblSub_le A hκ hκω hA
  have hS := mk_ctblSub_le (ccAll A) hκ hκω (mk_ccAll_le hκ1 hκω hA)
  have hF := mk_finSupp_le (κ := κ) (none : Option PCode) (A ×ˢ (Set.univ : Set Om1))
    (Option.some '' {y : PCode | y.Ctbl ∧ (∀ w ∈ y.words, w.Fin) ∧ y.nodes ⊆ A}) hκ hκω
    (mk_prodSet_le hκ hA (mk_univ_le (mk_Om1_le hκ1)))
    (mk_image_le.trans (mk_codes_le hκ1 hκω hA))
  refine (mk_le_mk_of_subset (t := Set.range fun x : {P : Set Node | P.Countable ∧ P ⊆ A} ×
      Om1 × {f : Node × Om1 → Option PCode | {a | f a ≠ none}.Countable ∧ ∀ a, f a ≠ none →
        a ∈ A ×ˢ (Set.univ : Set Om1) ∧
        f a ∈ Option.some '' {y : PCode | y.Ctbl ∧ (∀ w ∈ y.words, w.Fin) ∧ y.nodes ⊆ A}} ×
      {S : Set CCode | S.Countable ∧ S ⊆ ccAll A} =>
      (⟨x.1.1, x.2.1, Function.curry x.2.2.1.1, x.2.2.2.1⟩ : Datum)) ?_).trans
    (mk_range_le.trans (mk_prod_le hκ hP (mk_prod_le hκ (mk_Om1_le hκ1) (mk_prod_le hκ hF hS))))
  intro x hx
  obtain ⟨hxs, hxA⟩ := hx
  refine ⟨(⟨x.listed, hxs.1, datum_listed_sub.trans hxA⟩, x.height,
    ⟨Function.uncurry x.seq, ?_, fun a ha => ⟨⟨?_, trivial⟩, ?_⟩⟩,
    ⟨x.colors, hxs.2.1, fun F hF => mem_ccAll F (hxs.2.2.2.2 F hF).1 (hxs.2.2.2.2 F hF).2
      ((datum_color_sub hF).trans hxA)⟩), rfl⟩
  · refine (hxs.1.prod (Om1.countable_Iio x.height)).mono fun a ha => ?_
    exact hxs.2.2.1 a.1 a.2 ha
  · exact datum_listed_sub.trans hxA (hxs.2.2.1 a.1 a.2 ha).1
  · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists.1 ha
    have hy' : x.seq a.1 a.2 = some y := hy.symm
    exact ⟨y, ⟨(hxs.2.2.2.1 a.1 a.2 y hy').1, (hxs.2.2.2.1 a.1 a.2 y hy').2,
      (datum_seq_sub hy').trans hxA⟩, hy⟩

/-- Small conditions using only the nodes of `A` and the stages of `L`. -/
def condOn (A : Set Node) (L : Set Th) : Set Cond := {p | p.Small ∧ p.nodes ⊆ A ∧ p.supp ⊆ L}

theorem mk_condOn_le (hκ1 : ℵ₁ ≤ κ) (hκω : κ ^ ℵ₀ = κ) {A : Set Node} (hA : #A ≤ κ)
    {L : Set Th} (hL : #L ≤ κ) : #(condOn A L) ≤ κ := by
  have hκ := aleph0_le_of_aleph_one_le hκ1
  refine (mk_le_mk_of_subset (t := {f : Th → Datum | {a | f a ≠ Datum.empty}.Countable ∧
    ∀ a, f a ≠ Datum.empty → a ∈ L ∧ f a ∈ datumOn A})
    fun p (hp : p ∈ condOn A L) => ⟨hp.1.1, fun a ha => ⟨hp.2.2 ha,
      (hp.1.2 a), (cond_datum_sub a).trans hp.2.1⟩⟩).trans ?_
  exact mk_finSupp_le _ _ _ hκ hκω hL (mk_datumOn_le hκ1 hκω hA)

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

end One

end

end OCA
