import OCA.CCC.Steps
import OCA.Construction.Tail
import OCA.Codes.Tree

/-!
# Proposition 4.2: the successor step at a positive stage

For a positive stage `γ` with `γ + 1 ≤ α`: if `S_γ` is ccc in `V[H_α]` then so is `S_{γ+1}`, i.e.
`𝕂_γ` is ccc in the `S_γ`-extension.  Following the paper: thin an uncountable antichain to a
Δ-system of supports at `γ` with root `T`; list `T` in a condition and let `τ` be its height, so that
copies in `T` agree from `τ` on; fix by thinning the entries below `τ` in the common factors; thin the
positions `(A_t, ξ)`, `t ∈ T`, `ξ ≥ τ`, to a Δ-system and fix the incidences of root positions with
the factors; enumerate the private positions so that their number `d`, the representing nodes and
their incidences with the factors are constant (`patt`).  If two tuples of private values were
adjacent in `G^d`, the two words would be compatible (`hind`); so the closure of the set of tuples is
independent.  It has an `S_γ`-code (`codes`, the inductive ccc and countable closure), and (3) for
this code and the representing nodes bounds the indices of all but countably many tuples, a
contradiction.

A position `(A_t, ξ)` is written `(rep T t, ξ)`, where `rep T t ∈ T` is a fixed copy of `t` in `T`.
-/

namespace OCA

noncomputable section

open Classical

namespace L2

/-! ## Transfer of the clique statement -/

section Transfer

variable {α : WithTop Th} {γ : Th}

theorem zero_lt_of_pos (hγ : ¬ γ.IsZero) : Th.zero < γ :=
  lt_of_le_of_ne (I.Th_zero_le γ) (Ne.symm hγ)

theorem coe_le_succ (γ : Th) : (γ : WithTop Th) ≤ (γ.succ : WithTop Th) :=
  Th.coe_le_coe'.2 (I.Th_lt_succ γ).le

/-- The clique statement at `γ` in `C_α * S_γ` is pulled back from `C_{γ+1} * S_γ`. -/
theorem clqF_res (hα : (γ.succ : WithTop Th) ≤ α) (w : Word) :
    (clqF γ w : RO (Pt α γ)) =
      pull (isProj_resC (α := α) (β := (γ : WithTop Th)) (α' := γ.succ) hα (coe_le_succ γ))
        (clqF γ w) :=
  (pull_clqF _ γ (fun t ξ => pre_resC_filledAtom _ _ (I.Th_lt_succ γ) t ξ)
    (fun t ξ => preBits_resC_slotBits _ _ (I.Th_lt_succ γ) t ξ) w).symm

/-- The clique statement of a word at `γ` from its legality: a pair of `C_α * S_γ` whose word is
below the part of `a` below `γ` and whose condition forces `a` legal forces the clique statement of
`a`. -/
theorem forces_clqF_of_legal (hγ : ¬ γ.IsZero) (hα : (γ.succ : WithTop Th) ≤ α) {a : Word}
    {z : Pt α γ} (hz : z.val.2 ≤ a.below γ)
    (hleg : fstC z ⊩ legalRO α (γ.succ : WithTop Th) a) : z ⊩ clqF γ a := by
  have hγα : (γ : WithTop Th) ≤ α := (coe_le_succ γ).trans hα
  refine forces_of_dense fun z' hz' => ?_
  obtain ⟨p, hp, hpa⟩ := legalRO_exists hα (hleg.mono (fstC_mono hz'))
  refine ⟨Pt.withC hγα z' p hp, Pt.withC_le hγα z' p hp, ?_⟩
  rw [clqF_res hα, forces_pull]
  by_cases hne : a.atLayer γ = Word.empty
  · rw [clqF_of_empty]
    · exact forces_top _
    · intro r hr
      have := congrArg (fun v : Word => v.fin r) hne
      simp only [W.atLayer_fin, ite_eq_left hr] at this
      exact this
  obtain ⟨-, -, -, hcl⟩ := (Sok_iff hα p.mem).1 hpa
  have hmem : (p.val.restrict γ.succ, a.below γ) ∈ PSet spec (cliqueVal spec) γ.succ γ :=
    ((mem_cliqueVal hγ).1 (((Sok_def).1 hpa).2.2.2 γ hγ
      (Th.coe_lt_coe'.2 (I.Th_lt_succ _)) hne)).1
  have h1 := hcl γ hγ (Th.coe_lt_coe'.2 (I.Th_lt_succ _)) hne hmem
  rw [cliqueRO_eq_clqF] at h1
  refine h1.mono (Pt.le_iff.2 ⟨cle_refl (I.restrict_mem_Cset p.mem hα), ?_⟩)
  exact (Pt.le_iff.1 hz').2.trans hz

/-- Gluing two legal words of `S_{γ+1}` above a pair of `C_α * S_γ` whose word is below both parts
below `γ`, when the pair forces the clique statement of the union of their sets at `γ`. -/
theorem legal_glue (hγ : ¬ γ.IsZero) (hα : (γ.succ : WithTop Th) ≤ α) {a a' : Word}
    {z : Pt α γ} (ha : z.val.1 ∈ Sok γ.succ a) (ha' : z.val.1 ∈ Sok γ.succ a')
    (hcl : z ⊩ clqF γ (glue z.val.2 a a' γ)) :
    z.val.1 ∈ Sok γ.succ (glue z.val.2 a a' γ) := by
  have hγα : (γ : WithTop Th) ≤ α := (coe_le_succ γ).trans hα
  have hz2 : z.val.1 ∈ Sok γ z.val.2 := z.mem.2
  have hzb : z.val.2.below γ = z.val.2 := W.below_eq_self le_rfl (Sok.supp hz2)
  obtain ⟨-, -, -, hcl2⟩ := (Sok_iff hγα z.mem.1).1 hz2
  refine (Sok_iff hα z.mem.1).2 ⟨glue_Fin (Sok.Fin hz2) (Sok.Fin ha) (Sok.Fin ha') γ,
    (glue_supp γ).trans (Set.union_subset (Set.union_subset
      ((Sok.supp hz2).trans (Dlt_mono (coe_le_succ γ))) (Sok.supp ha)) (Sok.supp ha')),
    glue_onNode (Sok.onNode hz2) (Sok.onNode ha) (Sok.onNode ha') γ, fun ρ hR hρ hne h => ?_⟩
  have hρle : ρ ≤ γ := I.Th_lt_succ_iff.1 (Th.coe_lt_coe'.1 hρ)
  rcases lt_or_eq_of_le hρle with hlt | heq
  · have hfin : ∀ r, r.layer = ρ → (glue z.val.2 a a' γ).fin r = z.val.2.fin r :=
      fun r hr => glue_fin_lt (hr ▸ hlt)
    have hne' : z.val.2.atLayer ρ ≠ Word.empty := by
      obtain ⟨r, hr, hrn⟩ := (W.atLayer_ne_empty hR).1 hne
      exact (W.atLayer_ne_empty hR).2 ⟨r, hr, by rwa [← hfin r hr]⟩
    have hb : (glue z.val.2 a a' γ).below ρ = z.val.2.below ρ := glue_below hlt.le
    have hmem : (z.val.1.restrict ρ.succ, z.val.2.below ρ) ∈
        PSet spec (cliqueVal spec) ρ.succ ρ := by rw [← hb]; exact h
    have := hcl2 ρ hR (Th.coe_lt_coe'.2 hlt) hne' hmem
    rw [cliqueRO_congr hfin]
    exact (forces_congr_val (show (z.val.1.restrict ρ.succ, (glue z.val.2 a a' γ).below ρ) =
      (z.val.1.restrict ρ.succ, z.val.2.below ρ) by rw [hb])).2 this
  · subst heq
    have h1 := hcl
    rw [clqF_res hα, forces_pull] at h1
    rw [cliqueRO_eq_clqF]
    refine (forces_congr_val ?_).1 h1
    show (z.val.1.restrict _, z.val.2) = (z.val.1.restrict _, _)
    rw [glue_below le_rfl, hzb]

end Transfer

theorem forces_meets_of_agree {P : Type} [Preorder P] {A B : Set P} (hA : ∀ a ∈ A, ∀ c ≤ a, c ∈ A) {z : P}
    (hAB : ∀ g ≤ z, g ∈ A → g ∈ B) (h : z ⊩ (BForm.meets A).val) : z ⊩ (BForm.meets B).val := by
  rw [BForm.val_meets] at h ⊢
  refine forces_iSup_ι.2 fun z' hz' => ?_
  obtain ⟨z'', hz'', a, ha, hz''a⟩ := forces_iSup_ι.1 h z' hz'
  exact ⟨z'', hz'', z'', hAB z'' (hz''.trans hz') (hA a ha z'' hz''a), le_rfl⟩

theorem slot_agree {α : WithTop Th} {γ : Th}
    {t t' : Node} {ξ : Om1} {z : Pt α γ}
    (h : ∀ g : Pt α γ, g ≤ z → (g.val.1 γ).seq t ξ = (g.val.1 γ).seq t' ξ) :
    z ⊩ (eqF (slotBits γ t ξ : Bits (Pt α γ)) (slotBits γ t' ξ)).val :=
  forces_eqF_of_agree (Layers.slotBits_down t ξ)
    (Layers.slotBits_down t' ξ) fun n b g hg => by
      simp only [slotBits, Set.mem_ofPred_eq, h g hg]

theorem filled_agree {α : WithTop Th} {γ : Th}
    {t t' : Node} {ξ : Om1} {z : Pt α γ}
    (h : ∀ g : Pt α γ, g ≤ z → (g.val.1 γ).seq t ξ = (g.val.1 γ).seq t' ξ)
    (hz : z ⊩ (BForm.meets (filledAtom γ t ξ : Set (Pt α γ))).val) :
    z ⊩ (BForm.meets (filledAtom γ t' ξ : Set (Pt α γ))).val :=
  forces_meets_of_agree (Layers.filledAtom_down (γ := γ) t ξ) (fun g hg hgA => by
    show (g.val.1 γ).seq t' ξ ≠ none
    rw [← h g hg]
    exact hgA) hz

/-! ## Combinatorial data of the words at the stage `γ` -/

section Comb

/-- The nodes of the stage `γ` at which `w` has a letter. -/
def fsupp (γ : Th) (w : Word) : Finset Node :=
  if h : w.Fin then h.2.toFinset.filter (fun t => t.layer = γ) else ∅

theorem mem_fsupp {γ : Th} {w : Word} (h : w.Fin) {t : Node} :
    t ∈ fsupp γ w ↔ w.fin t ≠ ∅ ∧ t.layer = γ := by
  rw [fsupp, dite_eq_left h, Finset.mem_filter, Set.Finite.mem_toFinset]
  rfl

/-- A representative in `T` of the copies with predecessors `A`. -/
def repA (T : Finset Node) (A : Set Node) : Node :=
  if h : ∃ s ∈ T, s.pred = A then Classical.choose h else Node.cohen (∅ : Set Th)

/-- The representative in `T` of the copies of `t`. -/
def rep (T : Finset Node) (t : Node) : Node := repA T t.pred

theorem rep_spec {T : Finset Node} {t : Node} (ht : t ∈ T) :
    rep T t ∈ T ∧ (rep T t).pred = t.pred := by
  have h : ∃ s ∈ T, s.pred = t.pred := ⟨t, ht, rfl⟩
  unfold rep repA
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem rep_congr {T : Finset Node} {t t' : Node} (h : t.pred = t'.pred) : rep T t = rep T t' := by
  unfold rep
  rw [h]

/-- The positions `(A_t, ξ)`, `ξ ≥ τ`, of the letter of `w` at `t`, as `(rep T t, ξ)`. -/
def fslots (τ : Om1) (T : Finset Node) (w : Word) (t : Node) : Finset (Node × Om1) :=
  ((w.fin t).filter (fun ζ => τ ≤ ζ)).image (fun ζ => (rep T t, ζ))

theorem mem_fslots {τ : Om1} {T : Finset Node} {w : Word} {t : Node} {s : Node × Om1} :
    s ∈ fslots τ T w t ↔ s.1 = rep T t ∧ s.2 ∈ w.fin t ∧ τ ≤ s.2 := by
  rw [fslots, Finset.mem_image]
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    rw [Finset.mem_filter] at hζ
    exact ⟨rfl, hζ.1, hζ.2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨s.2, Finset.mem_filter.2 ⟨h2, h3⟩, by rw [← h1]⟩

/-- The positions of the letters at the nodes of `T`. -/
def slots (τ : Om1) (T : Finset Node) (w : Word) : Finset (Node × Om1) := T.biUnion (fslots τ T w)

theorem mem_slots {τ : Om1} {T : Finset Node} {w : Word} {s : Node × Om1} :
    s ∈ slots τ T w ↔ ∃ t ∈ T, s ∈ fslots τ T w t := by
  rw [slots, Finset.mem_biUnion]

/-- The private positions, listed. -/
def resL (τ : Om1) (T : Finset Node) (S₀ : Finset (Node × Om1)) (w : Word) : List (Node × Om1) :=
  (slots τ T w \ S₀).toList

theorem mem_resL {τ : Om1} {T : Finset Node} {S₀ : Finset (Node × Om1)} {w : Word}
    {s : Node × Om1} : s ∈ resL τ T S₀ w ↔ s ∈ slots τ T w ∧ s ∉ S₀ := by
  rw [resL, Finset.mem_toList, Finset.mem_sdiff]

theorem nodup_resL (τ : Om1) (T : Finset Node) (S₀ : Finset (Node × Om1)) (w : Word) :
    (resL τ T S₀ w).Nodup := Finset.nodup_toList _

/-- The pattern: which private positions and which root positions occur in which node of `T`. -/
def patt (τ : Om1) (T : Finset Node) (S₀ : Finset (Node × Om1)) (w : Word) :
    List (List Bool) × List (List Bool) :=
  ((resL τ T S₀ w).map (fun s => T.toList.map (fun t => decide (s ∈ fslots τ T w t))),
    S₀.toList.map (fun s => T.toList.map (fun t => decide (s ∈ fslots τ T w t))))

/-- The entries below `τ` at the nodes of `T`. -/
def lowPart (τ : Om1) (T : Finset Node) (w : Word) : ↥T → Finset ↥(Set.Iio τ) :=
  fun t => (w.fin t.1).subtype (· ∈ Set.Iio τ)

theorem low_eq {τ : Om1} {T : Finset Node} {w w' : Word} (h : lowPart τ T w = lowPart τ T w')
    {t : Node} (ht : t ∈ T) {ζ : Om1} (hζ : ζ < τ) : ζ ∈ w.fin t ↔ ζ ∈ w'.fin t := by
  have e := congrFun h ⟨t, ht⟩
  constructor
  · intro h1
    have h2 : (⟨ζ, hζ⟩ : ↥(Set.Iio τ)) ∈ lowPart τ T w ⟨t, ht⟩ := Finset.mem_subtype.2 h1
    rw [e] at h2
    exact Finset.mem_subtype.1 h2
  · intro h1
    have h2 : (⟨ζ, hζ⟩ : ↥(Set.Iio τ)) ∈ lowPart τ T w' ⟨t, ht⟩ := Finset.mem_subtype.2 h1
    rw [← e] at h2
    exact Finset.mem_subtype.1 h2

variable {τ : Om1} {T : Finset Node} {S₀ : Finset (Node × Om1)}

theorem patt_length {w w' : Word} (h : patt τ T S₀ w = patt τ T S₀ w') :
    (resL τ T S₀ w).length = (resL τ T S₀ w').length := by
  have := congrArg (fun x => x.1.length) h
  simpa [patt] using this

theorem patt_res {w w' : Word} (h : patt τ T S₀ w = patt τ T S₀ w') {i : ℕ}
    (hi : i < (resL τ T S₀ w).length) (hi' : i < (resL τ T S₀ w').length) {t : Node}
    (ht : t ∈ T) :
    (resL τ T S₀ w)[i] ∈ fslots τ T w t ↔ (resL τ T S₀ w')[i] ∈ fslots τ T w' t := by
  have h1 := congrArg (fun x => x.1[i]?) h
  simp only [patt, List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hi', Option.map_some, Option.some.injEq] at h1
  have h2 := List.map_inj_left.1 h1 t (Finset.mem_toList.2 ht)
  simpa using h2

theorem patt_root {w w' : Word} (h : patt τ T S₀ w = patt τ T S₀ w') {s : Node × Om1}
    (hs : s ∈ S₀) {t : Node} (ht : t ∈ T) : s ∈ fslots τ T w t ↔ s ∈ fslots τ T w' t := by
  have h1 := congrArg (fun x => x.2) h
  simp only [patt] at h1
  have h2 := List.map_inj_left.1 h1 s (Finset.mem_toList.2 hs)
  have h3 := List.map_inj_left.1 h2 t (Finset.mem_toList.2 ht)
  simpa using h3

/-- The representing node of a private position does not depend on the word with a given
pattern. -/
theorem patt_par {w w' : Word} (h : patt τ T S₀ w = patt τ T S₀ w') {i : ℕ}
    (hi : i < (resL τ T S₀ w).length) (hi' : i < (resL τ T S₀ w').length) :
    ((resL τ T S₀ w)[i]).1 = ((resL τ T S₀ w')[i]).1 := by
  obtain ⟨t, ht, hs⟩ := mem_slots.1 (mem_resL.1 (List.getElem_mem hi)).1
  have hs' := (patt_res h hi hi' ht).1 hs
  rw [(mem_fslots.1 hs).1, (mem_fslots.1 hs').1]

end Comb

/-! ## Forcing helpers -/

section Helpers

variable {P : Type} [Preorder P]

/-- Finitely many choices made at once. -/
theorem forces_iSup_pi {I : Type} [Finite I] {ι' : Type} [Nonempty ι']
    (φ : I → ι' → RO P) {z : P} (h : ∀ i, z ⊩ ⨆ c, φ i c) :
    z ⊩ ⨆ c : I → ι', ⨅ i, φ i (c i) := by
  classical
  have := Fintype.ofFinite I
  suffices H : ∀ S : Finset I, z ⊩ ⨆ c : I → ι', ⨅ i ∈ S, φ i (c i) by
    have := H Finset.univ
    refine this.of_le (iSup_mono fun c => le_iInf fun i => iInf₂_le i (Finset.mem_univ i))
  intro S
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨c₀⟩ := (inferInstance : Nonempty ι')
    refine forces_iSup_of (fun _ => c₀) ?_
    exact forces_iInf.2 fun i => forces_iInf.2 fun hi => absurd hi (by simp)
  | @insert a S ha ih =>
    refine forces_of_dense fun z' hz' => ?_
    obtain ⟨z1, hz1, c, hc⟩ := (ih.mono hz').iSup_elim
    obtain ⟨z2, hz2, c', hc'⟩ := ((h a).mono (hz1.trans hz')).iSup_elim
    refine ⟨z2, hz2.trans hz1, forces_iSup_of (Function.update c a c') ?_⟩
    refine forces_iInf.2 fun i => forces_iInf.2 fun hi => ?_
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [Function.update_self]
      exact hc'
    · have hia : i ≠ a := fun h' => ha (h' ▸ hi)
      rw [Function.update_of_ne hia]
      exact (forces_iInf.1 (forces_iInf.1 hc i) hi).mono hz2

/-- Pigeonhole: an uncountable set covered by countably many pieces has an uncountable piece. -/
theorem exists_uncountable_piece {X Q : Type} [Nonempty X] [Countable Q] [Nonempty Q]
    (B : Q → SName X P) {A : SName X P} {z : P} (hz : z ⊩ SName.uncountable A)
    (hcov : ∀ x, ∀ z' ≤ z, z' ⊩ A x → z' ⊩ ⨆ q, B q x) :
    ∃ z' ≤ z, ∃ q, z' ⊩ SName.uncountable (B q) := by
  by_contra hne
  push Not at hne
  obtain ⟨e, he⟩ := exists_surjective_nat Q
  have hall : z ⊩ ⨅ n, SName.countable (B (e n)) :=
    forces_iInf.2 fun n => forces_of_not_exists_compl fun ⟨z', hz', hc⟩ => hne z' hz' (e n) hc
  have hcov' : z ⊩ ⨅ x, A x ⇨ ⨆ n, B (e n) x := by
    refine forces_iInf.2 fun x => forces_himp.2 fun z' hz' hA => ?_
    have h1 := hcov x z' hz' hA
    refine forces_of_dense fun z1 hz1 => ?_
    obtain ⟨z2, hz2, q, hq⟩ := (h1.mono hz1).iSup_elim
    obtain ⟨n, rfl⟩ := he q
    exact ⟨z2, hz2, forces_iSup_of n hq⟩
  exact ((forces_inf.2 ⟨hall, hcov'⟩).of_le (SName.countable_iUnion (A := A) _)).not_compl hz

theorem val_bit01_le_adjF (x y : Bits P) (n : ℕ) :
    (bitF x n 0).val ⊓ (bitF y n 1).val ≤ (adjF x y).val := by
  rw [← BForm.val_and]
  refine BForm.val_le_of_holds fun G _ _ _ hG => ?_
  rw [BForm.holds_and, holds_bitF, holds_bitF] at hG
  rw [holds_adjF]
  exact ⟨n, Or.inl hG⟩

theorem val_bit10_le_adjF (x y : Bits P) (n : ℕ) :
    (bitF x n 1).val ⊓ (bitF y n 0).val ≤ (adjF x y).val := by
  rw [← BForm.val_and]
  refine BForm.val_le_of_holds fun G _ _ _ hG => ?_
  rw [BForm.holds_and, holds_bitF, holds_bitF] at hG
  rw [holds_adjF]
  exact ⟨n, Or.inr hG⟩

theorem val_adjF_comm (x y : Bits P) : (adjF x y).val = (adjF y x).val :=
  BForm.val_eq_of_holds fun G _ _ _ => by
    rw [holds_adjF, holds_adjF]
    constructor
    · rintro ⟨n, h | h⟩
      · exact ⟨n, Or.inr ⟨h.2, h.1⟩⟩
      · exact ⟨n, Or.inl ⟨h.2, h.1⟩⟩
    · rintro ⟨n, h | h⟩
      · exact ⟨n, Or.inr ⟨h.2, h.1⟩⟩
      · exact ⟨n, Or.inl ⟨h.2, h.1⟩⟩

/-- The value of a bit as `0` (for `false`) or `1` (for `true`). -/
def bv (o : Bool) : Fin 3 := if o then 1 else 0

theorem val_adjF_le (x y : Bits P) :
    (adjF x y).val ≤ ⨆ no : ℕ × Bool, (bitF x no.1 (bv no.2)).val ⊓ (bitF y no.1 (bv !no.2)).val := by
  simp only [adjF, BForm.val_iSup, BF.val_or, BF.val_and]
  refine iSup_le fun n => sup_le ?_ ?_
  · exact le_iSup_of_le (n, false) le_rfl
  · exact le_iSup_of_le (n, true) le_rfl

end Helpers

/-! ## The words of the antichain as objects of `C_α * S_γ` -/

/-- The sets of two words, joined. -/
def unionK (x x' : Word) : Word := ⟨fun _ => [], fun r => x.fin r ∪ x'.fin r⟩

/-- The tuple of the points in the private positions of a word. -/
def tupOf {α : WithTop Th} (γ : Th) (τ : Om1) (T : Finset Node) (S₀ : Finset (Node × Om1))
    (x : Word) : ℕ → Bits (Pt α γ) := fun i =>
  if h : i < (resL τ T S₀ x).length then
    slotBits γ ((resL τ T S₀ x)[i]).1 ((resL τ T S₀ x)[i]).2
  else fun _ _ => ∅

theorem tupOf_eq {α : WithTop Th} {γ : Th} {τ : Om1} {T : Finset Node} {S₀ : Finset (Node × Om1)}
    {x : Word} {i : ℕ} (h : i < (resL τ T S₀ x).length) :
    (tupOf γ τ T S₀ x i : Bits (Pt α γ)) =
      slotBits γ ((resL τ T S₀ x)[i]).1 ((resL τ T S₀ x)[i]).2 := dite_eq_left h

/-- The crossing coordinates chosen for the pairs of positions in `I`. -/
def boxOf {α : WithTop Th} (γ : Th) (τ : Om1) (T : Finset Node) (S₀ : Finset (Node × Om1)) {k : ℕ}
    (I : Set (Fin k × Fin k)) (c : I → ℕ × Bool) (x : Word) : RO (Pt α γ) :=
  ⨅ ij : I, (bitF (tupOf γ τ T S₀ x ij.1.1.1) (c ij).1 (bv (c ij).2)).val ⊓
    (bitF (tupOf γ τ T S₀ x ij.1.2.1) (c ij).1 (bv !(c ij).2)).val

set_option maxHeartbeats 4000000 in
/-- The successor step of Proposition 4.2 at a positive stage. -/
theorem CCCin_succ {α : WithTop Th} {γ : Th} (hγ : ¬ γ.IsZero) (hα : (γ.succ : WithTop Th) ≤ α)
    (ih : CCCin α γ) : CCCin α γ.succ := by
  have hγβ : (γ : WithTop Th) ≤ (γ.succ : WithTop Th) := coe_le_succ γ
  have hγα : (γ : WithTop Th) ≤ α := hγβ.trans hα
  have hγlt : (γ : WithTop Th) < α := lt_of_lt_of_le (Th.coe_lt_coe'.2 (I.Th_lt_succ γ)) hα
  have h0 : Th.zero < γ := zero_lt_of_pos hγ
  refine CCCin_of fun q A hsub hanti hunc => ?_
  /- Δ-system on the nodes of the stage `γ` used -/
  obtain ⟨q1, hq1, T, h⟩ := (hunc.of_le (delta_system_name_gen (fsupp γ) A)).iSup_elim
  obtain ⟨q1', hq1', A₁, h⟩ := h.iSup_elim
  obtain ⟨h, hΔ₁⟩ := forces_inf.1 h
  obtain ⟨hA₁A, hA₁unc⟩ := forces_inf.1 h
  have hq1q : q1' ≤ q := hq1'.trans hq1
  /- the root consists of nodes of `D(γ)` -/
  obtain ⟨r0, hr0, x₀, h⟩ := (hA₁unc.of_le (SName.uncountable_le_pair A₁)).iSup_elim
  obtain ⟨r0', hr0', x₀', h⟩ := h.iSup_elim
  obtain ⟨r0'', hr0'', hx₀x₀', h⟩ := h.iSup_elim
  have hr0q : r0'' ≤ q1' := hr0''.trans (hr0'.trans hr0)
  have hTx₀ : fsupp γ x₀ ∩ fsupp γ x₀' = T :=
    forces_deltaVal.1 hΔ₁ x₀ x₀' hx₀x₀' r0'' hr0q (forces_inf.1 h).1 (forces_inf.1 h).2
  have hA₀ := SName.forces_subset.1 hA₁A x₀ r0'' hr0q (forces_inf.1 h).1
  obtain ⟨r1, -, hl₀⟩ :=
    legalRO_exists hα (forces_legal_of_subset (hsub.mono (hr0q.trans hq1q)) hA₀)
  have hTsub : ∀ t ∈ T, t ∈ fsupp γ x₀ := fun t ht => by
    rw [← hTx₀] at ht
    exact (Finset.mem_inter.1 ht).1
  have hTlayer : ∀ t ∈ T, t.layer = γ := fun t ht =>
    ((mem_fsupp (Sok.Fin hl₀)).1 (hTsub t ht)).2
  have hTD : ∀ t ∈ T, t ∈ D γ := by
    intro t ht
    obtain ⟨hne, hl⟩ := (mem_fsupp (Sok.Fin hl₀)).1 (hTsub t ht)
    have hD := mem_Dlt_iff.1 (Sok.supp hl₀ (Or.inr hne))
    rw [hl] at hD
    exact hD.2
  /- list the root; from the height `τ` on, copies in `T` agree -/
  obtain ⟨p', hp', hlist⟩ :=
    Layers.list_nodes hγ hγlt (↑T : Set Node) T.finite_toSet (fun t ht => hTD t ht) r0''
  set τ : Om1 := (p'.val γ).height with hτ
  have hp'q : p' ≤ q1' := hp'.trans hr0q
  have hagree : ∀ g : Pt α γ, Cle α g.val.1 p'.val → ∀ t ∈ T, ∀ t' ∈ T, t.pred = t'.pred →
      ∀ ξ, τ ≤ ξ → (g.val.1 γ).seq t ξ = (g.val.1 γ).seq t' ξ := by
    intro g hg t ht t' ht' hpred ξ hξ
    exact (Cle_pos_layer hγ hγlt hg).2.2.2.2 t (hlist ht) t' (hlist ht') hpred ξ hξ
  /- fix the entries below `τ` at the nodes of `T` -/
  have : Countable ↥(Set.Iio τ) := (Om1.countable_Iio τ).to_subtype
  obtain ⟨q2, hq2, c, hA₂unc⟩ := ((hA₁unc.mono hp'q).of_le
    (SName.uncountable_fiber (lowPart τ T) A₁)).iSup_elim
  set A₂ : SName Word (C α) := fun x => A₁ x ⊓ SName.check {x | lowPart τ T x = c} x with hA₂
  /- Δ-system on the positions from `τ` on -/
  obtain ⟨q3, hq3, S₀, h⟩ := (hA₂unc.of_le (delta_system_name_gen (slots τ T) A₂)).iSup_elim
  obtain ⟨q3', hq3', A₃, h⟩ := h.iSup_elim
  obtain ⟨h, hΔ₃⟩ := forces_inf.1 h
  obtain ⟨hA₃A₂, hA₃unc⟩ := forces_inf.1 h
  /- the pattern -/
  obtain ⟨q4, hq4, π, hA₄unc⟩ :=
    (hA₃unc.of_le (SName.uncountable_fiber (patt τ T S₀) A₃)).iSup_elim
  set A₄ : SName Word (C α) := fun x => A₃ x ⊓ SName.check {x | patt τ T S₀ x = π} x with hA₄
  have hq4_p : q4 ≤ p' := hq4.trans (hq3'.trans (hq3.trans hq2))
  have hq4_1 : q4 ≤ q1' := hq4_p.trans hp'q
  have hq4_0 : q4 ≤ q := hq4_1.trans hq1q
  have mem4 : ∀ x, ∀ r ≤ q4, r ⊩ A₄ x →
      r ⊩ A x ∧ r ⊩ A₁ x ∧ r ⊩ A₃ x ∧ patt τ T S₀ x = π ∧ lowPart τ T x = c ∧ x.Fin := by
    intro x r hr hx
    obtain ⟨h3, hc⟩ := forces_inf.1 hx
    have h2 := SName.forces_subset.1 hA₃A₂ x r (hr.trans hq4) h3
    obtain ⟨h1, hc2⟩ := forces_inf.1 h2
    have hA := SName.forces_subset.1 hA₁A x r (hr.trans hq4_1) h1
    obtain ⟨r', -, hl⟩ :=
      legalRO_exists hα (forces_legal_of_subset (hsub.mono (hr.trans hq4_0)) hA)
    exact ⟨hA, h1, h3, SName.forces_check.1 hc, SName.forces_check.1 hc2, Sok.Fin hl⟩
  have pair4 : ∀ x x', x ≠ x' → ∀ r ≤ q4, r ⊩ A₄ x → r ⊩ A₄ x' →
      fsupp γ x ∩ fsupp γ x' = T ∧ slots τ T x ∩ slots τ T x' = S₀ := by
    intro x x' hxx' r hr hx hx'
    obtain ⟨-, h1, h3, -⟩ := mem4 x r hr hx
    obtain ⟨-, h1', h3', -⟩ := mem4 x' r hr hx'
    exact ⟨forces_deltaVal.1 hΔ₁ x x' hxx' r (hr.trans hq4_1) h1 h1',
      forces_deltaVal.1 hΔ₃ x x' hxx' r (hr.trans hq4) h3 h3'⟩
  /- a reference member -/
  obtain ⟨s0, hs0, y₀, h⟩ := (hA₄unc.of_le (SName.uncountable_le_pair A₄)).iSup_elim
  obtain ⟨s0', hs0', y₀', h⟩ := h.iSup_elim
  obtain ⟨s0'', hs0'', -, h⟩ := h.iSup_elim
  have hs0q : s0'' ≤ q4 := hs0''.trans (hs0'.trans hs0)
  obtain ⟨-, -, -, hπ₀, -, -⟩ := mem4 y₀ s0'' hs0q (forces_inf.1 h).1
  set k := (resL τ T S₀ y₀).length with hk
  /- passing to `C_α * S_γ` -/
  set A' : SName Word (Pt α γ) := fun x => pull (isProj_fstC hγα) (A₄ x) ⊓
    (BForm.meets (wordAtom (x.below γ) : Set (Pt α γ))).val with hA'
  have hA'C : ∀ x (z : Pt α γ), z ⊩ A' x → fstC z ⊩ A₄ x := fun x z h => (forces_inf.1 h).1
  have hA'W : ∀ x (z : Pt α γ), z ⊩ A' x → ∀ z' ≤ z, ∃ z'' ≤ z', z''.val.2 ≤ x.below γ := by
    intro x z h z' hz'
    have h2 := (forces_inf.1 h).2
    rw [BForm.val_meets] at h2
    obtain ⟨z'', hz'', a, ha, hza⟩ := forces_iSup_ι.1 h2 z' hz'
    exact ⟨z'', hz'', (Pt.le_iff.1 hza).2.trans ha⟩
  have hzq : ∀ z : Pt α γ, z ≤ embC α γ q4 → fstC z ≤ q4 := fun z hz => Cle.le (le_embC.1 hz)
  have hgp : ∀ g : Pt α γ, g ≤ embC α γ q4 → Cle α g.val.1 p'.val := fun g hg =>
    Cle.of_le ((hzq g hg).trans hq4_p)
  /- copies in `T` agree from `τ` on below `(q4, ∅)` -/
  have eq_rep : ∀ z : Pt α γ, z ≤ embC α γ q4 → ∀ t ∈ T, ∀ ξ, τ ≤ ξ →
      z ⊩ (eqF (slotBits γ t ξ : Bits (Pt α γ)) (slotBits γ (rep T t) ξ)).val := by
    intro z hz t ht ξ hξ
    exact slot_agree fun g hg => hagree g (hgp g (hg.trans hz)) t ht (rep T t)
      (rep_spec ht).1 (rep_spec ht).2.symm ξ hξ
  have eq_rep' : ∀ z : Pt α γ, z ≤ embC α γ q4 → ∀ t ∈ T, ∀ ξ, τ ≤ ξ →
      z ⊩ (eqF (slotBits γ (rep T t) ξ : Bits (Pt α γ)) (slotBits γ t ξ)).val := by
    intro z hz t ht ξ hξ
    exact slot_agree fun g hg => (hagree g (hgp g (hg.trans hz)) t ht (rep T t)
      (rep_spec ht).1 (rep_spec ht).2.symm ξ hξ).symm
  obtain ⟨z3, hz3, hz3unc⟩ : ∃ z ≤ embC α γ q4, z ⊩ SName.uncountable A' := by
    by_contra hne
    push Not at hne
    have hc : embC α γ q4 ⊩ SName.countable A' :=
      forces_of_not_exists_compl fun ⟨z, hz, hzc⟩ => hne z hz hzc
    have hsub3 : q4 ⊩ SName.subset A₄ (fun x => projC α γ (A' x)) := by
      refine SName.forces_subset.2 fun x r hr hx => forces_reg.2 fun q' hq' => ?_
      obtain ⟨hA, -⟩ := mem4 x q' (hq'.trans hr) (hx.mono hq')
      obtain ⟨r', hr', hl⟩ := legalRO_exists hα
        (forces_legal_of_subset (hsub.mono ((hq'.trans hr).trans hq4_0)) hA)
      refine ⟨r', hr', r', ⟨x.below γ, Sok_below hl hγβ, ?_⟩, le_rfl⟩
      refine forces_inf.2 ⟨hx.mono (hr'.trans hq'), ?_⟩
      rw [BForm.val_meets]
      exact forces_iSup_ι.2 fun z hz => ⟨z, le_rfl, z, (Pt.le_iff.1 hz).2, le_rfl⟩
    exact ((forces_inf.2 ⟨hsub3, cover hγα ih A' q4 hc⟩).of_le
      SName.countable_mono).not_compl hA₄unc
  /- the clique statement of a member -/
  have hcl : ∀ x (z : Pt α γ), z ≤ embC α γ q4 → z ⊩ A' x → z ⊩ clqF γ x := by
    intro x z hz hx
    refine forces_of_dense fun z' hz' => ?_
    obtain ⟨z'', hz'', hw⟩ := hA'W x z hx z' hz'
    refine ⟨z'', hz'', forces_clqF_of_legal hγ hα hw ?_⟩
    have hzq'' : fstC z'' ≤ q4 := hzq z'' ((hz''.trans hz').trans hz)
    obtain ⟨hA, -⟩ := mem4 x (fstC z'') hzq'' (hA'C x z'' (hx.mono (hz''.trans hz')))
    exact forces_legal_of_subset (hsub.mono (hzq''.trans hq4_0)) hA
  /- two members whose sets at `γ` together form cliques are compatible -/
  have hmerge : ∀ x x', x ≠ x' → ∀ z : Pt α γ, z ≤ embC α γ q4 → z ⊩ A' x → z ⊩ A' x' →
      z ⊩ clqF γ (unionK x x') → False := by
    intro x x' hxx' z hz hx hx' hc
    obtain ⟨z1, hz1, hw1⟩ := hA'W x z hx z le_rfl
    obtain ⟨z2, hz2, hw2⟩ := hA'W x' z hx' z1 hz1
    have hw1' : z2.val.2 ≤ x.below γ := (Pt.le_iff.1 hz2).2.trans hw1
    have hzq2 : fstC z2 ≤ q4 := hzq z2 ((hz2.trans hz1).trans hz)
    obtain ⟨hA, -⟩ := mem4 x (fstC z2) hzq2 (hA'C x z2 (hx.mono (hz2.trans hz1)))
    obtain ⟨hA', -⟩ := mem4 x' (fstC z2) hzq2 (hA'C x' z2 (hx'.mono (hz2.trans hz1)))
    obtain ⟨p1, hp1, hl1⟩ :=
      legalRO_exists hα (forces_legal_of_subset (hsub.mono (hzq2.trans hq4_0)) hA)
    obtain ⟨p2, hp2, hl2⟩ := legalRO_exists hα
      (forces_legal_of_subset (hsub.mono ((hp1.trans hzq2).trans hq4_0)) (hA'.mono hp1))
    have hz3'z : Pt.withC hγα z2 p2 (hp2.trans hp1) ≤ z :=
      (Pt.withC_le hγα z2 p2 _).trans (hz2.trans hz1)
    have hcl3 : Pt.withC hγα z2 p2 (hp2.trans hp1) ⊩ clqF γ (glue z2.val.2 x x' γ) := by
      rw [clqF_congr (w' := unionK x x') fun r hr =>
        glue_fin_ge (by rw [hr]; exact lt_irrefl γ)]
      exact hc.mono hz3'z
    have hlg := legal_glue hγ hα (z := Pt.withC hγα z2 p2 (hp2.trans hp1))
      (Sok_mono hα (Cle.of_le hp2) hl1) hl2 hcl3
    exact not_compat_of_anti (hanti.mono ((hp2.trans hp1).trans (hzq2.trans hq4_0))) hxx'
      (hA.mono (hp2.trans hp1)) (hA'.mono (hp2.trans hp1)) (glue_le_left h0 hw1')
      (glue_le_right h0 hw2) hlg
  /- the lengths of the lists of private positions -/
  have hlen : ∀ x, patt τ T S₀ x = π → (resL τ T S₀ x).length = k := fun x hx =>
    patt_length (hx.trans hπ₀.symm)
  /- crossing coordinates for the pairs of private positions in a common factor -/
  set I₀ : Set (Fin k × Fin k) := {ij | ij.1 ≠ ij.2 ∧ ∃ t ∈ T,
    (resL τ T S₀ y₀)[ij.1.1]'ij.1.2 ∈ fslots τ T y₀ t ∧
      (resL τ T S₀ y₀)[ij.2.1]'ij.2.2 ∈ fslots τ T y₀ t} with hI₀
  have hcov5 : ∀ x, ∀ z' ≤ z3, z' ⊩ A' x →
      z' ⊩ ⨆ c : I₀ → ℕ × Bool, A' x ⊓ boxOf γ τ T S₀ I₀ c x := by
    intro x z' hz' hx
    have hz'q : z' ≤ embC α γ q4 := hz'.trans hz3
    have hπx := (mem4 x (fstC z') (hzq z' hz'q) (hA'C x z' hx)).2.2.2.1
    have hcl' := hcl x z' hz'q hx
    have hpair : ∀ ij : I₀, z' ⊩ ⨆ no : ℕ × Bool,
        (bitF (tupOf γ τ T S₀ x ij.1.1.1 : Bits (Pt α γ)) no.1 (bv no.2)).val ⊓
          (bitF (tupOf γ τ T S₀ x ij.1.2.1 : Bits (Pt α γ)) no.1 (bv !no.2)).val := by
      rintro ⟨⟨i, j⟩, hij, t, ht, hi, hj⟩
      have hi' : i.1 < (resL τ T S₀ x).length := by rw [hlen x hπx]; exact i.2
      have hj' : j.1 < (resL τ T S₀ x).length := by rw [hlen x hπx]; exact j.2
      have hix := (patt_res (hπx.trans hπ₀.symm) hi' i.2 ht).2 hi
      have hjx := (patt_res (hπx.trans hπ₀.symm) hj' j.2 ht).2 hj
      obtain ⟨hpi, hξi, hτi⟩ := mem_fslots.1 hix
      obtain ⟨hpj, hξj, hτj⟩ := mem_fslots.1 hjx
      have hne : ((resL τ T S₀ x)[i.1]).2 ≠ ((resL τ T S₀ x)[j.1]).2 := fun h' => hij
        (Fin.ext ((List.Nodup.getElem_inj_iff (nodup_resL τ T S₀ x)).1
          (Prod.ext (hpi.trans hpj.symm) h')))
      have hadj := clqF_adj hcl' (hTlayer t ht) hξi hξj hne
      have hadj' := (forces_inf.2 ⟨forces_inf.2 ⟨eq_rep z' hz'q t ht _ hτi,
        eq_rep z' hz'q t ht _ hτj⟩, hadj⟩).of_le (adjF_congr _ _ _ _)
      show z' ⊩ ⨆ no : ℕ × Bool,
          (bitF (tupOf γ τ T S₀ x i.1 : Bits (Pt α γ)) no.1 (bv no.2)).val ⊓
          (bitF (tupOf γ τ T S₀ x j.1 : Bits (Pt α γ)) no.1 (bv !no.2)).val
      rw [tupOf_eq hi', tupOf_eq hj', hpi, hpj]
      exact hadj'.of_le (val_adjF_le _ _)
    have hall := forces_iSup_pi _ hpair
    refine forces_of_dense fun z1 hz1 => ?_
    obtain ⟨z2, hz2, c, hc⟩ := (hall.mono hz1).iSup_elim
    exact ⟨z2, hz2, forces_iSup_of c (forces_inf.2 ⟨hx.mono (hz2.trans hz1), hc⟩)⟩
  obtain ⟨z5, hz5, c, hz5unc⟩ := exists_uncountable_piece
    (fun c x => A' x ⊓ boxOf γ τ T S₀ I₀ c x) hz3unc hcov5
  set A₅ : SName Word (Pt α γ) := fun x => A' x ⊓ boxOf γ τ T S₀ I₀ c x with hA₅
  /- independence of the private tuples -/
  have hind : ∀ x x', x ≠ x' → ∀ z : Pt α γ, z ≤ z5 → z ⊩ A₅ x → z ⊩ A₅ x' →
      (∀ i < k, z ⊩ (adjF (tupOf γ τ T S₀ x i : Bits (Pt α γ)) (tupOf γ τ T S₀ x' i)).val) →
      False := by
    intro x x' hxx' z hz hx hx' hadj
    have hz3' : z ≤ embC α γ q4 := hz.trans (hz5.trans hz3)
    have hxA := (forces_inf.1 hx).1
    have hx'A := (forces_inf.1 hx').1
    have hbx := (forces_inf.1 hx).2
    have hbx' := (forces_inf.1 hx').2
    obtain ⟨-, -, -, hπx, hcx, hfx⟩ := mem4 x (fstC z) (hzq z hz3') (hA'C x z hxA)
    obtain ⟨-, -, -, hπx', hcx', hfx'⟩ := mem4 x' (fstC z) (hzq z hz3') (hA'C x' z hx'A)
    obtain ⟨hfs, -⟩ := pair4 x x' hxx' (fstC z) (hzq z hz3') (hA'C x z hxA) (hA'C x' z hx'A)
    have hclx := hcl x z hz3' hxA
    have hclx' := hcl x' z hz3' hx'A
    have caseA : ∀ (r : Node), r.layer = γ → ∀ ξ ξ', ξ ∈ x.fin r →
        ξ ∉ x'.fin r → ξ' ∈ x'.fin r → ξ' ∉ x.fin r →
        z ⊩ (adjF (slotBits γ r ξ : Bits (Pt α γ)) (slotBits γ r ξ')).val := by
      intro r hr ξ ξ' hξ hξn hξ' hξ'n
      have hf : r ∈ T := by
        rw [← hfs]
        exact Finset.mem_inter.2 ⟨(mem_fsupp hfx).2 ⟨Finset.ne_empty_of_mem hξ, hr⟩,
          (mem_fsupp hfx').2 ⟨Finset.ne_empty_of_mem hξ', hr⟩⟩
      have hτξ : τ ≤ ξ := by
        by_contra hlt
        exact hξn ((low_eq (hcx.trans hcx'.symm) hf (lt_of_not_ge hlt)).1 hξ)
      have hτξ' : τ ≤ ξ' := by
        by_contra hlt
        exact hξ'n ((low_eq (hcx.trans hcx'.symm) hf (lt_of_not_ge hlt)).2 hξ')
      have hs : (rep T r, ξ) ∈ fslots τ T x r := mem_fslots.2 ⟨rfl, hξ, hτξ⟩
      have hs' : (rep T r, ξ') ∈ fslots τ T x' r := mem_fslots.2 ⟨rfl, hξ', hτξ'⟩
      have hsS : (rep T r, ξ) ∉ S₀ := fun hS =>
        hξn (mem_fslots.1 ((patt_root (hπx.trans hπx'.symm) hS hf).1 hs)).2.1
      have hs'S : (rep T r, ξ') ∉ S₀ := fun hS =>
        hξ'n (mem_fslots.1 ((patt_root (hπx.trans hπx'.symm) hS hf).2 hs')).2.1
      obtain ⟨i, hi, hiq⟩ :=
        List.mem_iff_getElem.1 (mem_resL.2 ⟨mem_slots.2 ⟨_, hf, hs⟩, hsS⟩)
      obtain ⟨j, hj, hjq⟩ :=
        List.mem_iff_getElem.1 (mem_resL.2 ⟨mem_slots.2 ⟨_, hf, hs'⟩, hs'S⟩)
      have hlx := hlen x hπx
      have hlx' := hlen x' hπx'
      have ht1 : (tupOf γ τ T S₀ x i : Bits (Pt α γ)) = slotBits γ (rep T r) ξ := by
        rw [tupOf_eq hi, hiq]
      have ht2 : (tupOf γ τ T S₀ x' j : Bits (Pt α γ)) = slotBits γ (rep T r) ξ' := by
        rw [tupOf_eq hj, hjq]
      have hrep : z ⊩ (adjF (slotBits γ (rep T r) ξ : Bits (Pt α γ)) (slotBits γ (rep T r) ξ')).val := by
        by_cases hij : i = j
        · subst hij
          rw [← ht1, ← ht2]
          exact hadj i (hlx ▸ hi)
        · have hjx0 : j < (resL τ T S₀ x).length := by rw [hlx]; rw [hlx'] at hj; exact hj
          have hjx : (resL τ T S₀ x)[j] ∈ fslots τ T x r :=
            (patt_res (hπx.trans hπx'.symm) hjx0 hj hf).2 (by rw [hjq]; exact hs')
          have hik : i < k := hlx ▸ hi
          have hjk : j < k := hlx ▸ hjx0
          have hmem : ((⟨i, hik⟩ : Fin k), (⟨j, hjk⟩ : Fin k)) ∈ I₀ := by
            refine ⟨fun h' => hij (congrArg Fin.val h'), r, hf, ?_, ?_⟩
            · exact (patt_res (hπx.trans hπ₀.symm) hi hik hf).1 (by rw [hiq]; exact hs)
            · exact (patt_res (hπx.trans hπ₀.symm) hjx0 hjk hf).1 hjx
          have hb := forces_iInf.1 hbx ⟨_, hmem⟩
          have hb' := forces_iInf.1 hbx' ⟨_, hmem⟩
          rw [← ht1, ← ht2]
          have e1 := (forces_inf.1 hb).1
          have e2 := (forces_inf.1 hb').2
          cases ho : (c ⟨_, hmem⟩).2
          · rw [ho] at e1 e2
            exact (forces_inf.2 ⟨e1, e2⟩).of_le (val_bit01_le_adjF _ _ _)
          · rw [ho] at e1 e2
            exact (forces_inf.2 ⟨e1, e2⟩).of_le (val_bit10_le_adjF _ _ _)
      exact (forces_inf.2 ⟨forces_inf.2 ⟨eq_rep' z hz3' r hf ξ hτξ,
        eq_rep' z hz3' r hf ξ' hτξ'⟩, hrep⟩).of_le (adjF_congr _ _ _ _)
    refine hmerge x x' hxx' z hz3' hxA hx'A (clqF_intro (fun r hr ξ hξ => ?_)
      (fun r hr ξ hξ ξ' hξ' hne => ?_))
    · rcases Finset.mem_union.1 hξ with h | h
      · exact clqF_mem hclx hr h
      · exact clqF_mem hclx' hr h
    · have hξ1 := Finset.mem_union.1 hξ
      have hξ'1 := Finset.mem_union.1 hξ'
      by_cases h1 : ξ ∈ x.fin r ∧ ξ' ∈ x.fin r
      · exact clqF_adj hclx hr h1.1 h1.2 hne
      by_cases h2 : ξ ∈ x'.fin r ∧ ξ' ∈ x'.fin r
      · exact clqF_adj hclx' hr h2.1 h2.2 hne
      by_cases hx1 : ξ ∈ x.fin r
      · have hξ'x : ξ' ∉ x.fin r := fun h => h1 ⟨hx1, h⟩
        have hξ'x' : ξ' ∈ x'.fin r := hξ'1.resolve_left hξ'x
        exact caseA r hr ξ ξ' hx1 (fun h => h2 ⟨h, hξ'x'⟩) hξ'x' hξ'x
      · have hξx' : ξ ∈ x'.fin r := hξ1.resolve_left hx1
        have hξ'x' : ξ' ∉ x'.fin r := fun h => h2 ⟨hξx', h⟩
        have hξ'x : ξ' ∈ x.fin r := hξ'1.resolve_right hξ'x'
        rw [val_adjF_comm]
        exact caseA r hr ξ' ξ hξ'x hξ'x' hξx' hx1
  /- no private position: two members contradict -/
  by_cases hk0 : k = 0
  · obtain ⟨z6, hz6, x, h⟩ := (hz5unc.of_le (SName.uncountable_le_pair _)).iSup_elim
    obtain ⟨z7, hz7, x', h⟩ := h.iSup_elim
    obtain ⟨z8, hz8, hxx', h⟩ := h.iSup_elim
    exact hind x x' hxx' z8 (hz8.trans (hz7.trans hz6)) (forces_inf.1 h).1 (forces_inf.1 h).2
      fun i hi => absurd hi (by omega)
  set d : Finset ℕ := Finset.range k with hd
  have hdne : d.Nonempty := Finset.nonempty_range_iff.2 hk0
  /- the closure of the private tuples, coded -/
  set M : FStem d → RO (Pt α γ) := fun σ =>
    ⨆ x, A₅ x ⊓ (boxF (tupOf γ τ T S₀ x) d σ.toStem).val with hM
  obtain ⟨e, he⟩ := exists_surjective_nat (FStem d)
  obtain ⟨q6, hq6, W, hW, hiff⟩ := codes hγα ih (fun n => M (e n)) (fstC z5)
  choose nof hnof using he
  set z6 := Pt.withC hγα z5 q6 hq6 with hz6
  have hz6z5 : z6 ≤ z5 := Pt.withC_le hγα z5 q6 hq6
  have hMiff : ∀ z ≤ z6, ∀ σ : FStem d, z ⊩ M σ →
      z ⊩ (BForm.meets (⋃ w ∈ W (nof σ), wordAtom w : Set (Pt α γ))).val := by
    intro z hz σ hσ
    have h1 := (forces_inf.1 ((hiff (nof σ)).mono
      (hz.trans (Pt.withC_le_embC hγα z5 q6 hq6)))).1
    rw [hnof σ] at h1
    exact h1.mp hσ
  have hMiff' : ∀ z ≤ z6, ∀ σ : FStem d,
      z ⊩ (BForm.meets (⋃ w ∈ W (nof σ), wordAtom w : Set (Pt α γ))).val → z ⊩ M σ := by
    intro z hz σ hσ
    have h1 := (forces_inf.1 ((hiff (nof σ)).mono
      (hz.trans (Pt.withC_le_embC hγα z5 q6 hq6)))).2
    rw [hnof σ] at h1
    exact h1.mp hσ
  set Tc : Set (Stem × Word) := {sw | ∃ σ : FStem d, sw.1 = σ.toStem ∧ sw.2 ∈ W (nof σ)}
    with hTcdef
  have hTc : ∀ σ : FStem d, {w | (σ.toStem, w) ∈ Tc} = W (nof σ) := by
    intro σ
    ext w
    constructor
    · rintro ⟨σ', h1, h2⟩
      have : σ = σ' := FStem.toStem_injective h1
      subst this
      exact h2
    · intro hw
      exact ⟨σ, rfl, hw⟩
  set F : CCode := ColorCode.tree d Tc with hFdef
  have hF : F.dim = d ∧ F.Ctbl ∧ (∀ w ∈ F.words, w.Fin) ∧ F.nodes ⊆ Dlt γ := by
    refine ⟨rfl, ?_, ?_, ?_⟩
    · show Tc.Countable
      refine (Set.countable_iUnion fun σ : FStem d =>
        ((hW (nof σ)).1.image fun w => (σ.toStem, w))).mono ?_
      rintro ⟨s', w⟩ ⟨σ, h1, h2⟩
      exact Set.mem_iUnion.2 ⟨σ, w, h2, Prod.ext h1.symm rfl⟩
    · rintro w ⟨s', σ, -, hw⟩
      exact ((hW (nof σ)).2 w hw).1
    · intro n hn
      obtain ⟨w, hw, hn⟩ := Set.mem_iUnion₂.1 hn
      obtain ⟨s', σ, -, hw'⟩ := hw
      exact ((hW (nof σ)).2 w hw').2 hn
  /- (3) for the representing nodes -/
  set par : ℕ → Node := fun i =>
    if h : i < k then ((resL τ T S₀ y₀)[i]'h).1 else Node.cohen (∅ : Set Th) with hpardef
  have hparx : ∀ x (hx : patt τ T S₀ x = π) i (hi : i < k),
      par i = ((resL τ T S₀ x)[i]'(by rw [hlen x hx]; exact hi)).1 := by
    intro x hx i hi
    rw [hpardef]
    simp only [dite_eq_left hi]
    exact patt_par (hπ₀.trans hx.symm) _ _
  have hparT : ∀ i < k, ∃ t ∈ T, par i = rep T t := by
    intro i hik
    obtain ⟨t, ht, hs⟩ := mem_slots.1 (mem_resL.1 (List.getElem_mem hik)).1
    refine ⟨t, ht, ?_⟩
    rw [hpardef]
    simp only [dite_eq_left hik]
    exact (mem_fslots.1 hs).1
  have hpar : ∀ i ∈ d, par i ∈ D γ := by
    intro i hi
    obtain ⟨t, ht, hpt⟩ := hparT i (Finset.mem_range.1 hi)
    rw [hpt]
    exact hTD _ (rep_spec ht).1
  obtain ⟨q7, hq7, τ', hside⟩ := Layers.tail_pt hγ hγlt d hdne par hpar F hF q6
  set z7 := Pt.withC hγα z6 q7 hq7 with hz7
  have hz7z6 : z7 ≤ z6 := Pt.withC_le hγα z6 q7 hq7
  have hz7unc : z7 ⊩ SName.uncountable A₅ := hz5unc.mono (hz7z6.trans hz6z5)
  /- only countably many members use a position below `τ'` -/
  set L : Set (Node × Om1) := {s | s.2 < τ' ∧ ∃ i < k, s.1 = par i} with hL
  have hLc : L.Countable := by
    refine (Set.countable_iUnion fun i : Fin k =>
      ((Om1.countable_Iio τ').image fun ζ => (par i, ζ))).mono ?_
    rintro ⟨t, ζ⟩ ⟨hζ, i, hi, rfl⟩
    exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, ζ, hζ, rfl⟩
  have : Nonempty (Node × Om1) := ⟨(Node.cohen (∅ : Set Th), Om1.zero)⟩
  obtain ⟨g, hg⟩ := SName.exists_range_superset hLc
  set C₀ : SName Word (Pt α γ) := fun x =>
    A₅ x ⊓ SName.check {x | ∃ s ∈ resL τ T S₀ x, s ∈ L} x with hC₀
  have hC₀c : z7 ⊩ SName.countable C₀ := by
    refine (forces_inf.2 ⟨forces_iInf.2 fun n => ?_, forces_iInf.2 fun x =>
      forces_himp.2 fun z hz hx => ?_⟩).of_le (SName.countable_iUnion (A := C₀)
        (fun n x => A₅ x ⊓ SName.check {x | g n ∈ resL τ T S₀ x} x))
    · refine (forces_compl.2 fun z hz h => ?_).of_le (SName.countable_of_subsingleton _)
      obtain ⟨z1, hz1, x, h⟩ := h.iSup_elim
      obtain ⟨z2, hz2, x', h⟩ := h.iSup_elim
      obtain ⟨z3', hz3', hxx', h⟩ := h.iSup_elim
      obtain ⟨h1, h2⟩ := forces_inf.1 h
      have hzz : z3' ≤ embC α γ q4 :=
        hz3'.trans (hz2.trans (hz1.trans (hz.trans ((hz7z6.trans hz6z5).trans (hz5.trans hz3)))))
      have hgx := SName.forces_check.1 (forces_inf.1 h1).2
      have hgx' := SName.forces_check.1 (forces_inf.1 h2).2
      have hS := (pair4 x x' hxx' (fstC z3') (hzq _ hzz)
        (hA'C x _ (forces_inf.1 (forces_inf.1 h1).1).1)
        (hA'C x' _ (forces_inf.1 (forces_inf.1 h2).1).1)).2
      have : g n ∈ S₀ := by
        rw [← hS]
        exact Finset.mem_inter.2 ⟨(mem_resL.1 hgx).1, (mem_resL.1 hgx').1⟩
      exact (mem_resL.1 hgx).2 this
    · obtain ⟨h1, h2⟩ := forces_inf.1 hx
      obtain ⟨s', hs', hsL⟩ := SName.forces_check.1 h2
      obtain ⟨n, hn⟩ := hg hsL
      exact forces_iSup_of n (forces_inf.2 ⟨h1, SName.forces_check.2 (by rw [hn]; exact hs')⟩)
  obtain ⟨z8, hz8, x₁, h⟩ := ((forces_inf.2 ⟨hz7unc, hC₀c⟩).of_le
    (SName.exists_not_mem A₅ C₀)).iSup_elim
  obtain ⟨hx₁, hx₁C⟩ := forces_inf.1 h
  have hz8z3 : z8 ≤ embC α γ q4 := hz8.trans ((hz7z6.trans hz6z5).trans (hz5.trans hz3))
  have hx₁A := (forces_inf.1 hx₁).1
  obtain ⟨-, -, -, hπ₁, -, -⟩ := mem4 x₁ (fstC z8) (hzq z8 hz8z3) (hA'C x₁ z8 hx₁A)
  have hl₁ := hlen x₁ hπ₁
  have hnotL : ∀ s ∈ resL τ T S₀ x₁, s ∉ L := by
    intro s hs hsL
    have hmemK : x₁ ∈ {x | ∃ s ∈ resL τ T S₀ x, s ∈ L} := ⟨s, hs, hsL⟩
    exact Forces.not_compl (forces_inf.2 ⟨hx₁, SName.forces_check.2 hmemK⟩) hx₁C
  set ζ : ℕ → Om1 := fun i =>
    if h : i < (resL τ T S₀ x₁).length then ((resL τ T S₀ x₁)[i]).2 else Om1.zero with hζdef
  have hpz : ∀ i (hi : i < k), (par i, ζ i) = (resL τ T S₀ x₁)[i]'(hl₁ ▸ hi) := by
    intro i hi
    rw [hparx x₁ hπ₁ i hi, hζdef]
    simp only [dite_eq_left (hl₁ ▸ hi : i < (resL τ T S₀ x₁).length)]
  have hτ' : ∀ i ∈ d, τ' ≤ ζ i := by
    intro i hi
    have hik := Finset.mem_range.1 hi
    by_contra hlt
    refine hnotL _ (List.getElem_mem (hl₁ ▸ hik)) ⟨?_, i, hik, ?_⟩
    · rw [← hpz i hik]
      exact not_le.1 hlt
    · rw [← hpz i hik]
  have hdist : ∀ i ∈ d, ∀ j ∈ d, i ≠ j → ((par i).pred, ζ i) ≠ ((par j).pred, ζ j) := by
    intro i hi j hj hij heq
    have hik := Finset.mem_range.1 hi
    have hjk := Finset.mem_range.1 hj
    obtain ⟨ti, hti, hpi⟩ := hparT i hik
    obtain ⟨tj, htj, hpj⟩ := hparT j hjk
    have hpp : par i = par j := by
      rw [hpi, hpj]
      apply rep_congr
      rw [← (rep_spec hti).2, ← (rep_spec htj).2, ← hpi, ← hpj]
      exact (Prod.mk.inj heq).1
    have heq' : (par i, ζ i) = (par j, ζ j) := Prod.ext hpp (Prod.mk.inj heq).2
    rw [hpz i hik, hpz j hjk] at heq'
    exact hij ((List.Nodup.getElem_inj_iff (nodup_resL τ T S₀ x₁)).1 heq')
  have hside8 := hside ζ hτ' hdist z8 (le_embC.1 (hz8.trans (Pt.withC_le_embC hγα z6 q7 hq7)))
  /- the entries of the tuple are nonblank -/
  have hfill : z8 ⊩ ⨅ i ∈ d, (BForm.meets (filledAtom γ (par i) (ζ i) : Set (Pt α γ))).val := by
    refine forces_iInf.2 fun i => forces_iInf.2 fun hi => ?_
    have hik := Finset.mem_range.1 hi
    have hcl₁ := hcl x₁ z8 hz8z3 hx₁A
    obtain ⟨t, ht, hs⟩ := mem_slots.1 (mem_resL.1 (List.getElem_mem (hl₁ ▸ hik))).1
    rw [← hpz i hik] at hs
    obtain ⟨h1, h2, h3⟩ := mem_fslots.1 hs
    simp only at h1 h2 h3
    have hft := clqF_mem hcl₁ (hTlayer t ht) h2
    rw [h1]
    exact filled_agree (fun g hg => hagree g (hgp g (hg.trans hz8z3)) t ht (rep T t)
      (rep_spec ht).1 (rep_spec ht).2.symm (ζ i) h3) hft
  have hnot := hside8.mp hfill
  rw [OCA.memF_congr wordAtom (F := F) (x' := tupOf γ τ T S₀ x₁) fun i hi => by
    have hik : i < k := Finset.mem_range.1 hi
    rw [tupOf_eq (hl₁ ▸ hik), ← hpz i hik]] at hnot
  /- but the tuple lies in the coded closed set -/
  refine Forces.not_compl ((forces_inf.2 ⟨?_, ?_⟩).of_le (memF_tree_le wordAtom _ d Tc)) hnot
  · -- every restriction of the tuple is in the tree
    rw [treeHyp, BF.val_bigAnd]
    refine forces_iInf.2 fun nρ => ?_
    rw [BF.val_imp]
    refine forces_himp.2 fun z hz hts => ?_
    have hbox := hts.of_le (val_tupleStemF_le_boxF _ d nρ.1 nρ.2)
    have hMz : z ⊩ M (lvl nρ.2) := by
      refine forces_iSup_of x₁ (forces_inf.2 ⟨hx₁.mono hz, ?_⟩)
      rw [lvl_toStem]
      exact hbox
    have := hMiff z (hz.trans (hz8.trans hz7z6)) _ hMz
    rw [← hTc, lvl_toStem] at this
    exact this
  · -- the tree is independent
    rw [indepOf, BF.val_bigAnd]
    refine forces_iInf.2 fun στ => ?_
    split_ifs with hcr
    · rw [BForm.val_not, BF.val_and]
      refine forces_compl.2 fun z hz hboth => ?_
      have hzz6 : z ≤ z6 := hz.trans (hz8.trans hz7z6)
      set m := d.sup (fun i => (στ.1.toStem i).length + (στ.2.toStem i).length) with hm
      have hm1 : ∀ i ∈ d, (στ.1.toStem i).length ≤ m := fun i hi =>
        le_trans (Nat.le_add_right _ _) (Finset.le_sup (f := fun i =>
          (στ.1.toStem i).length + (στ.2.toStem i).length) hi)
      have hm2 : ∀ i ∈ d, (στ.2.toStem i).length ≤ m := fun i hi =>
        le_trans (Nat.le_add_left _ _) (Finset.le_sup (f := fun i =>
          (στ.1.toStem i).length + (στ.2.toStem i).length) hi)
      -- a member in the first box
      obtain ⟨z1, hz1, ρ₁, h⟩ := ((forces_inf.1 hboth).1.of_le
        (val_rawTreeMeetsF_le wordAtom d Tc _ m)).iSup_elim
      obtain ⟨z2, hz2, hc₁, h⟩ := h.iSup_elim
      rw [← lvl_toStem, hTc] at h
      obtain ⟨z3'', hz3'', x, h⟩ := (hMiff' z2 ((hz2.trans hz1).trans hzz6) _ h).iSup_elim
      obtain ⟨hx, hbx⟩ := forces_inf.1 h
      have hbx1 : z3'' ⊩ (boxF (tupOf γ τ T S₀ x) d στ.1.toStem).val :=
        hbx.of_le (val_boxF_mono _ d (σ := στ.1.toStem) (σ' := (lvl ρ₁).toStem)
          (fun i hi => by rw [lvl_toStem]; exact prefix_of_consistent hc₁ hm1 i hi))
      -- a member in the second box
      have hz3z : z3'' ≤ z := hz3''.trans (hz2.trans hz1)
      obtain ⟨z4, hz4, ρ₂, h⟩ := (((forces_inf.1 hboth).2.mono hz3z).of_le
        (val_rawTreeMeetsF_le wordAtom d Tc _ m)).iSup_elim
      obtain ⟨z5', hz5', hc₂, h⟩ := h.iSup_elim
      rw [← lvl_toStem, hTc] at h
      have hz5z : z5' ≤ z := (hz5'.trans hz4).trans hz3z
      obtain ⟨z6', hz6', x', h⟩ := (hMiff' z5' (hz5z.trans hzz6) _ h).iSup_elim
      obtain ⟨hx', hbx'⟩ := forces_inf.1 h
      have hbx2 : z6' ⊩ (boxF (tupOf γ τ T S₀ x') d στ.2.toStem).val :=
        hbx'.of_le (val_boxF_mono _ d (σ := στ.2.toStem) (σ' := (lvl ρ₂).toStem)
          (fun i hi => by rw [lvl_toStem]; exact prefix_of_consistent hc₂ hm2 i hi))
      have hz6z : z6' ≤ z3'' := hz6'.trans (hz5'.trans hz4)
      by_cases hxx' : x = x'
      · subst hxx'
        have hb := forces_inf.2 ⟨hbx1.mono hz6z, hbx2⟩
        rw [val_boxF_cross_self _ hdne hcr] at hb
        exact not_forces_bot _ hb
      · refine hind x x' hxx' z6' ((hz6z.trans hz3z).trans (hzz6.trans hz6z5)) (hx.mono hz6z) hx'
          fun i hi => (forces_inf.2 ⟨hbx1.mono hz6z, hbx2⟩).of_le
            (val_boxF_cross_adj _ _ hcr (Finset.mem_range.2 hi))
    · rw [BF.val_top]
      exact forces_top _

end L2

end

end OCA
