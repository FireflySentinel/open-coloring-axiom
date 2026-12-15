import OCA.Construction.API
import OCA.Construction.Unfold
import OCA.Construction.Order
import OCA.L2.Proj

/-!
# Words, legality and the projections between the two-step preorders (used by Lemma 2)

* Interface (§2 basics, provided by oca-e1; kept here as `L2.I.*` until available).
* Elementary facts on restricting and gluing words.
* `Sok_iff`: legality of a word is the clique statement at each `R` layer it uses
  (the membership of the pair in `C_{ρ+1} * S_ρ` is automatic).
* Monotonicity, cuts at a layer, domination (`legal_of_dom`).
-/

namespace OCA

noncomputable section

open Classical

set_option linter.unusedSectionVars false

namespace L2

/-! ## Interface: §2 basics (oca-e1) -/

namespace I

/-- (oca-e1) Initial segments are complete: restriction is a reduction. -/
theorem Cle_splice {α : WithTop Th} {η : Th} (hη : (η : WithTop Th) ≤ α) {p q : Cond}
    (hp : p ∈ Cs α) (hq : Cle η q (p.restrict η)) :
    Cle α (Cond.splice q p η) p ∧ Cle η ((Cond.splice q p η).restrict η) q := by
  refine ⟨(splice_mem hη hp hq).2, ?_⟩
  rw [splice_restrict_eq hq.1]
  exact CLe.refl hq.1

/-- (oca-e1: `countablyClosed_C` in Construction/Order.lean) `C_α` is countably closed. -/
theorem C_countablyClosed (α : WithTop Th) : CountablyClosed (C α) := countablyClosed_C α

end I

/-! ## Conditions -/

theorem Cond.restrict_restrict' {p : Cond} {η η' : Th} (h : η' ≤ η) :
    (p.restrict η).restrict η' = p.restrict η' := by
  funext ξ
  simp only [Cond.restrict]
  by_cases h1 : ξ < η'
  · rw [if_pos h1, if_pos h1, if_pos (lt_of_lt_of_le h1 h)]
  · rw [if_neg h1, if_neg h1]

theorem Cond.restrict_lt' (p : Cond) {α ξ : Th} (h : ξ < α) : p.restrict α ξ = p ξ := if_pos h

theorem Cond.restrict_splice {q p : Cond} {η η' : Th} (h : η' ≤ η) :
    (Cond.splice q p η).restrict η' = q.restrict η' := by
  funext ξ
  simp only [Cond.restrict, Cond.splice]
  by_cases h1 : ξ < η'
  · rw [if_pos h1, if_pos h1, if_pos (lt_of_lt_of_le h1 h)]
  · rw [if_neg h1, if_neg h1]

theorem Cle.of_le {α : WithTop Th} {p q : C α} (h : p ≤ q) : Cle α p.val q.val :=
  ⟨p.mem, q.mem, h⟩

theorem Cle.le {α : WithTop Th} {p q : C α} (h : Cle α p.val q.val) : p ≤ q := by
  obtain ⟨_, _, h⟩ := h
  exact h

/-! ## Nodes -/

theorem mem_Dlt_iff {β : WithTop Th} {n : Node} :
    n ∈ Dlt β ↔ (n.layer : WithTop Th) < β ∧ n ∈ (spec n.layer).nodes := by
  constructor
  · rintro ⟨η, hη, hn⟩
    rw [layer_of_mem_spec_nodes hn]
    exact ⟨hη, hn⟩
  · rintro ⟨h1, h2⟩
    exact ⟨n.layer, h1, h2⟩

theorem Dlt_mono {β β' : WithTop Th} (h : β ≤ β') : Dlt β ⊆ Dlt β' := fun _ ⟨η, hη, hn⟩ =>
  ⟨η, lt_of_lt_of_le hη h, hn⟩

@[simp] theorem layer_cohen (i : Dl) : (Node.cohen i).layer = Th.zero := rfl

/-! ## Words -/

namespace W

theorem ext' {w v : Word} (h1 : w.str = v.str) (h2 : w.fin = v.fin) : w = v := by
  cases w
  cases v
  simp only at h1 h2
  subst h1 h2
  rfl

theorem restrict_str (w : Word) (J : Set Node) (i : Dl) :
    (w.restrict J).str i = if Node.cohen i ∈ J then w.str i else [] := rfl

theorem restrict_fin (w : Word) (J : Set Node) (r : Node) (n : ℕ) :
    (w.restrict J).fin r n = if r ∈ J then w.fin r n else ∅ := rfl

theorem below_fin (w : Word) (β : Th) (r : Node) (n : ℕ) :
    (w.below β).fin r n = if r.layer < β then w.fin r n else ∅ := by
  simp only [Word.below, restrict_fin, Set.mem_setOf_eq]

theorem below_str (w : Word) (β : Th) (i : Dl) :
    (w.below β).str i = if Th.zero < β then w.str i else [] := by
  simp only [Word.below, restrict_str, Set.mem_setOf_eq, layer_cohen]

theorem atLayer_fin (w : Word) (β : Th) (r : Node) (n : ℕ) :
    (w.atLayer β).fin r n = if r.layer = β then w.fin r n else ∅ := by
  simp only [Word.atLayer, restrict_fin, Set.mem_setOf_eq]

theorem atLayer_str (w : Word) (β : Th) (i : Dl) :
    (w.atLayer β).str i = if Th.zero = β then w.str i else [] := by
  simp only [Word.atLayer, restrict_str, Set.mem_setOf_eq, layer_cohen]

theorem le_iff {w v : Word} :
    w ≤ v ↔ (∀ i, v.str i <+: w.str i) ∧ ∀ r n, v.fin r n ⊆ w.fin r n := Iff.rfl

theorem le_restrict (w : Word) (J : Set Node) : w ≤ w.restrict J := by
  refine ⟨fun i => ?_, fun r n => ?_⟩
  · rw [restrict_str]
    split_ifs
    · exact List.prefix_refl _
    · exact List.nil_prefix
  · rw [restrict_fin]
    split_ifs
    · exact subset_refl _
    · exact Finset.empty_subset _

theorem restrict_mono {w v : Word} (h : w ≤ v) (J : Set Node) : w.restrict J ≤ v.restrict J := by
  refine ⟨fun i => ?_, fun r n => ?_⟩
  · rw [restrict_str, restrict_str]
    split_ifs
    · exact h.1 i
    · exact List.prefix_refl _
  · rw [restrict_fin, restrict_fin]
    split_ifs
    · exact h.2 r n
    · exact subset_refl _

theorem below_mono {w v : Word} (h : w ≤ v) (β : Th) : w.below β ≤ v.below β :=
  restrict_mono h _

theorem le_below (w : Word) (β : Th) : w ≤ w.below β := le_restrict w _

theorem restrict_restrict (w : Word) (J K : Set Node) :
    (w.restrict J).restrict K = w.restrict (J ∩ K) := by
  refine ext' (funext fun i => ?_) (funext fun r => funext fun n => ?_)
  · simp only [restrict_str, Set.mem_inter_iff]
    by_cases h1 : Node.cohen i ∈ J <;> by_cases h2 : Node.cohen i ∈ K <;> simp [h1, h2]
  · simp only [restrict_fin, Set.mem_inter_iff]
    by_cases h1 : r ∈ J <;> by_cases h2 : r ∈ K <;> simp [h1, h2]

theorem restrict_congr {w : Word} {J K : Set Node} (h : ∀ n, n ∈ J ↔ n ∈ K) :
    w.restrict J = w.restrict K := by
  have : J = K := Set.ext h
  rw [this]

theorem below_below (w : Word) {ρ ρ' : Th} (h : ρ' ≤ ρ) : (w.below ρ).below ρ' = w.below ρ' := by
  unfold Word.below
  rw [restrict_restrict]
  exact restrict_congr fun n => ⟨fun hn => hn.2, fun hn => ⟨lt_of_lt_of_le hn h, hn⟩⟩

theorem atLayer_below (w : Word) {ρ ρ' : Th} (h : ρ' < ρ) :
    (w.below ρ).atLayer ρ' = w.atLayer ρ' := by
  unfold Word.below Word.atLayer
  rw [restrict_restrict]
  refine restrict_congr fun n => ⟨fun hn => hn.2, fun hn => ⟨?_, hn⟩⟩
  show n.layer < ρ
  have hn' : n.layer = ρ' := hn
  rw [hn']
  exact h

theorem Fin.restrict {w : Word} (hw : w.Fin) (J : Set Node) : (w.restrict J).Fin := by
  refine ⟨hw.1.subset fun i hi => ?_, hw.2.subset fun rn hrn => ?_⟩
  · simp only [Set.mem_setOf_eq, restrict_str] at hi ⊢
    split_ifs at hi
    · exact hi
    · exact (hi rfl).elim
  · simp only [Set.mem_setOf_eq, restrict_fin] at hrn ⊢
    split_ifs at hrn
    · exact hrn
    · exact (hrn rfl).elim

theorem mem_supp_restrict {w : Word} {J : Set Node} {n : Node} (h : n ∈ (w.restrict J).supp) :
    n ∈ w.supp ∧ n ∈ J := by
  rcases h with ⟨i, rfl, hi⟩ | ⟨k, hk⟩
  · rw [restrict_str] at hi
    split_ifs at hi with h1
    · exact ⟨Or.inl ⟨i, rfl, hi⟩, h1⟩
    · exact (hi rfl).elim
  · rw [restrict_fin] at hk
    split_ifs at hk with h1
    · exact ⟨Or.inr ⟨k, hk⟩, h1⟩
    · exact (hk rfl).elim

theorem supp_restrict_subset (w : Word) (J : Set Node) : (w.restrict J).supp ⊆ w.supp :=
  fun _ hn => (mem_supp_restrict hn).1

theorem empty_str (i : Dl) : Word.empty.str i = [] := rfl

theorem empty_fin (r : Node) (n : ℕ) : Word.empty.fin r n = ∅ := rfl

theorem empty_Fin : Word.empty.Fin :=
  ⟨Set.finite_empty.subset fun _ (hi : Word.empty.str _ ≠ []) => hi rfl,
    Set.finite_empty.subset fun _ (h : Word.empty.fin _ _ ≠ ∅) => h rfl⟩

theorem empty_supp : Word.empty.supp = ∅ := by
  ext n
  constructor
  · rintro (⟨i, -, hi⟩ | ⟨k, hk⟩)
    exacts [hi rfl, hk rfl]
  · intro h
    exact h.elim

theorem restrict_empty (J : Set Node) : Word.empty.restrict J = Word.empty := by
  refine ext' (funext fun i => ?_) (funext fun r => funext fun n => ?_)
  · rw [restrict_str]
    split_ifs <;> rfl
  · rw [restrict_fin]
    split_ifs <;> rfl

theorem le_empty (w : Word) : w ≤ Word.empty :=
  ⟨fun _ => List.nil_prefix, fun _ _ => Finset.empty_subset _⟩

/-- At a nonzero layer, a word is used iff some finite set at a node of that layer is nonempty. -/
theorem atLayer_ne_empty {w : Word} {ρ : Th} (hρ : ρ ≠ Th.zero) :
    w.atLayer ρ ≠ Word.empty ↔ ∃ r n, r.layer = ρ ∧ w.fin r n ≠ ∅ := by
  constructor
  · intro h
    by_contra hne
    push_neg at hne
    refine h (ext' (funext fun i => ?_) (funext fun r => funext fun n => ?_))
    · rw [atLayer_str, if_neg (Ne.symm hρ)]
      rfl
    · rw [atLayer_fin]
      split_ifs with hr
      · exact hne r n hr
      · rfl
  · rintro ⟨r, n, hr, hne⟩ h
    have := congrArg (fun v : Word => v.fin r n) h
    simp only [atLayer_fin, if_pos hr] at this
    exact hne this

/-- A word supported below `β` is its own restriction below `β`. -/
theorem below_eq_self {w : Word} {β : WithTop Th} {η : Th} (hη : β ≤ (η : WithTop Th))
    (h : w.supp ⊆ Dlt β) : w.below η = w := by
  refine ext' (funext fun i => ?_) (funext fun r => funext fun n => ?_)
  · rw [below_str]
    split_ifs with h0
    · rfl
    · by_contra hne
      have hmem : Node.cohen i ∈ w.supp := Or.inl ⟨i, rfl, Ne.symm hne⟩
      have := (mem_Dlt_iff.1 (h hmem)).1
      rw [layer_cohen] at this
      refine h0 (Th.coe_lt_coe.1 (lt_of_lt_of_le this hη))
  · rw [below_fin]
    split_ifs with h0
    · rfl
    · by_contra hne
      have hmem : r ∈ w.supp := Or.inr ⟨n, Ne.symm hne⟩
      exact h0 (Th.coe_lt_coe.1 (lt_of_lt_of_le (mem_Dlt_iff.1 (h hmem)).1 hη))

/-- The restriction below `η` of a word supported below `β` is supported below `η`. -/
theorem supp_below {w : Word} {β : WithTop Th} (h : w.supp ⊆ Dlt β) (η : Th) :
    (w.below η).supp ⊆ Dlt (η : WithTop Th) ⊓ Dlt β := by
  intro n hn
  obtain ⟨h1, h2⟩ := mem_supp_restrict hn
  have hD := h h1
  exact ⟨mem_Dlt_iff.2 ⟨Th.coe_lt_coe.2 h2, (mem_Dlt_iff.1 hD).2⟩, hD⟩

end W

/-! ## Legality of words -/

theorem cliqueRO_congr {cv : Th → Word → Set (Cond × Word)} {ρ : Th} {w w' : Word}
    (h : ∀ r n, r.layer = ρ → w.fin r n = w'.fin r n) :
    cliqueRO spec cv ρ w = cliqueRO spec cv ρ w' := by
  unfold cliqueRO
  refine iInf_congr fun r => iInf_congr fun n => iInf_congr fun hr => ?_
  rw [h r n hr]

theorem cliqueVal_congr' {ρ : Th} {w w' : Word}
    (h : ∀ r n, r.layer = ρ → w.fin r n = w'.fin r n) :
    cliqueVal spec ρ w = cliqueVal spec ρ w' := by
  rw [cliqueVal_spec, cliqueVal_spec, cliqueRO_congr h]

theorem mem_cliqueVal {ρ : Th} (hρ : ρ.IsR) {x : Cond × Word} {w : Word} :
    x ∈ cliqueVal spec ρ w ↔ ∃ h : x ∈ PSet spec (cliqueVal spec) ρ.succ ρ,
      (⟨x, h⟩ : Pt ρ.succ ρ) ⊩ cliqueRO spec (cliqueVal spec) ρ w := by
  rw [cliqueVal_spec, if_pos hρ]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.mem, hy⟩
  · rintro ⟨h, hx⟩
    exact ⟨⟨x, h⟩, hx, rfl⟩

/-- The clique statement of `w` at the `R` layer `ρ`, forced by the prefix of `p` over the part of
`w` below `ρ`. -/
def ClqHolds (p : Cond) (ρ : Th) (w : Word) : Prop :=
  ∀ h : (p.restrict ρ.succ, w.below ρ) ∈ PSet spec (cliqueVal spec) ρ.succ ρ,
    (⟨_, h⟩ : Pt ρ.succ ρ) ⊩ cliqueRO spec (cliqueVal spec) ρ w

theorem Sok_def {β : WithTop Th} {p : Cond} {w : Word} :
    p ∈ Sok β w ↔ w.Fin ∧ w.supp ⊆ Dlt β ∧ (∀ r n, w.fin r n ≠ ∅ → r.IsRNode) ∧
      ∀ ρ : Th, ρ.IsR → (ρ : WithTop Th) < β →
      w.atLayer ρ ≠ Word.empty → (p.restrict ρ.succ, w.below ρ) ∈ cliqueVal spec ρ w := Iff.rfl

/-- The clause "finite sets only at `R` nodes". -/
def OnR (w : Word) : Prop := ∀ r n, w.fin r n ≠ ∅ → r.IsRNode

theorem OnR.restrict {w : Word} (h : OnR w) (J : Set Node) : OnR (w.restrict J) := fun r n hrn =>
  h r n (by rw [W.restrict_fin] at hrn; split_ifs at hrn; exacts [hrn, (hrn rfl).elim])

/-- Legality is the clique statement at each `R` layer used. -/
theorem Sok_iff {α β : WithTop Th} (hβ : β ≤ α) {p : Cond} (hp : p ∈ Cs α) {w : Word} :
    p ∈ Sok β w ↔ w.Fin ∧ w.supp ⊆ Dlt β ∧ OnR w ∧ ∀ ρ : Th, ρ.IsR → (ρ : WithTop Th) < β →
      w.atLayer ρ ≠ Word.empty → ClqHolds p ρ w := by
  rw [Sok_def]
  constructor
  · rintro ⟨h1, h2, h0, h3⟩
    refine ⟨h1, h2, h0, fun ρ hR hρ hne h => ?_⟩
    obtain ⟨h', hf⟩ := (mem_cliqueVal hR).1 (h3 ρ hR hρ hne)
    exact hf
  · rintro ⟨h1, h2, h0, h3⟩
    refine ⟨h1, h2, h0, ?_⟩
    intro ρ
    induction ρ using WellFoundedLT.induction with
    | ind ρ ih =>
      intro hR hρβ hne
      have hmem : (p.restrict ρ.succ, w.below ρ) ∈ PSet spec (cliqueVal spec) ρ.succ ρ := by
        refine ⟨restrict_mem_Cset hp ((Th.succ_le_of_coe_lt hρβ).trans hβ),
          W.Fin.restrict h1 _, fun n hn => (W.supp_below h2 ρ hn).1, OnR.restrict h0 _, ?_⟩
        intro ρ' hR' hρ' hne'
        have hρ'' : ρ' < ρ := Th.coe_lt_coe.1 hρ'
        rw [Cond.restrict_restrict' (Th.succ_le_succ_iff.2 hρ''.le), W.below_below w hρ''.le,
          cliqueVal_congr' (w' := w) (fun r n hr => by rw [W.below_fin, if_pos (hr ▸ hρ'')])]
        exact ih ρ' hρ'' hR' (lt_trans hρ' hρβ) (by rwa [W.atLayer_below w hρ''] at hne')
      exact (mem_cliqueVal hR).2 ⟨hmem, h3 ρ hR hρβ hne hmem⟩

/-- Domination: `w` is legal if at each `R` layer it uses, its finite sets there are those of a
legal word `v` whose part below the layer is weaker. -/
theorem legal_of_dom {α β : WithTop Th} (hβ : β ≤ α) {p : Cond} (hp : p ∈ Cs α) {w : Word}
    (h1 : w.Fin) (h2 : w.supp ⊆ Dlt β) (h0 : OnR w)
    (h3 : ∀ ρ : Th, ρ.IsR → (ρ : WithTop Th) < β → w.atLayer ρ ≠ Word.empty →
      ∃ (v : Word) (β' : WithTop Th), (ρ : WithTop Th) < β' ∧ p ∈ Sok β' v ∧
        (∀ r n, r.layer = ρ → v.fin r n = w.fin r n) ∧ w.below ρ ≤ v.below ρ) :
    p ∈ Sok β w := by
  refine (Sok_iff hβ hp).2 ⟨h1, h2, h0, fun ρ hR hρ hne h => ?_⟩
  obtain ⟨v, β', hρ', hv, hfin, hle⟩ := h3 ρ hR hρ hne
  have hρ0 : ρ ≠ Th.zero := Th.ne_zero_of_isR hR
  have hne' : v.atLayer ρ ≠ Word.empty := by
    obtain ⟨r, n, hr, hrn⟩ := (W.atLayer_ne_empty hρ0).1 hne
    exact (W.atLayer_ne_empty hρ0).2 ⟨r, n, hr, by rw [hfin r n hr]; exact hrn⟩
  obtain ⟨hv', hf⟩ := (mem_cliqueVal hR).1 (((Sok_def).1 hv).2.2.2 ρ hR hρ' hne')
  rw [cliqueRO_congr (w := w) (w' := v) (fun r n hr => (hfin r n hr).symm)]
  exact hf.mono ⟨le_rfl, hle⟩

/-- Legality only depends on the prefixes below the successors of the `R` layers. -/
theorem Sok_congr {β : WithTop Th} {p p' : Cond}
    (h : ∀ ρ : Th, ρ.IsR → (ρ : WithTop Th) < β → p.restrict ρ.succ = p'.restrict ρ.succ)
    {w : Word} (hw : p ∈ Sok β w) : p' ∈ Sok β w := by
  obtain ⟨h1, h2, h0, h3⟩ := hw
  refine ⟨h1, h2, h0, fun ρ hR hρ hne => ?_⟩
  rw [← h ρ hR hρ]
  exact h3 ρ hR hρ hne

/-- Legality is preserved by strengthening the condition. -/
theorem Sok_mono {α β : WithTop Th} (hβ : β ≤ α) {p q : Cond} (hpq : Cle α p q) {w : Word}
    (hw : q ∈ Sok β w) : p ∈ Sok β w := by
  obtain ⟨h1, h2, h0, h3⟩ := (Sok_iff hβ (CLe.mem_right hpq)).1 hw
  refine (Sok_iff hβ (CLe.mem_left hpq)).2 ⟨h1, h2, h0, fun ρ hR hρ hne h => ?_⟩
  have hq : (q.restrict ρ.succ, w.below ρ) ∈ PSet spec (cliqueVal spec) ρ.succ ρ :=
    ((mem_cliqueVal hR).1 (((Sok_def).1 hw).2.2.2 ρ hR hρ hne)).1
  exact (h3 ρ hR hρ hne hq).mono ⟨(CLe.restrict ((Th.succ_le_of_coe_lt hρ).trans hβ) hpq).2.2,
    le_rfl⟩

theorem Sok_empty (β : WithTop Th) (p : Cond) : p ∈ Sok β Word.empty := by
  refine ⟨W.empty_Fin, by rw [W.empty_supp]; exact Set.empty_subset _,
    fun r n h => (h rfl).elim, fun ρ _ _ hne => ?_⟩
  exact (hne (by unfold Word.atLayer; exact W.restrict_empty _)).elim

/-- Cutting a legal word at a layer. -/
theorem Sok_below {β : WithTop Th} {p : Cond} {w : Word} (hw : p ∈ Sok β w) {η : Th}
    (hη : (η : WithTop Th) ≤ β) : p ∈ Sok η (w.below η) := by
  obtain ⟨h1, h2, h0, h3⟩ := hw
  refine ⟨W.Fin.restrict h1 _, fun n hn => (W.supp_below h2 η hn).1, OnR.restrict h0 _,
    fun ρ hR hρ hne => ?_⟩
  have hρ' : ρ < η := Th.coe_lt_coe.1 hρ
  rw [W.below_below w hρ'.le,
    cliqueVal_congr' (w' := w) (fun r n hr => by rw [W.below_fin, if_pos (hr ▸ hρ')])]
  exact h3 ρ hR (lt_of_lt_of_le hρ hη) (by rwa [W.atLayer_below w hρ'] at hne)

/-- A legal word supported below `β` stays legal for larger `β'`. -/
theorem Sok_up {β β' : WithTop Th} (hββ' : β ≤ β') {p : Cond} {w : Word} (hw : p ∈ Sok β w) :
    p ∈ Sok β' w := by
  obtain ⟨h1, h2, h0, h3⟩ := hw
  refine ⟨h1, h2.trans (Dlt_mono hββ'), h0, fun ρ hR hρ hne => ?_⟩
  by_cases hρβ : (ρ : WithTop Th) < β
  · exact h3 ρ hR hρβ hne
  · exfalso
    obtain ⟨r, n, hr, hrn⟩ := (W.atLayer_ne_empty (Th.ne_zero_of_isR hR)).1 hne
    have := (mem_Dlt_iff.1 (h2 (Or.inr ⟨n, hrn⟩))).1
    rw [hr] at this
    exact hρβ this

theorem Sok.Fin {β : WithTop Th} {p : Cond} {w : Word} (h : p ∈ Sok β w) : w.Fin := h.1

theorem Sok.supp {β : WithTop Th} {p : Cond} {w : Word} (h : p ∈ Sok β w) : w.supp ⊆ Dlt β :=
  h.2.1

theorem Sok.onR {β : WithTop Th} {p : Cond} {w : Word} (h : p ∈ Sok β w) : OnR w := h.2.2.1

/-! ## Layerwise consequences of the order of `C_α` -/

/-- At an `R` layer a stronger condition keeps the listed nodes, the height and the strings. -/
theorem Cle_R_layer {α : WithTop Th} {ρ : Th} (hR : ρ.IsR) (hρ : (ρ : WithTop Th) < α)
    {p q : Cond} (h : Cle α p q) :
    (q ρ).r.nodes ⊆ (p ρ).r.nodes ∧ (q ρ).r.height ≤ (p ρ).r.height ∧
      ∀ r ∈ (q ρ).r.nodes, ∀ ζ < (q ρ).r.height, (p ρ).r.str r ζ = (q ρ).r.str r ζ := by
  obtain ⟨hp, hq, h⟩ := h
  suffices key : ∀ a b : C α, a ≤ b → (b.val ρ).r.nodes ⊆ (a.val ρ).r.nodes ∧
      (b.val ρ).r.height ≤ (a.val ρ).r.height ∧ ∀ r ∈ (b.val ρ).r.nodes, ∀ ζ < (b.val ρ).r.height,
        (a.val ρ).r.str r ζ = (b.val ρ).r.str r ζ from key ⟨p, hp⟩ ⟨q, hq⟩ h
  intro a b hab
  rw [CT.le_def] at hab
  induction hab with
  | refl => exact ⟨subset_refl _, le_rfl, fun _ _ _ _ => rfl⟩
  | tail _ hbc ih =>
    rename_i b c _
    have hl := hbc ρ hρ
    rw [spec_le_R hR] at hl
    obtain ⟨-, h1, h2, h3, -⟩ := hl
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨h1.trans i1, h2.trans i2, fun r hr ζ hζ => ?_⟩
    rw [i3 r (h1 hr) ζ (lt_of_lt_of_le hζ h2), h3 r hr ζ hζ]

/-- At a `T` layer a stronger condition keeps the listed parents, the height and the stems. -/
theorem Cle_T_layer {α : WithTop Th} {γ : Th} (hT : γ.IsT) (hγ : (γ : WithTop Th) < α)
    {p q : Cond} (h : Cle α p q) :
    (q γ).t.parents ⊆ (p γ).t.parents ∧ (q γ).t.height ≤ (p γ).t.height ∧
      (∀ t ∈ (q γ).t.parents, ∀ ζ < (q γ).t.height, (p γ).t.stem t ζ = (q γ).t.stem t ζ) ∧
      (q γ).t.side ⊆ (p γ).t.side := by
  obtain ⟨hp, hq, h⟩ := h
  suffices key : ∀ a b : C α, a ≤ b → (b.val γ).t.parents ⊆ (a.val γ).t.parents ∧
      (b.val γ).t.height ≤ (a.val γ).t.height ∧
      (∀ t ∈ (b.val γ).t.parents, ∀ ζ < (b.val γ).t.height,
        (a.val γ).t.stem t ζ = (b.val γ).t.stem t ζ) ∧
      (b.val γ).t.side ⊆ (a.val γ).t.side from key ⟨p, hp⟩ ⟨q, hq⟩ h
  intro a b hab
  rw [CT.le_def] at hab
  induction hab with
  | refl => exact ⟨subset_refl _, le_rfl, fun _ _ _ _ => rfl, subset_refl _⟩
  | tail _ hbc ih =>
    rename_i b c _
    have hl := hbc γ hγ
    rw [spec_le_T hT] at hl
    obtain ⟨-, h1, h2, h3, h4, -⟩ := hl
    obtain ⟨i1, i2, i3, i4⟩ := ih
    refine ⟨h1.trans i1, h2.trans i2, fun t ht ζ hζ => ?_, h4.trans i4⟩
    rw [i3 t (h1 ht) ζ (lt_of_lt_of_le hζ h2), h3 t ht ζ hζ]

theorem Cs.small {α : WithTop Th} {p : Cond} (hp : p ∈ Cs α) : p.Small := hp.1

/-- A filled stem position is below the height at a listed parent. -/
theorem stem_listed {α : WithTop Th} {p : Cond} (hp : p ∈ Cs α) {γ : Th} {t : Node} {ζ : Om1}
    (h : (p γ).t.stem t ζ ≠ none) : t ∈ (p γ).t.parents ∧ ζ < (p γ).t.height :=
  ((hp.1.2 γ).1).2.2.1 t ζ h

/-- A `1` of a string is below the height at a listed node. -/
theorem str_listed {α : WithTop Th} {p : Cond} (hp : p ∈ Cs α) {ρ : Th} {r : Node} {ζ : Om1}
    (h : (p ρ).r.str r ζ = true) : r ∈ (p ρ).r.nodes ∧ ζ < (p ρ).r.height :=
  ((hp.1.2 ρ).2).2 r ζ h

/-! ## The two-step preorders -/

section TwoStep

variable {α β : WithTop Th}

theorem Pt.le_iff {x y : Pt α β} : x ≤ y ↔ Cle α x.val.1 y.val.1 ∧ x.val.2 ≤ y.val.2 :=
  ⟨fun h => ⟨⟨x.mem.1, y.mem.1, h.1⟩, h.2⟩, fun h => ⟨h.1.2.2, h.2⟩⟩

/-- A pair. -/
def Pt.mk' (p : Cond) (s : Word) (hp : p ∈ Cs α) (hs : p ∈ Sok β s) : Pt α β :=
  ⟨(p, s), hp, hs⟩

@[simp] theorem Pt.mk'_val (p : Cond) (s : Word) (hp : p ∈ Cs α) (hs : p ∈ Sok β s) :
    (Pt.mk' p s hp hs : Pt α β).val = (p, s) := rfl

/-- `p ↦ (p, ∅)`. -/
def embC (α β : WithTop Th) (p : C α) : Pt α β := Pt.mk' p.val Word.empty p.mem (Sok_empty _ _)

theorem embC_mono {p q : C α} (h : p ≤ q) : embC α β p ≤ embC α β q := ⟨h, le_rfl⟩

theorem le_embC {x : Pt α β} {p : C α} : x ≤ embC α β p ↔ Cle α x.val.1 p.val :=
  ⟨fun h => (Pt.le_iff.1 h).1, fun h => Pt.le_iff.2 ⟨h, W.le_empty _⟩⟩

/-- The `C`-part of a pair. -/
def fstC (x : Pt α β) : C α := ⟨x.val.1, x.mem.1⟩

theorem le_embC_fstC (x : Pt α β) : x ≤ embC α β (fstC x) := le_embC.2 (CLe.refl x.mem.1)

theorem fstC_mono {x y : Pt α β} (h : x ≤ y) : fstC x ≤ fstC y := h.1

/-- Replacing the `C`-part of a pair by a stronger condition. -/
def Pt.withC (hβα : β ≤ α) (x : Pt α β) (q : C α) (hq : q ≤ fstC x) : Pt α β :=
  Pt.mk' q.val x.val.2 q.mem (Sok_mono hβα (Cle.of_le hq) x.mem.2)

theorem Pt.withC_le (hβα : β ≤ α) (x : Pt α β) (q : C α) (hq : q ≤ fstC x) :
    Pt.withC hβα x q hq ≤ x := ⟨hq, le_rfl⟩

theorem Pt.withC_le_embC (hβα : β ≤ α) (x : Pt α β) (q : C α) (hq : q ≤ fstC x) :
    Pt.withC hβα x q hq ≤ embC α β q := le_embC.2 (CLe.refl q.mem)

/-- Restricting the `C`-part. -/
def resC {α' : Th} (hα : (α' : WithTop Th) ≤ α) (hβ : β ≤ (α' : WithTop Th)) (x : Pt α β) :
    Pt α' β :=
  Pt.mk' (x.val.1.restrict α') x.val.2 (restrict_mem_Cset x.mem.1 hα)
    (Sok_congr (fun ρ _ hρ => (Cond.restrict_restrict'
      (Th.coe_le_coe.1 ((Th.succ_le_of_coe_lt hρ).trans hβ))).symm) x.mem.2)

theorem isProj_resC {α' : Th} (hα : (α' : WithTop Th) ≤ α) (hβ : β ≤ (α' : WithTop Th)) :
    IsProj (resC hα hβ) where
  mono x y h := by
    rw [Pt.le_iff] at h ⊢
    exact ⟨CLe.restrict hα h.1, h.2⟩
  lift z y hy := by
    rw [Pt.le_iff] at hy
    obtain ⟨hs1, hs2⟩ := I.Cle_splice hα z.mem.1 hy.1
    refine ⟨Pt.mk' (Cond.splice y.val.1 z.val.1 α') y.val.2 (CLe.mem_left hs1)
      (Sok_congr (fun ρ _ hρ => (Cond.restrict_splice
        (Th.coe_le_coe.1 ((Th.succ_le_of_coe_lt hρ).trans hβ))).symm) y.mem.2), ?_, ?_⟩
    · exact Pt.le_iff.2 ⟨hs1, hy.2⟩
    · exact Pt.le_iff.2 ⟨hs2, le_rfl⟩

/-- Gluing: `u` below `η`, the union of `a` and `a'` from `η` on (strings from `u`). -/
def glue (u a a' : Word) (η : Th) : Word :=
  ⟨u.str, fun r n => if r.layer < η then u.fin r n else a.fin r n ∪ a'.fin r n⟩

theorem glue_fin_lt {u a a' : Word} {η : Th} {r : Node} (h : r.layer < η) (n : ℕ) :
    (glue u a a' η).fin r n = u.fin r n := if_pos h

theorem glue_fin_ge {u a a' : Word} {η : Th} {r : Node} (h : ¬ r.layer < η) (n : ℕ) :
    (glue u a a' η).fin r n = a.fin r n ∪ a'.fin r n := if_neg h

theorem glue_le_left {u a a' : Word} {η : Th} (h0 : Th.zero < η) (hu : u ≤ a.below η) :
    glue u a a' η ≤ a := by
  refine ⟨fun i => ?_, fun r n => ?_⟩
  · have := hu.1 i
    rwa [W.below_str, if_pos h0] at this
  · by_cases hr : r.layer < η
    · rw [glue_fin_lt hr]
      have := hu.2 r n
      rwa [W.below_fin, if_pos hr] at this
    · rw [glue_fin_ge hr]
      exact Finset.subset_union_left

theorem glue_le_right {u a a' : Word} {η : Th} (h0 : Th.zero < η) (hu : u ≤ a'.below η) :
    glue u a a' η ≤ a' := by
  refine ⟨fun i => ?_, fun r n => ?_⟩
  · have := hu.1 i
    rwa [W.below_str, if_pos h0] at this
  · by_cases hr : r.layer < η
    · rw [glue_fin_lt hr]
      have := hu.2 r n
      rwa [W.below_fin, if_pos hr] at this
    · rw [glue_fin_ge hr]
      exact Finset.subset_union_right

theorem glue_below {u a a' : Word} {η ρ : Th} (hρ : ρ ≤ η) :
    (glue u a a' η).below ρ = u.below ρ := by
  refine W.ext' (funext fun i => ?_) (funext fun r => funext fun n => ?_)
  · rw [W.below_str, W.below_str]
    rfl
  · rw [W.below_fin, W.below_fin]
    split_ifs with hr
    · exact glue_fin_lt (lt_of_lt_of_le hr hρ) n
    · rfl

theorem glue_Fin {u a a' : Word} (hu : u.Fin) (ha : a.Fin) (ha' : a'.Fin) (η : Th) :
    (glue u a a' η).Fin := by
  refine ⟨hu.1, ((hu.2.union ha.2).union ha'.2).subset fun rn hrn => ?_⟩
  simp only [Set.mem_setOf_eq, glue] at hrn
  split_ifs at hrn
  · exact Or.inl (Or.inl hrn)
  · by_cases h1 : a.fin rn.1 rn.2 = ∅
    · rw [h1, Finset.empty_union] at hrn
      exact Or.inr hrn
    · exact Or.inl (Or.inr h1)

theorem glue_supp {u a a' : Word} (η : Th) :
    (glue u a a' η).supp ⊆ u.supp ∪ a.supp ∪ a'.supp := by
  rintro n (⟨i, rfl, hi⟩ | ⟨k, hk⟩)
  · exact Or.inl (Or.inl (Or.inl ⟨i, rfl, hi⟩))
  · simp only [glue] at hk
    split_ifs at hk
    · exact Or.inl (Or.inl (Or.inr ⟨k, hk⟩))
    · by_cases h1 : a.fin n k = ∅
      · rw [h1, Finset.empty_union] at hk
        exact Or.inr (Or.inr ⟨k, hk⟩)
      · exact Or.inl (Or.inr (Or.inr ⟨k, h1⟩))

theorem glue_onR {u a a' : Word} (hu : OnR u) (ha : OnR a) (ha' : OnR a') (η : Th) :
    OnR (glue u a a' η) := fun r n hrn => by
  simp only [glue] at hrn
  split_ifs at hrn
  · exact hu r n hrn
  · by_cases h1 : a.fin r n = ∅
    · rw [h1, Finset.empty_union] at hrn
      exact ha' r n hrn
    · exact ha r n h1

/-- Legality of a glued word: below `η` from `u`, and from `η` on the two words `a`, `a'` have
disjoint layer supports. -/
theorem glue_legal (hβα : β ≤ α) {p : Cond} (hp : p ∈ Cs α) {η : Th} (h0 : Th.zero < η)
    (hηβ : (η : WithTop Th) ≤ β) {u a a' : Word} (hu : p ∈ Sok η u) (ha : p ∈ Sok β a)
    (ha' : p ∈ Sok β a') (hua : u ≤ a.below η) (hua' : u ≤ a'.below η)
    (hdisj : ∀ ρ : Th, η ≤ ρ → (∀ r n, r.layer = ρ → a'.fin r n ⊆ a.fin r n) ∨
      (∀ r n, r.layer = ρ → a.fin r n ⊆ a'.fin r n)) :
    p ∈ Sok β (glue u a a' η) := by
  refine legal_of_dom hβα hp (glue_Fin (Sok.Fin hu) (Sok.Fin ha) (Sok.Fin ha') η)
    ((glue_supp η).trans (Set.union_subset (Set.union_subset
      ((Sok.supp hu).trans (Dlt_mono hηβ)) (Sok.supp ha)) (Sok.supp ha')))
    (glue_onR (Sok.onR hu) (Sok.onR ha) (Sok.onR ha') η) fun ρ hR hρ hne => ?_
  by_cases hρη : ρ < η
  · refine ⟨u, η, Th.coe_lt_coe.2 hρη, hu, fun r n hr => (glue_fin_lt (hr ▸ hρη) n).symm, ?_⟩
    rw [glue_below hρη.le]
  · have hρ0 : ρ ≠ Th.zero := Th.ne_zero_of_isR hR
    rcases hdisj ρ (not_lt.1 hρη) with h | h
    · refine ⟨a, β, hρ, ha, fun r n hr => ?_, W.below_mono (glue_le_left h0 hua) ρ⟩
      rw [glue_fin_ge (hr ▸ hρη), Finset.union_eq_left.2 (h r n hr)]
    · refine ⟨a', β, hρ, ha', fun r n hr => ?_, W.below_mono (glue_le_right h0 hua') ρ⟩
      rw [glue_fin_ge (hr ▸ hρη), Finset.union_eq_right.2 (h r n hr)]

/-- Cutting the word part at a layer. -/
def cutW {η : Th} (hη : (η : WithTop Th) ≤ β) (x : Pt α β) : Pt α η :=
  Pt.mk' x.val.1 (x.val.2.below η) x.mem.1 (Sok_below x.mem.2 hη)

theorem isProj_cutW (hβα : β ≤ α) {η : Th} (h0 : Th.zero < η) (hη : (η : WithTop Th) ≤ β) :
    IsProj (cutW (α := α) hη) where
  mono x y h := by
    rw [Pt.le_iff] at h ⊢
    exact ⟨h.1, W.below_mono h.2 η⟩
  lift z y hy := by
    rw [Pt.le_iff] at hy
    have hy2 : y.val.2 ≤ z.val.2.below η := hy.2
    have hz : y.val.1 ∈ Sok β z.val.2 := Sok_mono hβα hy.1 z.mem.2
    have hyu : y.val.2.below η = y.val.2 := W.below_eq_self le_rfl (Sok.supp y.mem.2)
    refine ⟨Pt.mk' y.val.1 (glue y.val.2 z.val.2 z.val.2 η) y.mem.1
      (glue_legal hβα y.mem.1 h0 hη y.mem.2 hz hz hy2 hy2
        fun _ _ => Or.inl fun _ _ _ => subset_refl _), ?_, ?_⟩
    · exact Pt.le_iff.2 ⟨hy.1, glue_le_left h0 hy2⟩
    · refine Pt.le_iff.2 ⟨CLe.refl y.mem.1, ?_⟩
      show (glue y.val.2 z.val.2 z.val.2 η).below η ≤ y.val.2
      rw [glue_below le_rfl, hyu]

end TwoStep

/-! ## The `C`-part projection and the clique formula -/

section Atoms

variable {α β : WithTop Th}

theorem isProj_fstC (hβα : β ≤ α) : IsProj (fstC (α := α) (β := β)) where
  mono _ _ h := fstC_mono h
  lift z y hy := ⟨Pt.withC hβα z y hy, Pt.withC_le hβα z y hy, le_rfl⟩

/-- The clique statement of PROOF.md (6) for the sets listed by `w` at the `R` layer `ρ`, in any
two-step preorder. -/
def clqF (ρ : Th) (w : Word) : RO (Pt α β) :=
  ⨅ (r : Node) (n : ℕ) (_ : r.layer = ρ),
    (⨅ ξ ∈ w.fin r n,
        (BForm.meets (inAAtom ρ r ξ : Set (Pt α β))).val ⊓
          (BForm.meets (filledAtom ρ.pred r.par ξ : Set (Pt α β))).val) ⊓
    (⨅ ξ ∈ w.fin r n, ⨅ ξ' ∈ w.fin r n, ⨅ (_ : ξ ≠ ξ'),
        (adjF (slotBits ρ.pred r.par ξ : Bits (Pt α β)) (slotBits ρ.pred r.par ξ')).val)

theorem cliqueRO_eq_clqF (ρ : Th) (w : Word) :
    cliqueRO spec (cliqueVal spec) ρ w = (clqF ρ w : RO (Pt ρ.succ ρ)) := rfl

theorem clqF_congr {ρ : Th} {w w' : Word} (h : ∀ r n, r.layer = ρ → w.fin r n = w'.fin r n) :
    (clqF ρ w : RO (Pt α β)) = clqF ρ w' := by
  unfold clqF
  refine iInf_congr fun r => iInf_congr fun n => iInf_congr fun hr => ?_
  rw [h r n hr]

theorem clqF_of_empty {ρ : Th} {w : Word} (h : ∀ r n, r.layer = ρ → w.fin r n = ∅) :
    (clqF ρ w : RO (Pt α β)) = ⊤ := by
  unfold clqF
  refine eq_top_iff.2 (le_iInf fun r => le_iInf fun n => le_iInf fun hr => ?_)
  rw [h r n hr]
  simp

/-- Pulling the clique formula back along a projection whose atoms correspond. -/
theorem pull_clqF {α' β' : WithTop Th} {π : Pt α β → Pt α' β'} (h : IsProj π) (ρ : Th)
    (hA : ∀ r ξ, pre π (inAAtom ρ r ξ : Set (Pt α' β')) = inAAtom ρ r ξ)
    (hF : ∀ t ξ, pre π (filledAtom ρ.pred t ξ : Set (Pt α' β')) = filledAtom ρ.pred t ξ)
    (hS : ∀ t ξ, preBits π (slotBits ρ.pred t ξ : Bits (Pt α' β')) = slotBits ρ.pred t ξ)
    (w : Word) : pull h (clqF ρ w) = (clqF ρ w : RO (Pt α β)) := by
  unfold clqF
  simp only [pull_iInf, pull_inf]
  refine iInf_congr fun r => iInf_congr fun n => iInf_congr fun _ => ?_
  congr 1
  · refine iInf_congr fun ξ => iInf_congr fun _ => ?_
    rw [← val_preF h, ← val_preF h, preF_meets, preF_meets, hA, hF]
  · refine iInf_congr fun ξ => iInf_congr fun _ => iInf_congr fun ξ' => iInf_congr fun _ =>
      iInf_congr fun _ => ?_
    rw [← val_preF h, preF_adjF, hS, hS]

/-! ### Downward closure of the atoms -/

theorem inAAtom_down {ρ : Th} (hR : ρ.IsR) (hρ : (ρ : WithTop Th) < α) (r : Node) (ξ : Om1) :
    ∀ a ∈ (inAAtom ρ r ξ : Set (Pt α β)), ∀ b ≤ a, b ∈ (inAAtom ρ r ξ : Set (Pt α β)) := by
  rintro a ⟨h1, h2, h3⟩ b hb
  obtain ⟨i1, i2, i3⟩ := Cle_R_layer hR hρ (Pt.le_iff.1 hb).1
  exact ⟨i1 h1, lt_of_lt_of_le h2 i2, by rw [i3 r h1 ξ h2]; exact h3⟩

theorem filledAtom_down {γ : Th} (hT : γ.IsT) (hγ : (γ : WithTop Th) < α) (t : Node) (ξ : Om1) :
    ∀ a ∈ (filledAtom γ t ξ : Set (Pt α β)), ∀ b ≤ a, b ∈ (filledAtom γ t ξ : Set (Pt α β)) := by
  intro a ha b hb
  obtain ⟨i1, i2, i3, -⟩ := Cle_T_layer hT hγ (Pt.le_iff.1 hb).1
  obtain ⟨j1, j2⟩ := stem_listed a.mem.1 ha
  show (b.val.1 γ).t.stem t ξ ≠ none
  rw [i3 t j1 ξ j2]
  exact ha

theorem slotBits_down {γ : Th} (hT : γ.IsT) (hγ : (γ : WithTop Th) < α) (t : Node) (ξ : Om1)
    (n : ℕ) (bb : Bool) :
    ∀ a ∈ (slotBits γ t ξ n bb : Set (Pt α β)), ∀ b ≤ a,
      b ∈ (slotBits γ t ξ n bb : Set (Pt α β)) := by
  rintro a ⟨y, hy, w, hw, haw⟩ b hb
  obtain ⟨i1, i2, i3, -⟩ := Cle_T_layer hT hγ (Pt.le_iff.1 hb).1
  obtain ⟨j1, j2⟩ := stem_listed a.mem.1 (ne_of_eq_of_ne hy (Option.some_ne_none y))
  exact ⟨y, by rw [i3 t j1 ξ j2]; exact hy, w, hw, (Pt.le_iff.1 hb).2.trans haw⟩

/-- The words of a point code filled in a stem at the `T` layer `γ` are supported below `γ`. -/
theorem stem_words_below {γ : Th} (hT : γ.IsT) {p : Cond} (hp : p ∈ Cs α)
    (hγ : (γ : WithTop Th) < α) {t : Node} {ξ : Om1} {y : PCode}
    (hy : (p γ).t.stem t ξ = some y) : ∀ w ∈ y.words, w.supp ⊆ Dlt γ := by
  intro w hw
  have hleg := hp.2.2 γ hγ
  rw [spec_legal_T hT] at hleg
  obtain ⟨-, -, hsm, hpar, hst, -⟩ := hleg
  have ht : t ∈ (spec γ).nodes := hpar (hsm.2.2.1 t ξ (by rw [hy]; exact Option.some_ne_none y)).1
  rw [spec_nodes_T hT] at ht
  obtain ⟨j, i, τ, rfl, hτ, hinc⟩ := ht
  intro n hn
  have h1 : n ∈ imageOf (Node.parent γ j i) :=
    (hst _ _ _ hy).1 (Set.mem_biUnion hw hn)
  have h2 : imageOf (Node.parent γ j i) = Set.range τ.e := by
    simp only [imageOf, typeOf, hτ]
  rw [h2] at h1
  exact hinc.2.2.1 h1

/-! ### Atoms along `resC` and `cutW` -/

theorem pre_resC_inAAtom {α' : Th} (hα : (α' : WithTop Th) ≤ α) (hβ : β ≤ (α' : WithTop Th))
    {ρ : Th} (hR : ρ.IsR) (hρ : ρ < α') (r : Node) (ξ : Om1) :
    pre (resC hα hβ) (inAAtom ρ r ξ : Set (Pt α' β)) = (inAAtom ρ r ξ : Set (Pt α β)) := by
  rw [pre_eq_preimage (inAAtom_down hR (Th.coe_lt_coe.2 hρ) r ξ)]
  ext x
  show (r ∈ ((x.val.1.restrict α') ρ).r.nodes ∧ ξ < ((x.val.1.restrict α') ρ).r.height ∧
    ((x.val.1.restrict α') ρ).r.str r ξ = true) ↔ _
  rw [Cond.restrict_lt' x.val.1 hρ]
  rfl

theorem pre_resC_filledAtom {α' : Th} (hα : (α' : WithTop Th) ≤ α) (hβ : β ≤ (α' : WithTop Th))
    {γ : Th} (hT : γ.IsT) (hγ : γ < α') (t : Node) (ξ : Om1) :
    pre (resC hα hβ) (filledAtom γ t ξ : Set (Pt α' β)) = (filledAtom γ t ξ : Set (Pt α β)) := by
  rw [pre_eq_preimage (filledAtom_down hT (Th.coe_lt_coe.2 hγ) t ξ)]
  ext x
  show ((x.val.1.restrict α') γ).t.stem t ξ ≠ none ↔ _
  rw [Cond.restrict_lt' x.val.1 hγ]
  rfl

theorem preBits_resC_slotBits {α' : Th} (hα : (α' : WithTop Th) ≤ α)
    (hβ : β ≤ (α' : WithTop Th)) {γ : Th} (hT : γ.IsT) (hγ : γ < α') (t : Node) (ξ : Om1) :
    preBits (resC hα hβ) (slotBits γ t ξ : Bits (Pt α' β)) = (slotBits γ t ξ : Bits (Pt α β)) := by
  funext n bb
  show pre _ _ = _
  rw [pre_eq_preimage (slotBits_down hT (Th.coe_lt_coe.2 hγ) t ξ n bb)]
  ext x
  show (∃ y, ((x.val.1.restrict α') γ).t.stem t ξ = some y ∧
    ∃ w, (n, bb, w) ∈ y.entries ∧ x.val.2 ≤ w) ↔ _
  rw [Cond.restrict_lt' x.val.1 hγ]
  rfl

theorem pre_cutW_inAAtom (hβα : β ≤ α) {η : Th} (h0 : Th.zero < η) (hη : (η : WithTop Th) ≤ β)
    {ρ : Th} (hR : ρ.IsR) (hρ : (ρ : WithTop Th) < α) (r : Node) (ξ : Om1) :
    pre (cutW (α := α) hη) (inAAtom ρ r ξ : Set (Pt α η)) = (inAAtom ρ r ξ : Set (Pt α β)) := by
  rw [pre_eq_preimage (inAAtom_down hR hρ r ξ)]
  rfl

theorem pre_cutW_filledAtom (hβα : β ≤ α) {η : Th} (h0 : Th.zero < η)
    (hη : (η : WithTop Th) ≤ β) {γ : Th} (hT : γ.IsT) (hγ : (γ : WithTop Th) < α) (t : Node)
    (ξ : Om1) :
    pre (cutW (α := α) hη) (filledAtom γ t ξ : Set (Pt α η)) = (filledAtom γ t ξ : Set (Pt α β)) := by
  rw [pre_eq_preimage (filledAtom_down hT hγ t ξ)]
  rfl

theorem preBits_cutW_slotBits {η : Th} (hη : (η : WithTop Th) ≤ β) {γ : Th} (hT : γ.IsT)
    (hγ : (γ : WithTop Th) < α) (hγη : γ ≤ η) (t : Node) (ξ : Om1) :
    preBits (cutW (α := α) hη) (slotBits γ t ξ : Bits (Pt α η)) =
      (slotBits γ t ξ : Bits (Pt α β)) := by
  funext n bb
  show pre _ _ = _
  rw [pre_eq_preimage (slotBits_down hT hγ t ξ n bb)]
  ext x
  constructor
  · rintro ⟨y, hy, w, hw, hxw⟩
    refine ⟨y, hy, w, hw, (W.le_below x.val.2 η).trans hxw⟩
  · rintro ⟨y, hy, w, hw, hxw⟩
    refine ⟨y, hy, w, hw, ?_⟩
    have hsupp := stem_words_below hT x.mem.1 hγ hy w ⟨n, bb, hw⟩
    show x.val.2.below η ≤ w
    rw [← W.below_eq_self (le_refl _) (hsupp.trans (Dlt_mono (Th.coe_le_coe.2 hγη)))]
    exact W.below_mono hxw η

theorem pre_word {α' β' : WithTop Th} {π : Pt α β → Pt α' β'} (hπ : ∀ x, (π x).val.2 = x.val.2)
    (w : Word) : pre π (wordAtom w : Set (Pt α' β')) = (wordAtom w : Set (Pt α β)) := by
  ext x
  constructor
  · rintro ⟨a, ha, hxa⟩
    show x.val.2 ≤ w
    rw [← hπ x]
    exact (Pt.le_iff.1 hxa).2.trans ha
  · intro hx
    exact ⟨π x, by show (π x).val.2 ≤ w; rw [hπ x]; exact hx, le_rfl⟩

end Atoms

end L2

end

end OCA
