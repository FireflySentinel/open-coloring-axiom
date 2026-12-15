import OCA.CCC.Iface
import OCA.Codes.Proj

/-!
# Words, legality and the projections between the two-step preorders (Proposition 4.2)

* Elementary facts on restricting and gluing words.
* `Sok_iff`: legality of a word is the clique statement (4) at each positive stage it uses (the
  membership of the pair in `C_{ρ+1} * S_ρ` is automatic).
* Monotonicity, cuts at a stage, domination (`legal_of_dom`), gluing (`glue_legal`).
* The two-step preorders `Pt α β = C_α * S_β`, the projections `fstC`, `resC` (restricting the
  preparation condition) and `cutW` (cutting the word), and the atoms of (4) along them.
-/

namespace OCA

noncomputable section

open Classical

namespace L2

/-! ## Conditions -/

theorem Cond.restrict_restrict' {p : Cond} {η η' : Th} (h : η' ≤ η) :
    (p.restrict η).restrict η' = p.restrict η' := by
  funext ξ
  simp only [Cond.restrict]
  by_cases h1 : ξ < η'
  · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left (lt_of_lt_of_le h1 h)]
  · rw [ite_eq_right h1, ite_eq_right h1]

theorem Cond.restrict_lt' (p : Cond) {α ξ : Th} (h : ξ < α) : p.restrict α ξ = p ξ := ite_eq_left h

theorem Cond.restrict_splice {q p : Cond} {η η' : Th} (h : η' ≤ η) :
    (Cond.splice q p η).restrict η' = q.restrict η' := by
  funext ξ
  simp only [Cond.restrict, Cond.splice]
  by_cases h1 : ξ < η'
  · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left (lt_of_lt_of_le h1 h)]
  · rw [ite_eq_right h1, ite_eq_right h1]

theorem Cle.of_le {α : WithTop Th} {p q : C α} (h : p ≤ q) : Cle α p.val q.val :=
  ⟨p.mem, q.mem, h⟩

theorem Cle.le {α : WithTop Th} {p q : C α} (h : Cle α p.val q.val) : p ≤ q := by
  obtain ⟨_, _, h⟩ := h
  exact h

theorem cle_refl {α : WithTop Th} {p : Cond} (hp : p ∈ Cs α) : Cle α p p := ⟨hp, hp, le_rfl⟩

theorem cle_trans {α : WithTop Th} {p q r : Cond} (h1 : Cle α p q) (h2 : Cle α q r) : Cle α p r := by
  obtain ⟨hp, hq, h⟩ := h1
  obtain ⟨hq', hr, h'⟩ := h2
  exact ⟨hp, hr, le_trans h h'⟩

theorem cle_mem_left {α : WithTop Th} {p q : Cond} (h : Cle α p q) : p ∈ Cs α := h.1

theorem cle_mem_right {α : WithTop Th} {p q : Cond} (h : Cle α p q) : q ∈ Cs α := h.2.1

theorem Th.coe_lt_coe' {η ξ : Th} : (η : WithTop Th) < ξ ↔ η < ξ := WithTop.coe_lt_coe

theorem Th.coe_le_coe' {η ξ : Th} : (η : WithTop Th) ≤ ξ ↔ η ≤ ξ := WithTop.coe_le_coe

/-- `ρ < β → ρ + 1 ≤ β` in `WithTop Th`. -/
theorem succ_le_of_coe_lt {ρ : Th} {β : WithTop Th} (h : (ρ : WithTop Th) < β) :
    (ρ.succ : WithTop Th) ≤ β := by
  cases β with
  | top => exact le_top
  | coe β =>
    refine Th.coe_le_coe'.2 ?_
    have h' : ρ < β := Th.coe_lt_coe'.1 h
    by_contra hne
    have := I.Th_lt_succ_iff.1 (lt_of_not_ge hne)
    exact absurd h' (not_lt.2 this)

/-! ## Nodes -/

theorem mem_Dlt_iff {β : WithTop Th} {n : Node} :
    n ∈ Dlt β ↔ (n.layer : WithTop Th) < β ∧ n ∈ (spec n.layer).nodes := by
  constructor
  · rintro ⟨η, hη, hn⟩
    rw [I.layer_of_mem_spec_nodes hn]
    exact ⟨hη, hn⟩
  · rintro ⟨h1, h2⟩
    exact ⟨n.layer, h1, h2⟩

theorem Dlt_mono {β β' : WithTop Th} (h : β ≤ β') : Dlt β ⊆ Dlt β' := fun _ ⟨η, hη, hn⟩ =>
  ⟨η, lt_of_lt_of_le hη h, hn⟩

@[simp] theorem layer_cohen (i : Dl) : (Node.cohen i).layer = Th.zero := rfl

@[simp] theorem layer_node (γ : Th) (j : Dl) (i : Om1) : (Node.node γ j i).layer = γ := rfl

/-- A node of a positive stage is not a Cohen node. -/
theorem isNode_of_mem {ξ : Th} (hξ : ¬ ξ.IsZero) {n : Node} (hn : n ∈ (spec ξ).nodes) : n.IsNode := by
  rw [I.spec_nodes_pos hξ] at hn
  obtain ⟨j, i, rfl, -⟩ := hn
  trivial

/-- The predecessors of a node of a positive stage `ξ` lie below `ξ`. -/
theorem pred_subset_Dlt {ξ : Th} (hξ : ¬ ξ.IsZero) {n : Node} (hn : n ∈ (spec ξ).nodes) :
    n.pred ⊆ Dlt (ξ : WithTop Th) := by
  rw [I.spec_nodes_pos hξ] at hn
  obtain ⟨j, i, rfl, -, h, -⟩ := hn
  exact h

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

theorem restrict_fin (w : Word) (J : Set Node) (r : Node) :
    (w.restrict J).fin r = if r ∈ J then w.fin r else ∅ := rfl

theorem below_fin (w : Word) (β : Th) (r : Node) :
    (w.below β).fin r = if r.layer < β then w.fin r else ∅ := by
  by_cases h : r.layer < β <;> simp [Word.below, restrict_fin, h]

theorem below_str (w : Word) (β : Th) (i : Dl) :
    (w.below β).str i = if Th.zero < β then w.str i else [] := by
  by_cases h : Th.zero < β <;> simp [Word.below, restrict_str, layer_cohen, h]

theorem atLayer_fin (w : Word) (β : Th) (r : Node) :
    (w.atLayer β).fin r = if r.layer = β then w.fin r else ∅ := by
  by_cases h : r.layer = β <;> simp [Word.atLayer, restrict_fin, h]

theorem atLayer_str (w : Word) (β : Th) (i : Dl) :
    (w.atLayer β).str i = if Th.zero = β then w.str i else [] := by
  by_cases h : Th.zero = β <;> simp [Word.atLayer, restrict_str, layer_cohen, h]

theorem le_iff {w v : Word} :
    w ≤ v ↔ (∀ i, v.str i <+: w.str i) ∧ ∀ r, v.fin r ⊆ w.fin r := Iff.rfl

theorem le_restrict (w : Word) (J : Set Node) : w ≤ w.restrict J := by
  refine ⟨fun i => ?_, fun r => ?_⟩
  · rw [restrict_str]
    split_ifs
    · exact List.prefix_refl _
    · exact List.nil_prefix
  · rw [restrict_fin]
    split_ifs
    · exact subset_refl _
    · exact Finset.empty_subset _

theorem restrict_mono {w v : Word} (h : w ≤ v) (J : Set Node) : w.restrict J ≤ v.restrict J := by
  refine ⟨fun i => ?_, fun r => ?_⟩
  · rw [restrict_str, restrict_str]
    split_ifs
    · exact h.1 i
    · exact List.prefix_refl _
  · rw [restrict_fin, restrict_fin]
    split_ifs
    · exact h.2 r
    · exact subset_refl _

theorem below_mono {w v : Word} (h : w ≤ v) (β : Th) : w.below β ≤ v.below β :=
  restrict_mono h _

theorem le_below (w : Word) (β : Th) : w ≤ w.below β := le_restrict w _

theorem restrict_restrict (w : Word) (J K : Set Node) :
    (w.restrict J).restrict K = w.restrict (J ∩ K) := by
  refine ext' (funext fun i => ?_) (funext fun r => ?_)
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
  refine ⟨hw.1.subset fun i hi => ?_, hw.2.subset fun r hr => ?_⟩
  · simp only [Set.mem_ofPred_eq, restrict_str] at hi ⊢
    split_ifs at hi
    · exact hi
    · exact (hi rfl).elim
  · simp only [Set.mem_ofPred_eq, restrict_fin] at hr ⊢
    split_ifs at hr
    · exact hr
    · exact (hr rfl).elim

theorem mem_supp_restrict {w : Word} {J : Set Node} {n : Node} (h : n ∈ (w.restrict J).supp) :
    n ∈ w.supp ∧ n ∈ J := by
  rcases h with ⟨i, rfl, hi⟩ | hk
  · rw [restrict_str] at hi
    split_ifs at hi with h1
    · exact ⟨Or.inl ⟨i, rfl, hi⟩, h1⟩
    · exact (hi rfl).elim
  · have hk' : (w.restrict J).fin n ≠ ∅ := hk
    rw [restrict_fin] at hk'
    split_ifs at hk' with h1
    · exact ⟨Or.inr hk', h1⟩
    · exact (hk' rfl).elim

theorem supp_restrict_subset (w : Word) (J : Set Node) : (w.restrict J).supp ⊆ w.supp :=
  fun _ hn => (mem_supp_restrict hn).1

theorem mem_supp_of_fin {w : Word} {r : Node} (h : w.fin r ≠ ∅) : r ∈ w.supp := Or.inr h

theorem empty_str (i : Dl) : Word.empty.str i = [] := rfl

theorem empty_fin (r : Node) : Word.empty.fin r = ∅ := rfl

theorem empty_Fin : Word.empty.Fin :=
  ⟨Set.finite_empty.subset fun _ (hi : Word.empty.str _ ≠ []) => hi rfl,
    Set.finite_empty.subset fun _ (h : Word.empty.fin _ ≠ ∅) => h rfl⟩

theorem empty_supp : Word.empty.supp = ∅ := by
  ext n
  constructor
  · rintro (⟨i, -, hi⟩ | hk)
    · exact hi rfl
    · exact hk rfl
  · intro h
    exact h.elim

theorem restrict_empty (J : Set Node) : Word.empty.restrict J = Word.empty := by
  refine ext' (funext fun i => ?_) (funext fun r => ?_)
  · rw [restrict_str]
    split_ifs <;> rfl
  · rw [restrict_fin]
    split_ifs <;> rfl

theorem le_empty (w : Word) : w ≤ Word.empty :=
  ⟨fun _ => List.nil_prefix, fun _ => Finset.empty_subset _⟩

/-- At a positive stage, a word is used iff some finite set at a node of that stage is nonempty. -/
theorem atLayer_ne_empty {w : Word} {ρ : Th} (hρ : ρ ≠ Th.zero) :
    w.atLayer ρ ≠ Word.empty ↔ ∃ r, r.layer = ρ ∧ w.fin r ≠ ∅ := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    refine h (ext' (funext fun i => ?_) (funext fun r => ?_))
    · rw [atLayer_str, ite_eq_right (Ne.symm hρ)]
      rfl
    · rw [atLayer_fin]
      split_ifs with hr
      · exact hne r hr
      · rfl
  · rintro ⟨r, hr, hne⟩ h
    have := congrArg (fun v : Word => v.fin r) h
    simp only [atLayer_fin, ite_eq_left hr] at this
    exact hne this

/-- A word supported below `β` is its own restriction below `β`. -/
theorem below_eq_self {w : Word} {β : WithTop Th} {η : Th} (hη : β ≤ (η : WithTop Th))
    (h : w.supp ⊆ Dlt β) : w.below η = w := by
  refine ext' (funext fun i => ?_) (funext fun r => ?_)
  · rw [below_str]
    split_ifs with h0
    · rfl
    · by_contra hne
      have hmem : Node.cohen i ∈ w.supp := Or.inl ⟨i, rfl, Ne.symm hne⟩
      have := (mem_Dlt_iff.1 (h hmem)).1
      rw [layer_cohen] at this
      exact h0 (Th.coe_lt_coe'.1 (lt_of_lt_of_le this hη))
  · rw [below_fin]
    split_ifs with h0
    · rfl
    · by_contra hne
      have hmem : r ∈ w.supp := Or.inr (Ne.symm hne)
      exact h0 (Th.coe_lt_coe'.1 (lt_of_lt_of_le (mem_Dlt_iff.1 (h hmem)).1 hη))

/-- The restriction below `η` of a word supported below `β` is supported below `η`. -/
theorem supp_below {w : Word} {β : WithTop Th} (h : w.supp ⊆ Dlt β) (η : Th) :
    (w.below η).supp ⊆ Dlt (η : WithTop Th) ⊓ Dlt β := by
  intro n hn
  obtain ⟨h1, h2⟩ := mem_supp_restrict hn
  have hD := h h1
  exact ⟨mem_Dlt_iff.2 ⟨Th.coe_lt_coe'.2 h2, (mem_Dlt_iff.1 hD).2⟩, hD⟩

end W

/-! ## Legality of words -/

theorem cliqueRO_congr {cv : Th → Word → Set (Cond × Word)} {ρ : Th} {w w' : Word}
    (h : ∀ r, r.layer = ρ → w.fin r = w'.fin r) :
    cliqueRO spec cv ρ w = cliqueRO spec cv ρ w' := by
  unfold cliqueRO
  refine iInf_congr fun r => iInf_congr fun hr => ?_
  rw [h r hr]

theorem cliqueVal_congr' {ρ : Th} {w w' : Word} (h : ∀ r, r.layer = ρ → w.fin r = w'.fin r) :
    cliqueVal spec ρ w = cliqueVal spec ρ w' := by
  rw [I.cliqueVal_spec, I.cliqueVal_spec, cliqueRO_congr h]

theorem mem_cliqueVal {ρ : Th} (hρ : ¬ ρ.IsZero) {x : Cond × Word} {w : Word} :
    x ∈ cliqueVal spec ρ w ↔ ∃ h : x ∈ PSet spec (cliqueVal spec) ρ.succ ρ,
      (⟨x, h⟩ : Pt ρ.succ ρ) ⊩ cliqueRO spec (cliqueVal spec) ρ w := by
  rw [I.cliqueVal_spec, ite_eq_right hρ]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.mem, hy⟩
  · rintro ⟨h, hx⟩
    exact ⟨⟨x, h⟩, hx, rfl⟩

/-- The clique statement of `w` at the positive stage `ρ`, forced by the prefix of `p` over the
part of `w` below `ρ`. -/
def ClqHolds (p : Cond) (ρ : Th) (w : Word) : Prop :=
  ∀ h : (p.restrict ρ.succ, w.below ρ) ∈ PSet spec (cliqueVal spec) ρ.succ ρ,
    (⟨_, h⟩ : Pt ρ.succ ρ) ⊩ cliqueRO spec (cliqueVal spec) ρ w

/-- The clause "finite sets only at nodes of positive stages". -/
def OnNode (w : Word) : Prop := ∀ r, w.fin r ≠ ∅ → r.IsNode

theorem Sok_def {β : WithTop Th} {p : Cond} {w : Word} :
    p ∈ Sok β w ↔ w.Fin ∧ w.supp ⊆ Dlt β ∧ OnNode w ∧
      ∀ ρ : Th, ¬ ρ.IsZero → (ρ : WithTop Th) < β →
      w.atLayer ρ ≠ Word.empty → (p.restrict ρ.succ, w.below ρ) ∈ cliqueVal spec ρ w := Iff.rfl

theorem OnNode.restrict {w : Word} (h : OnNode w) (J : Set Node) : OnNode (w.restrict J) :=
  fun r hrn => h r (by rw [W.restrict_fin] at hrn; split_ifs at hrn; exacts [hrn, (hrn rfl).elim])

/-- Legality is the clique statement at each positive stage used. -/
theorem Sok_iff {α β : WithTop Th} (hβ : β ≤ α) {p : Cond} (hp : p ∈ Cs α) {w : Word} :
    p ∈ Sok β w ↔ w.Fin ∧ w.supp ⊆ Dlt β ∧ OnNode w ∧ ∀ ρ : Th, ¬ ρ.IsZero →
      (ρ : WithTop Th) < β → w.atLayer ρ ≠ Word.empty → ClqHolds p ρ w := by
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
        refine ⟨I.restrict_mem_Cset hp ((succ_le_of_coe_lt hρβ).trans hβ),
          W.Fin.restrict h1 _, fun n hn => (W.supp_below h2 ρ hn).1, OnNode.restrict h0 _, ?_⟩
        intro ρ' hR' hρ' hne'
        have hρ'' : ρ' < ρ := Th.coe_lt_coe'.1 hρ'
        have hss : ρ'.succ ≤ ρ.succ := by
          have := succ_le_of_coe_lt (β := (ρ.succ : WithTop Th))
            (Th.coe_lt_coe'.2 (hρ''.trans (I.Th_lt_succ ρ)))
          exact Th.coe_le_coe'.1 this
        rw [Cond.restrict_restrict' hss, W.below_below w hρ''.le,
          cliqueVal_congr' (w' := w) (fun r hr => by rw [W.below_fin, ite_eq_left (hr ▸ hρ'')])]
        exact ih ρ' hρ'' hR' (lt_trans hρ' hρβ) (by rwa [W.atLayer_below w hρ''] at hne')
      exact (mem_cliqueVal hR).2 ⟨hmem, h3 ρ hR hρβ hne hmem⟩

theorem ne_zero_of_not_isZero {ρ : Th} (h : ¬ ρ.IsZero) : ρ ≠ Th.zero := h

/-- Domination: `w` is legal if at each positive stage it uses, its finite sets there are those of
a legal word `v` whose part below the stage is weaker. -/
theorem legal_of_dom {α β : WithTop Th} (hβ : β ≤ α) {p : Cond} (hp : p ∈ Cs α) {w : Word}
    (h1 : w.Fin) (h2 : w.supp ⊆ Dlt β) (h0 : OnNode w)
    (h3 : ∀ ρ : Th, ¬ ρ.IsZero → (ρ : WithTop Th) < β → w.atLayer ρ ≠ Word.empty →
      ∃ (v : Word) (β' : WithTop Th), (ρ : WithTop Th) < β' ∧ p ∈ Sok β' v ∧
        (∀ r, r.layer = ρ → v.fin r = w.fin r) ∧ w.below ρ ≤ v.below ρ) :
    p ∈ Sok β w := by
  refine (Sok_iff hβ hp).2 ⟨h1, h2, h0, fun ρ hR hρ hne h => ?_⟩
  obtain ⟨v, β', hρ', hv, hfin, hle⟩ := h3 ρ hR hρ hne
  have hρ0 : ρ ≠ Th.zero := hR
  have hne' : v.atLayer ρ ≠ Word.empty := by
    obtain ⟨r, hr, hrn⟩ := (W.atLayer_ne_empty hρ0).1 hne
    exact (W.atLayer_ne_empty hρ0).2 ⟨r, hr, by rw [hfin r hr]; exact hrn⟩
  obtain ⟨hv', hf⟩ := (mem_cliqueVal hR).1 (((Sok_def).1 hv).2.2.2 ρ hR hρ' hne')
  rw [cliqueRO_congr (w := w) (w' := v) (fun r hr => (hfin r hr).symm)]
  exact hf.mono ⟨le_rfl, hle⟩

/-- Legality only depends on the prefixes below the successors of the stages. -/
theorem Sok_congr {β : WithTop Th} {p p' : Cond}
    (h : ∀ ρ : Th, ¬ ρ.IsZero → (ρ : WithTop Th) < β → p.restrict ρ.succ = p'.restrict ρ.succ)
    {w : Word} (hw : p ∈ Sok β w) : p' ∈ Sok β w := by
  obtain ⟨h1, h2, h0, h3⟩ := hw
  refine ⟨h1, h2, h0, fun ρ hR hρ hne => ?_⟩
  rw [← h ρ hR hρ]
  exact h3 ρ hR hρ hne

/-- Legality is preserved by strengthening the condition. -/
theorem Sok_mono {α β : WithTop Th} (hβ : β ≤ α) {p q : Cond} (hpq : Cle α p q) {w : Word}
    (hw : q ∈ Sok β w) : p ∈ Sok β w := by
  obtain ⟨h1, h2, h0, h3⟩ := (Sok_iff hβ (cle_mem_right hpq)).1 hw
  refine (Sok_iff hβ (cle_mem_left hpq)).2 ⟨h1, h2, h0, fun ρ hR hρ hne h => ?_⟩
  have hq : (q.restrict ρ.succ, w.below ρ) ∈ PSet spec (cliqueVal spec) ρ.succ ρ :=
    ((mem_cliqueVal hR).1 (((Sok_def).1 hw).2.2.2 ρ hR hρ hne)).1
  exact (h3 ρ hR hρ hne hq).mono ⟨(I.CLe_restrict ((succ_le_of_coe_lt hρ).trans hβ) hpq).2.2,
    le_rfl⟩

theorem Sok_empty (β : WithTop Th) (p : Cond) : p ∈ Sok β Word.empty := by
  refine ⟨W.empty_Fin, by rw [W.empty_supp]; exact Set.empty_subset _,
    fun r h => (h rfl).elim, fun ρ _ _ hne => ?_⟩
  exact (hne (by unfold Word.atLayer; exact W.restrict_empty _)).elim

/-- Cutting a legal word at a stage. -/
theorem Sok_below {β : WithTop Th} {p : Cond} {w : Word} (hw : p ∈ Sok β w) {η : Th}
    (hη : (η : WithTop Th) ≤ β) : p ∈ Sok η (w.below η) := by
  obtain ⟨h1, h2, h0, h3⟩ := hw
  refine ⟨W.Fin.restrict h1 _, fun n hn => (W.supp_below h2 η hn).1, OnNode.restrict h0 _,
    fun ρ hR hρ hne => ?_⟩
  have hρ' : ρ < η := Th.coe_lt_coe'.1 hρ
  rw [W.below_below w hρ'.le,
    cliqueVal_congr' (w' := w) (fun r hr => by rw [W.below_fin, ite_eq_left (hr ▸ hρ')])]
  exact h3 ρ hR (lt_of_lt_of_le hρ hη) (by rwa [W.atLayer_below w hρ'] at hne)

/-- A legal word supported below `β` stays legal for larger `β'`. -/
theorem Sok_up {β β' : WithTop Th} (hββ' : β ≤ β') {p : Cond} {w : Word} (hw : p ∈ Sok β w) :
    p ∈ Sok β' w := by
  obtain ⟨h1, h2, h0, h3⟩ := hw
  refine ⟨h1, h2.trans (Dlt_mono hββ'), h0, fun ρ hR hρ hne => ?_⟩
  by_cases hρβ : (ρ : WithTop Th) < β
  · exact h3 ρ hR hρβ hne
  · exfalso
    obtain ⟨r, hr, hrn⟩ := (W.atLayer_ne_empty hR).1 hne
    have := (mem_Dlt_iff.1 (h2 (Or.inr hrn))).1
    rw [hr] at this
    exact hρβ this

theorem Sok.Fin {β : WithTop Th} {p : Cond} {w : Word} (h : p ∈ Sok β w) : w.Fin := h.1

theorem Sok.supp {β : WithTop Th} {p : Cond} {w : Word} (h : p ∈ Sok β w) : w.supp ⊆ Dlt β :=
  h.2.1

theorem Sok.onNode {β : WithTop Th} {p : Cond} {w : Word} (h : p ∈ Sok β w) : OnNode w := h.2.2.1

/-! ## Stagewise consequences of the order of `C_α` -/

theorem Cs.small {α : WithTop Th} {p : Cond} (hp : p ∈ Cs α) : p.Small := hp.1

/-- A nonblank place is below the height at a listed node. -/
theorem seq_listed {α : WithTop Th} {p : Cond} (hp : p ∈ Cs α) {γ : Th} {t : Node} {ξ : Om1}
    (h : (p γ).seq t ξ ≠ none) : t ∈ (p γ).listed ∧ ξ < (p γ).height :=
  ((hp.1.2 γ)).2.2.1 t ξ h

/-- At a positive stage a stronger condition keeps the listed nodes, the height, the sequences
and the colors, and copies listed in the weaker condition agree from its height on. -/
theorem Cle_pos_layer {α : WithTop Th} {γ : Th} (hγ : ¬ γ.IsZero) (hγα : (γ : WithTop Th) < α)
    {p q : Cond} (h : Cle α p q) :
    (q γ).listed ⊆ (p γ).listed ∧ (q γ).height ≤ (p γ).height ∧
      (∀ t ∈ (q γ).listed, ∀ ξ < (q γ).height, (p γ).seq t ξ = (q γ).seq t ξ) ∧
      (q γ).colors ⊆ (p γ).colors ∧
      (∀ t ∈ (q γ).listed, ∀ t' ∈ (q γ).listed, t.pred = t'.pred →
        ∀ ξ, (q γ).height ≤ ξ → (p γ).seq t ξ = (p γ).seq t' ξ) := by
  obtain ⟨hp, hq, h⟩ := h
  suffices key : ∀ a b : C α, a ≤ b → (b.val γ).listed ⊆ (a.val γ).listed ∧
      (b.val γ).height ≤ (a.val γ).height ∧
      (∀ t ∈ (b.val γ).listed, ∀ ξ < (b.val γ).height, (a.val γ).seq t ξ = (b.val γ).seq t ξ) ∧
      (b.val γ).colors ⊆ (a.val γ).colors ∧
      (∀ t ∈ (b.val γ).listed, ∀ t' ∈ (b.val γ).listed, t.pred = t'.pred →
        ∀ ξ, (b.val γ).height ≤ ξ → (a.val γ).seq t ξ = (a.val γ).seq t' ξ) from
    key ⟨p, hp⟩ ⟨q, hq⟩ h
  intro a b hab
  have hab' : Relation.ReflTransGen (fun a b : C α => Rle spec α a.val b.val) a b := hab
  clear hab
  induction hab' with
  | refl =>
    refine ⟨subset_refl _, le_rfl, fun _ _ _ _ => rfl, subset_refl _, fun t ht t' ht' _ ξ hξ => ?_⟩
    have h1 : (a.val γ).seq t ξ = none := by
      by_contra hne
      exact absurd (seq_listed a.mem hne).2 (not_lt.2 hξ)
    have h2 : (a.val γ).seq t' ξ = none := by
      by_contra hne
      exact absurd (seq_listed a.mem hne).2 (not_lt.2 hξ)
    rw [h1, h2]
  | tail _ hbc ih =>
    rename_i b c _
    have hl := hbc γ hγα
    rw [I.spec_le_pos hγ] at hl
    obtain ⟨-, h1, h2, h3, h4, h5, -⟩ := hl
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih
    refine ⟨h1.trans i1, h2.trans i2, fun t ht ξ hξ => ?_, h4.trans i4,
      fun t ht t' ht' hpred ξ hξ => ?_⟩
    · rw [i3 t (h1 ht) ξ (lt_of_lt_of_le hξ h2), h3 t ht ξ hξ]
    · by_cases hξb : ξ < (b.val γ).height
      · rw [i3 t (h1 ht) ξ hξb, i3 t' (h1 ht') ξ hξb]
        exact h5 t ht t' ht' hpred ξ hξ hξb
      · exact i5 t (h1 ht) t' (h1 ht') hpred ξ (not_lt.1 hξb)

/-- The words of a point code written at a node of the positive stage `γ` are supported below
`γ`. -/
theorem seq_words_below {α : WithTop Th} {γ : Th} (hγ : ¬ γ.IsZero) {p : Cond} (hp : p ∈ Cs α)
    (hγα : (γ : WithTop Th) < α) {t : Node} {ξ : Om1} {y : PCode}
    (hy : (p γ).seq t ξ = some y) : ∀ w ∈ y.words, w.supp ⊆ Dlt γ := by
  intro w hw
  have hleg := hp.2.2 γ hγα
  rw [I.spec_legal_pos hγ] at hleg
  obtain ⟨-, -, hlist, hseq, -⟩ := hleg
  have ht : t ∈ (spec γ).nodes :=
    hlist (seq_listed hp (by rw [hy]; exact Option.some_ne_none y)).1
  intro n hn
  exact pred_subset_Dlt hγ ht (hseq t ξ y hy (Set.mem_biUnion hw hn))

/-- A listed node of the positive stage `γ` is a node of `D(γ)`. -/
theorem listed_mem {α : WithTop Th} {γ : Th} (hγ : ¬ γ.IsZero) {p : Cond} (hp : p ∈ Cs α)
    (hγα : (γ : WithTop Th) < α) {t : Node} (ht : t ∈ (p γ).listed) : t ∈ D γ := by
  have hleg := hp.2.2 γ hγα
  rw [I.spec_legal_pos hγ] at hleg
  exact hleg.2.2.1 ht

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

theorem Pt.eq_of_val {x y : Pt α β} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  simp only at h
  subst h
  rfl

theorem forces_congr_val {x y : Pt α β} (h : x.val = y.val) {φ : RO (Pt α β)} :
    x ⊩ φ ↔ y ⊩ φ := by
  rw [Pt.eq_of_val h]

/-- `p ↦ (p, ∅)`. -/
def embC (α β : WithTop Th) (p : C α) : Pt α β := Pt.mk' p.val Word.empty p.mem (Sok_empty _ _)

theorem embC_mono {p q : C α} (h : p ≤ q) : embC α β p ≤ embC α β q := ⟨h, le_rfl⟩

theorem le_embC {x : Pt α β} {p : C α} : x ≤ embC α β p ↔ Cle α x.val.1 p.val :=
  ⟨fun h => (Pt.le_iff.1 h).1, fun h => Pt.le_iff.2 ⟨h, W.le_empty _⟩⟩

/-- The `C`-part of a pair. -/
def fstC (x : Pt α β) : C α := ⟨x.val.1, x.mem.1⟩

theorem le_embC_fstC (x : Pt α β) : x ≤ embC α β (fstC x) := le_embC.2 (cle_refl x.mem.1)

theorem fstC_mono {x y : Pt α β} (h : x ≤ y) : fstC x ≤ fstC y := h.1

/-- Replacing the `C`-part of a pair by a stronger condition. -/
def Pt.withC (hβα : β ≤ α) (x : Pt α β) (q : C α) (hq : q ≤ fstC x) : Pt α β :=
  Pt.mk' q.val x.val.2 q.mem (Sok_mono hβα (Cle.of_le hq) x.mem.2)

theorem Pt.withC_le (hβα : β ≤ α) (x : Pt α β) (q : C α) (hq : q ≤ fstC x) :
    Pt.withC hβα x q hq ≤ x := ⟨hq, le_rfl⟩

theorem Pt.withC_le_embC (hβα : β ≤ α) (x : Pt α β) (q : C α) (hq : q ≤ fstC x) :
    Pt.withC hβα x q hq ≤ embC α β q := le_embC.2 (cle_refl q.mem)

/-- Restricting the `C`-part. -/
def resC {α' : Th} (hα : (α' : WithTop Th) ≤ α) (hβ : β ≤ (α' : WithTop Th)) (x : Pt α β) :
    Pt α' β :=
  Pt.mk' (x.val.1.restrict α') x.val.2 (I.restrict_mem_Cset x.mem.1 hα)
    (Sok_congr (fun _ρ _ hρ => (Cond.restrict_restrict'
      (Th.coe_le_coe'.1 ((succ_le_of_coe_lt hρ).trans hβ))).symm) x.mem.2)

theorem isProj_resC {α' : Th} (hα : (α' : WithTop Th) ≤ α) (hβ : β ≤ (α' : WithTop Th)) :
    IsProj (resC hα hβ) where
  mono x y h := by
    rw [Pt.le_iff] at h ⊢
    exact ⟨I.CLe_restrict hα h.1, h.2⟩
  lift z y hy := by
    rw [Pt.le_iff] at hy
    obtain ⟨hs1, hs2⟩ := I.Cle_splice hα z.mem.1 hy.1
    refine ⟨Pt.mk' (Cond.splice y.val.1 z.val.1 α') y.val.2 (cle_mem_left hs1)
      (Sok_congr (fun ρ _ hρ => (Cond.restrict_splice
        (Th.coe_le_coe'.1 ((succ_le_of_coe_lt hρ).trans hβ))).symm) y.mem.2), ?_, ?_⟩
    · exact Pt.le_iff.2 ⟨hs1, hy.2⟩
    · exact Pt.le_iff.2 ⟨hs2, le_rfl⟩

/-- Gluing: `u` below `η`, the union of `a` and `a'` from `η` on (strings from `u`). -/
def glue (u a a' : Word) (η : Th) : Word :=
  ⟨u.str, fun r => if r.layer < η then u.fin r else a.fin r ∪ a'.fin r⟩

theorem glue_fin_lt {u a a' : Word} {η : Th} {r : Node} (h : r.layer < η) :
    (glue u a a' η).fin r = u.fin r := ite_eq_left h

theorem glue_fin_ge {u a a' : Word} {η : Th} {r : Node} (h : ¬ r.layer < η) :
    (glue u a a' η).fin r = a.fin r ∪ a'.fin r := ite_eq_right h

theorem glue_le_left {u a a' : Word} {η : Th} (h0 : Th.zero < η) (hu : u ≤ a.below η) :
    glue u a a' η ≤ a := by
  refine ⟨fun i => ?_, fun r => ?_⟩
  · have := hu.1 i
    rwa [W.below_str, ite_eq_left h0] at this
  · by_cases hr : r.layer < η
    · rw [glue_fin_lt hr]
      have := hu.2 r
      rwa [W.below_fin, ite_eq_left hr] at this
    · rw [glue_fin_ge hr]
      exact Finset.subset_union_left

theorem glue_le_right {u a a' : Word} {η : Th} (h0 : Th.zero < η) (hu : u ≤ a'.below η) :
    glue u a a' η ≤ a' := by
  refine ⟨fun i => ?_, fun r => ?_⟩
  · have := hu.1 i
    rwa [W.below_str, ite_eq_left h0] at this
  · by_cases hr : r.layer < η
    · rw [glue_fin_lt hr]
      have := hu.2 r
      rwa [W.below_fin, ite_eq_left hr] at this
    · rw [glue_fin_ge hr]
      exact Finset.subset_union_right

theorem glue_below {u a a' : Word} {η ρ : Th} (hρ : ρ ≤ η) :
    (glue u a a' η).below ρ = u.below ρ := by
  refine W.ext' (funext fun i => ?_) (funext fun r => ?_)
  · rw [W.below_str, W.below_str]
    rfl
  · rw [W.below_fin, W.below_fin]
    split_ifs with hr
    · exact glue_fin_lt (lt_of_lt_of_le hr hρ)
    · rfl

theorem glue_Fin {u a a' : Word} (hu : u.Fin) (ha : a.Fin) (ha' : a'.Fin) (η : Th) :
    (glue u a a' η).Fin := by
  refine ⟨hu.1, ((hu.2.union ha.2).union ha'.2).subset fun r hr => ?_⟩
  simp only [Set.mem_ofPred_eq, glue] at hr
  split_ifs at hr
  · exact Or.inl (Or.inl hr)
  · by_cases h1 : a.fin r = ∅
    · rw [h1, Finset.empty_union] at hr
      exact Or.inr hr
    · exact Or.inl (Or.inr h1)

theorem glue_supp {u a a' : Word} (η : Th) :
    (glue u a a' η).supp ⊆ u.supp ∪ a.supp ∪ a'.supp := by
  rintro n (⟨i, rfl, hi⟩ | hk)
  · exact Or.inl (Or.inl (Or.inl ⟨i, rfl, hi⟩))
  · have hk' : (glue u a a' η).fin n ≠ ∅ := hk
    simp only [glue] at hk'
    split_ifs at hk'
    · exact Or.inl (Or.inl (Or.inr hk'))
    · by_cases h1 : a.fin n = ∅
      · rw [h1, Finset.empty_union] at hk'
        exact Or.inr (Or.inr hk')
      · exact Or.inl (Or.inr (Or.inr h1))

theorem glue_onNode {u a a' : Word} (hu : OnNode u) (ha : OnNode a) (ha' : OnNode a') (η : Th) :
    OnNode (glue u a a' η) := fun r hrn => by
  simp only [glue] at hrn
  split_ifs at hrn
  · exact hu r hrn
  · by_cases h1 : a.fin r = ∅
    · rw [h1, Finset.empty_union] at hrn
      exact ha' r hrn
    · exact ha r h1

/-- Legality of a glued word: below `η` from `u`, and from `η` on the two words `a`, `a'` have
disjoint stage supports. -/
theorem glue_legal (hβα : β ≤ α) {p : Cond} (hp : p ∈ Cs α) {η : Th} (h0 : Th.zero < η)
    (hηβ : (η : WithTop Th) ≤ β) {u a a' : Word} (hu : p ∈ Sok η u) (ha : p ∈ Sok β a)
    (ha' : p ∈ Sok β a') (hua : u ≤ a.below η) (hua' : u ≤ a'.below η)
    (hdisj : ∀ ρ : Th, η ≤ ρ → (∀ r, r.layer = ρ → a'.fin r ⊆ a.fin r) ∨
      (∀ r, r.layer = ρ → a.fin r ⊆ a'.fin r)) :
    p ∈ Sok β (glue u a a' η) := by
  refine legal_of_dom hβα hp (glue_Fin (Sok.Fin hu) (Sok.Fin ha) (Sok.Fin ha') η)
    ((glue_supp η).trans (Set.union_subset (Set.union_subset
      ((Sok.supp hu).trans (Dlt_mono hηβ)) (Sok.supp ha)) (Sok.supp ha')))
    (glue_onNode (Sok.onNode hu) (Sok.onNode ha) (Sok.onNode ha') η) fun ρ hR hρ hne => ?_
  by_cases hρη : ρ < η
  · refine ⟨u, η, Th.coe_lt_coe'.2 hρη, hu, fun r hr => (glue_fin_lt (hr ▸ hρη)).symm, ?_⟩
    rw [glue_below hρη.le]
  · rcases hdisj ρ (not_lt.1 hρη) with h | h
    · refine ⟨a, β, hρ, ha, fun r hr => ?_, W.below_mono (glue_le_left h0 hua) ρ⟩
      rw [glue_fin_ge (hr ▸ hρη), Finset.union_eq_left.2 (h r hr)]
    · refine ⟨a', β, hρ, ha', fun r hr => ?_, W.below_mono (glue_le_right h0 hua') ρ⟩
      rw [glue_fin_ge (hr ▸ hρη), Finset.union_eq_right.2 (h r hr)]

/-- Cutting the word part at a stage. -/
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
        fun _ _ => Or.inl fun _ _ => subset_refl _), ?_, ?_⟩
    · exact Pt.le_iff.2 ⟨hy.1, glue_le_left h0 hy2⟩
    · refine Pt.le_iff.2 ⟨cle_refl y.mem.1, ?_⟩
      show (glue y.val.2 z.val.2 z.val.2 η).below η ≤ y.val.2
      rw [glue_below le_rfl, hyu]

end TwoStep

/-! ## The `C`-part projection and the clique formula -/

section Atoms

variable {α β : WithTop Th}

theorem isProj_fstC (hβα : β ≤ α) : IsProj (fstC (α := α) (β := β)) where
  mono _ _ h := fstC_mono h
  lift z y hy := ⟨Pt.withC hβα z y hy, Pt.withC_le hβα z y hy, le_rfl⟩

/-- The clique statement (4) for the sets written by `w` at the positive stage `ρ`, in any
two-step preorder. -/
def clqF (ρ : Th) (w : Word) : RO (Pt α β) :=
  ⨅ (r : Node) (_ : r.layer = ρ),
    (⨅ ξ ∈ w.fin r, (BForm.meets (filledAtom ρ r ξ : Set (Pt α β))).val) ⊓
    (⨅ ξ ∈ w.fin r, ⨅ ξ' ∈ w.fin r, ⨅ (_ : ξ ≠ ξ'),
        (adjF (slotBits ρ r ξ : Bits (Pt α β)) (slotBits ρ r ξ')).val)

theorem cliqueRO_eq_clqF (ρ : Th) (w : Word) :
    cliqueRO spec (cliqueVal spec) ρ w = (clqF ρ w : RO (Pt ρ.succ ρ)) := rfl

theorem clqF_congr {ρ : Th} {w w' : Word} (h : ∀ r, r.layer = ρ → w.fin r = w'.fin r) :
    (clqF ρ w : RO (Pt α β)) = clqF ρ w' := by
  unfold clqF
  refine iInf_congr fun r => iInf_congr fun hr => ?_
  rw [h r hr]

theorem clqF_of_empty {ρ : Th} {w : Word} (h : ∀ r, r.layer = ρ → w.fin r = ∅) :
    (clqF ρ w : RO (Pt α β)) = ⊤ := by
  unfold clqF
  refine eq_top_iff.2 (le_iInf fun r => le_iInf fun hr => ?_)
  rw [h r hr]
  simp

/-- Pulling the clique formula back along a projection whose atoms correspond. -/
theorem pull_clqF {α' β' : WithTop Th} {π : Pt α β → Pt α' β'} (h : IsProj π) (ρ : Th)
    (hF : ∀ t ξ, pre π (filledAtom ρ t ξ : Set (Pt α' β')) = filledAtom ρ t ξ)
    (hS : ∀ t ξ, preBits π (slotBits ρ t ξ : Bits (Pt α' β')) = slotBits ρ t ξ)
    (w : Word) : pull h (clqF ρ w) = (clqF ρ w : RO (Pt α β)) := by
  unfold clqF
  simp only [pull_iInf, pull_inf]
  refine iInf_congr fun r => iInf_congr fun _ => ?_
  congr 1
  · refine iInf_congr fun ξ => iInf_congr fun _ => ?_
    rw [← val_preF h, preF_meets, hF]
  · refine iInf_congr fun ξ => iInf_congr fun _ => iInf_congr fun ξ' => iInf_congr fun _ =>
      iInf_congr fun _ => ?_
    rw [← val_preF h, preF_adjF, hS, hS]

theorem clqF_mem {ρ : Th} {w : Word} {z : Pt α β} (h : z ⊩ clqF ρ w) {r : Node}
    (hr : r.layer = ρ) {ξ : Om1} (hξ : ξ ∈ w.fin r) :
    z ⊩ (BForm.meets (filledAtom ρ r ξ : Set (Pt α β))).val :=
  forces_iInf.1 (forces_iInf.1 (forces_inf.1 (forces_iInf.1 (forces_iInf.1 h r) hr)).1 ξ) hξ

theorem clqF_adj {ρ : Th} {w : Word} {z : Pt α β} (h : z ⊩ clqF ρ w) {r : Node}
    (hr : r.layer = ρ) {ξ ξ' : Om1} (hξ : ξ ∈ w.fin r) (hξ' : ξ' ∈ w.fin r) (hne : ξ ≠ ξ') :
    z ⊩ (adjF (slotBits ρ r ξ : Bits (Pt α β)) (slotBits ρ r ξ')).val :=
  forces_iInf.1 (forces_iInf.1 (forces_iInf.1 (forces_iInf.1 (forces_iInf.1
    (forces_inf.1 (forces_iInf.1 (forces_iInf.1 h r) hr)).2 ξ) hξ) ξ') hξ') hne

theorem clqF_intro {ρ : Th} {w : Word} {z : Pt α β}
    (h1 : ∀ r, r.layer = ρ → ∀ ξ ∈ w.fin r,
      z ⊩ (BForm.meets (filledAtom ρ r ξ : Set (Pt α β))).val)
    (h2 : ∀ r, r.layer = ρ → ∀ ξ ∈ w.fin r, ∀ ξ' ∈ w.fin r, ξ ≠ ξ' →
      z ⊩ (adjF (slotBits ρ r ξ : Bits (Pt α β)) (slotBits ρ r ξ')).val) :
    z ⊩ clqF ρ w :=
  forces_iInf.2 fun r => forces_iInf.2 fun hr => forces_inf.2
    ⟨forces_iInf.2 fun ξ => forces_iInf.2 fun hξ => h1 r hr ξ hξ,
      forces_iInf.2 fun ξ => forces_iInf.2 fun hξ => forces_iInf.2 fun ξ' =>
        forces_iInf.2 fun hξ' => forces_iInf.2 fun hne => h2 r hr ξ hξ ξ' hξ' hne⟩

/-! ### Atoms along `resC` and `cutW` -/

theorem pre_resC_filledAtom {α' : Th} (hα : (α' : WithTop Th) ≤ α) (hβ : β ≤ (α' : WithTop Th))
    {γ : Th} (hγα : γ < α') (t : Node) (ξ : Om1) :
    pre (resC hα hβ) (filledAtom γ t ξ : Set (Pt α' β)) = (filledAtom γ t ξ : Set (Pt α β)) := by
  rw [pre_eq_preimage (Layers.filledAtom_down (γ := γ) t ξ)]
  ext x
  show ((x.val.1.restrict α') γ).seq t ξ ≠ none ↔ _
  rw [Cond.restrict_lt' x.val.1 hγα]
  rfl

theorem preBits_resC_slotBits {α' : Th} (hα : (α' : WithTop Th) ≤ α)
    (hβ : β ≤ (α' : WithTop Th)) {γ : Th} (hγα : γ < α') (t : Node) (ξ : Om1) :
    preBits (resC hα hβ) (slotBits γ t ξ : Bits (Pt α' β)) = (slotBits γ t ξ : Bits (Pt α β)) := by
  funext n bb
  show pre _ _ = _
  rw [pre_eq_preimage (Layers.slotBits_down (κ := γ) t ξ n bb)]
  ext x
  show (∃ y, ((x.val.1.restrict α') γ).seq t ξ = some y ∧
    ∃ w, (n, bb, w) ∈ y.entries ∧ x.val.2 ≤ w) ↔ _
  rw [Cond.restrict_lt' x.val.1 hγα]
  rfl

theorem pre_cutW_filledAtom {η : Th} (hη : (η : WithTop Th) ≤ β) {γ : Th} (t : Node) (ξ : Om1) :
    pre (cutW (α := α) hη) (filledAtom γ t ξ : Set (Pt α η)) = (filledAtom γ t ξ : Set (Pt α β)) := by
  rw [pre_eq_preimage (Layers.filledAtom_down (γ := γ) t ξ)]
  rfl

theorem preBits_cutW_slotBits {η : Th} (hη : (η : WithTop Th) ≤ β) {γ : Th} (hγ : ¬ γ.IsZero)
    (hγα : (γ : WithTop Th) < α) (hγη : γ ≤ η) (t : Node) (ξ : Om1) :
    preBits (cutW (α := α) hη) (slotBits γ t ξ : Bits (Pt α η)) =
      (slotBits γ t ξ : Bits (Pt α β)) := by
  funext n bb
  show pre _ _ = _
  rw [pre_eq_preimage (Layers.slotBits_down (κ := γ) t ξ n bb)]
  ext x
  constructor
  · rintro ⟨y, hy, w, hw, hxw⟩
    exact ⟨y, hy, w, hw, (W.le_below x.val.2 η).trans hxw⟩
  · rintro ⟨y, hy, w, hw, hxw⟩
    refine ⟨y, hy, w, hw, ?_⟩
    have hsupp := seq_words_below hγ x.mem.1 hγα hy w ⟨n, bb, hw⟩
    show x.val.2.below η ≤ w
    rw [← W.below_eq_self (le_refl _) (hsupp.trans (Dlt_mono (Th.coe_le_coe'.2 hγη)))]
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
