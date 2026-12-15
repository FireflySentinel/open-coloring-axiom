import OCA.Construction.Unfold
import OCA.Construction.API
import OCA.Codes.Eval

/-!
# The order of `C_α` (PROOF.md §2.3, §2.5)

* restriction `p ↦ p.restrict β` maps `C_α` to `C_β` and preserves the order;
* the defining relation `Rle` of the order of `C_α` is reflexive and transitive (PROOF.md §2.3
  「序有传递性」), hence the order of `CT spec α` is `Rle`;
* splicing (「强者可以换掉前缀而保留其后数据」) and the initial segments `C_β` are complete
  suborders of `C_α` (§2.5);
* the layerwise union of a descending `ω`-sequence is its greatest lower bound, so every `C_α`
  is countably closed (§2.5);
* properties of word legality `inS`.
-/

namespace OCA

open Classical

set_option linter.unusedSectionVars false

noncomputable section

/-! ## Raw conditions -/

namespace Cond

variable {p q : Cond} {α β η ξ : Th}

/-- Below `α` the restriction is the condition. -/
theorem restrict_of_lt (p : Cond) (h : ξ < α) : p.restrict α ξ = p ξ := ite_eq_left h

/-- From `α` on the restriction is empty. -/
theorem restrict_of_not_lt (p : Cond) (h : ¬ ξ < α) : p.restrict α ξ = LDatum.empty :=
  ite_eq_right h

/-- Below `α` the spliced condition is the new prefix. -/
theorem splice_of_lt (q p : Cond) (h : ξ < α) : q.splice p α ξ = q ξ := ite_eq_left h

/-- From `α` on the spliced condition is the old condition. -/
theorem splice_of_not_lt (q p : Cond) (h : ¬ ξ < α) : q.splice p α ξ = p ξ := ite_eq_right h

/-- Restricting to `α` and then to `β ≤ α` is restricting to `β`. -/
theorem restrict_restrict_of_le (p : Cond) (h : β ≤ α) :
    (p.restrict α).restrict β = p.restrict β := by
  funext ξ
  by_cases h1 : ξ < β
  · rw [restrict_of_lt _ h1, restrict_of_lt _ h1, restrict_of_lt _ (lt_of_lt_of_le h1 h)]
  · rw [restrict_of_not_lt _ h1, restrict_of_not_lt _ h1]

/-- Restricting to `α` and then to `β ≥ α` is restricting to `α`. -/
theorem restrict_restrict_of_ge (p : Cond) (h : α ≤ β) :
    (p.restrict α).restrict β = p.restrict α := by
  funext ξ
  by_cases h1 : ξ < α
  · rw [restrict_of_lt _ (lt_of_lt_of_le h1 h), restrict_of_lt _ h1]
  · rw [restrict_of_not_lt p h1]
    by_cases h2 : ξ < β
    · rw [restrict_of_lt _ h2, restrict_of_not_lt p h1]
    · rw [restrict_of_not_lt _ h2]

/-- Below the splicing point a spliced condition is the new prefix. -/
theorem restrict_splice_of_le (q p : Cond) (h : η ≤ β) :
    (q.splice p β).restrict η = q.restrict η := by
  funext ξ
  by_cases h1 : ξ < η
  · rw [restrict_of_lt _ h1, restrict_of_lt _ h1, splice_of_lt _ _ (lt_of_lt_of_le h1 h)]
  · rw [restrict_of_not_lt _ h1, restrict_of_not_lt _ h1]

/-- Above the splicing point the prefix of a spliced condition is spliced. -/
theorem restrict_splice_of_ge (q p : Cond) (h : β ≤ η) :
    (q.splice p β).restrict η = q.splice (p.restrict η) β := by
  funext ξ
  by_cases h1 : ξ < β
  · rw [restrict_of_lt _ (lt_of_lt_of_le h1 h), splice_of_lt _ _ h1, splice_of_lt _ _ h1]
  · rw [splice_of_not_lt _ _ h1]
    by_cases h2 : ξ < η
    · rw [restrict_of_lt _ h2, restrict_of_lt _ h2, splice_of_not_lt _ _ h1]
    · rw [restrict_of_not_lt _ h2, restrict_of_not_lt _ h2]

/-- Splicing in the own prefix gives the condition back. -/
theorem splice_restrict_self (p : Cond) (β : Th) : (p.restrict β).splice p β = p := by
  funext ξ
  by_cases h1 : ξ < β
  · rw [splice_of_lt _ _ h1, restrict_of_lt _ h1]
  · rw [splice_of_not_lt _ _ h1]

/-- A condition supported below `β` is its own restriction to `β`. -/
theorem restrict_eq_self (h : ∀ ξ, ¬ ξ < β → p ξ = LDatum.empty) : p.restrict β = p := by
  funext ξ
  by_cases h1 : ξ < β
  · exact restrict_of_lt p h1
  · rw [restrict_of_not_lt p h1, h ξ h1]

end Cond

/-- The empty `T` datum is countably determined. -/
theorem TData.empty_small : TData.empty.Small :=
  ⟨Set.countable_empty, Set.countable_empty, fun _ _ h => absurd rfl h, fun _ _ _ h => (by cases h),
    fun s hs => absurd hs (Set.notMem_empty s)⟩

/-- The empty `R` datum is countably determined. -/
theorem RData.empty_small : RData.empty.Small :=
  ⟨Set.countable_empty, fun _ _ h => absurd h Bool.false_ne_true⟩

/-- The empty datum is countably determined. -/
theorem LDatum.empty_small : LDatum.empty.t.Small ∧ LDatum.empty.r.Small :=
  ⟨TData.empty_small, RData.empty_small⟩

namespace Cond

variable {p q : Cond} {β : Th}

/-- Restrictions of countably determined conditions are countably determined. -/
theorem small_restrict (hp : p.Small) (β : Th) : (p.restrict β).Small := by
  refine ⟨hp.1.mono fun ξ hξ => ?_, fun ξ => ?_⟩
  · have hξ' : p.restrict β ξ ≠ LDatum.empty := hξ
    show p ξ ≠ LDatum.empty
    by_cases h : ξ < β
    · rwa [restrict_of_lt p h] at hξ'
    · exact absurd (restrict_of_not_lt p h) hξ'
  · by_cases h : ξ < β
    · rw [restrict_of_lt p h]
      exact hp.2 ξ
    · rw [restrict_of_not_lt p h]
      exact LDatum.empty_small

/-- Splicing countably determined conditions gives a countably determined condition. -/
theorem small_splice (hq : q.Small) (hp : p.Small) (β : Th) : (q.splice p β).Small := by
  refine ⟨(hq.1.union hp.1).mono fun ξ hξ => ?_, fun ξ => ?_⟩
  · have hξ' : q.splice p β ξ ≠ LDatum.empty := hξ
    by_cases h : ξ < β
    · rw [splice_of_lt q p h] at hξ'
      exact Or.inl hξ'
    · rw [splice_of_not_lt q p h] at hξ'
      exact Or.inr hξ'
  · by_cases h : ξ < β
    · rw [splice_of_lt q p h]
      exact hq.2 ξ
    · rw [splice_of_not_lt q p h]
      exact hp.2 ξ

end Cond

/-! ## Words -/

namespace Word

/-- The empty word is the largest word (PROOF.md §2.1). -/
theorem le_empty (w : Word) : w ≤ Word.empty :=
  ⟨fun _ => List.nil_prefix, fun _ _ => Finset.empty_subset _⟩

/-- Restricting the empty word gives the empty word. -/
theorem restrict_empty (J : Set Node) : Word.empty.restrict J = Word.empty := by
  simp only [restrict, empty, ite_self]

/-- The empty word has finite support. -/
theorem empty_fin : Word.empty.Fin :=
  ⟨Set.finite_empty.subset fun _ h => h rfl, Set.finite_empty.subset fun _ h => h rfl⟩

/-- The empty word uses no node. -/
theorem supp_empty : Word.empty.supp = ∅ := by
  ext n
  constructor
  · rintro (⟨i, -, hi⟩ | ⟨k, hk⟩)
    · exact hi rfl
    · exact hk rfl
  · intro h
    exact absurd h (Set.notMem_empty n)

/-- Restrictions of words with finite support have finite support. -/
theorem fin_restrict {w : Word} (hw : w.Fin) (J : Set Node) : (w.restrict J).Fin := by
  refine ⟨hw.1.subset fun i hi => ?_, hw.2.subset fun rn hrn => ?_⟩
  · have hi' : (if Node.cohen i ∈ J then w.str i else []) ≠ [] := hi
    split_ifs at hi' with hJ
    · exact hi'
    · exact absurd rfl hi'
  · have hrn' : (if rn.1 ∈ J then w.fin rn.1 rn.2 else ∅) ≠ ∅ := hrn
    split_ifs at hrn' with hJ
    · exact hrn'
    · exact absurd rfl hrn'

/-- A restriction only uses nodes of the word in the restricting set. -/
theorem supp_restrict_subset (w : Word) (J : Set Node) : (w.restrict J).supp ⊆ w.supp ∩ J := by
  rintro n (⟨i, rfl, hi⟩ | ⟨k, hk⟩)
  · have hi' : (if Node.cohen i ∈ J then w.str i else []) ≠ [] := hi
    split_ifs at hi' with hJ
    · exact ⟨Or.inl ⟨i, rfl, hi'⟩, hJ⟩
    · exact absurd rfl hi'
  · have hk' : (if n ∈ J then w.fin n k else ∅) ≠ ∅ := hk
    split_ifs at hk' with hJ
    · exact ⟨Or.inr ⟨k, hk'⟩, hJ⟩
    · exact absurd rfl hk'

/-- A word restricted to a set it does not use is empty. -/
theorem restrict_eq_empty {w : Word} {J : Set Node} (h : ∀ n ∈ w.supp, n ∉ J) :
    w.restrict J = Word.empty := by
  have hs : ∀ i, (if Node.cohen i ∈ J then w.str i else []) = [] := fun i => by
    split_ifs with hJ
    · by_contra hne
      exact h _ (Or.inl ⟨i, rfl, hne⟩) hJ
    · rfl
  have hf : ∀ r k, (if r ∈ J then w.fin r k else ∅) = ∅ := fun r k => by
    split_ifs with hJ
    · by_contra hne
      exact h _ (Or.inr ⟨k, hne⟩) hJ
    · rfl
  simp only [restrict, empty, hs, hf]

/-- A nonempty restriction uses a node of the restricting set. -/
theorem exists_mem_supp_of_restrict_ne {w : Word} {J : Set Node} (h : w.restrict J ≠ Word.empty) :
    ∃ n ∈ w.supp, n ∈ J := by
  by_contra hc
  exact h (restrict_eq_empty fun n hn hJ => hc ⟨n, hn, hJ⟩)

/-- Restricting twice is restricting to the intersection. -/
theorem restrict_restrict (w : Word) (J K : Set Node) :
    (w.restrict J).restrict K = w.restrict (J ∩ K) := by
  simp only [restrict, Set.mem_inter_iff]
  congr 1
  · funext i
    by_cases h1 : Node.cohen i ∈ J <;> by_cases h2 : Node.cohen i ∈ K <;> simp [h1, h2]
  · funext r n
    by_cases h1 : r ∈ J <;> by_cases h2 : r ∈ K <;> simp [h1, h2]

/-- A restriction only depends on the restricting set on the nodes used by the word. -/
theorem restrict_congr {w : Word} {J K : Set Node} (h : ∀ n ∈ w.supp, n ∈ J ↔ n ∈ K) :
    w.restrict J = w.restrict K := by
  simp only [restrict]
  congr 1
  · funext i
    by_cases hi : w.str i = []
    · simp [hi]
    · rw [h _ (Or.inl ⟨i, rfl, hi⟩)]
  · funext r n
    by_cases hr : w.fin r n = ∅
    · simp [hr]
    · rw [h _ (Or.inr ⟨n, hr⟩)]

end Word

/-! ## `C_α` for an arbitrary history -/

section General

variable {H : Th → LayerSpec} {p q r : Cond}

/-- The conditions of `C_α` (PROOF.md §2.5): countably determined, empty from `α` on, and each layer legal as forced by its prefix. -/
theorem mem_Cset_iff {α : WithTop Th} :
    p ∈ Cset H α ↔ p.Small ∧ (∀ η : Th, ¬ (η : WithTop Th) < α → p η = LDatum.empty) ∧
      ∀ η : Th, (η : WithTop Th) < α → p.restrict η ∈ (H η).legal (p η) := Iff.rfl

/-- Conditions of `C_α` are countably determined. -/
theorem Cset.small {α : WithTop Th} (hp : p ∈ Cset H α) : p.Small := hp.1

/-- Conditions of `C_α` are empty from `α` on. -/
theorem Cset.eq_empty {α : WithTop Th} (hp : p ∈ Cset H α) {η : Th}
    (hη : ¬ (η : WithTop Th) < α) : p η = LDatum.empty := hp.2.1 η hη

/-- In a condition of `C_α` each layer below `α` is legal as forced by its prefix. -/
theorem Cset.legal {α : WithTop Th} (hp : p ∈ Cset H α) {η : Th} (hη : (η : WithTop Th) < α) :
    p.restrict η ∈ (H η).legal (p η) := hp.2.2 η hη

/-- A condition of `C_β` is its own restriction to `β`, and to every later layer. -/
theorem restrict_eq_self_of_mem {β : WithTop Th} {ζ : Th} (hp : p ∈ Cset H β)
    (h : β ≤ (ζ : WithTop Th)) : p.restrict ζ = p :=
  Cond.restrict_eq_self fun ξ hξ =>
    hp.2.1 ξ fun h' => hξ (Th.coe_lt_coe.1 (lt_of_lt_of_le h' h))

/-- PROOF.md §2.5: restriction maps `C_α` into `C_β`. -/
theorem restrict_mem_Cset {α : WithTop Th} {β : Th} (hp : p ∈ Cset H α)
    (hβ : (β : WithTop Th) ≤ α) : p.restrict β ∈ Cset H β := by
  refine ⟨Cond.small_restrict hp.1 β, fun η hη => Cond.restrict_of_not_lt p
    (fun h => hη (Th.coe_lt_coe.2 h)), fun η hη => ?_⟩
  have hηβ : η < β := Th.coe_lt_coe.1 hη
  rw [Cond.restrict_restrict_of_le p hηβ.le, Cond.restrict_of_lt p hηβ]
  exact hp.2.2 η (lt_of_lt_of_le hη hβ)

/-- Restriction preserves the defining relation of the order. -/
theorem Rle_restrict {α : WithTop Th} {β : Th} (hβ : (β : WithTop Th) ≤ α) (h : Rle H α p q) :
    Rle H β (p.restrict β) (q.restrict β) := by
  intro η hη
  have hηβ : η < β := Th.coe_lt_coe.1 hη
  rw [Cond.restrict_restrict_of_le p hηβ.le, Cond.restrict_of_lt p hηβ,
    Cond.restrict_of_lt q hηβ]
  exact h η (lt_of_lt_of_le hη hβ)

/-- Restriction `C_α → C_β`. -/
def CT.res {α : WithTop Th} {β : Th} (hβ : (β : WithTop Th) ≤ α) (p : CT H α) : CT H β :=
  ⟨p.val.restrict β, restrict_mem_Cset p.mem hβ⟩

@[simp] theorem CT.res_val {α : WithTop Th} {β : Th} (hβ : (β : WithTop Th) ≤ α) (p : CT H α) :
    (CT.res hβ p).val = p.val.restrict β := rfl

/-- PROOF.md §2.5: restriction is monotone. -/
theorem CT.res_mono {α : WithTop Th} {β : Th} (hβ : (β : WithTop Th) ≤ α) {a b : CT H α}
    (h : a ≤ b) : CT.res hβ a ≤ CT.res hβ b := by
  rw [CT.le_def] at h ⊢
  exact Relation.ReflTransGen.lift (CT.res hβ) (fun a b hab => Rle_restrict hβ hab) _ _ h

/-- One step of `Rle` is a strengthening in `C_α`. -/
theorem CLe_of_Rle {α : WithTop Th} (hp : p ∈ Cset H α) (hq : q ∈ Cset H α) (h : Rle H α p q) :
    CLe H α p q :=
  ⟨hp, hq, Relation.ReflTransGen.single h⟩

/-- The stronger condition lies in `C_α`. -/
theorem CLe.mem_left {α : WithTop Th} (h : CLe H α p q) : p ∈ Cset H α := h.1

/-- The weaker condition lies in `C_α`. -/
theorem CLe.mem_right {α : WithTop Th} (h : CLe H α p q) : q ∈ Cset H α := h.2.1

/-- Reflexivity of the order of `C_α` on raw conditions. -/
theorem CLe.refl {α : WithTop Th} (hp : p ∈ Cset H α) : CLe H α p p := ⟨hp, hp, le_rfl⟩

/-- Transitivity of the order of `C_α` on raw conditions. -/
theorem CLe.trans {α : WithTop Th} (h1 : CLe H α p q) (h2 : CLe H α q r) : CLe H α p r :=
  ⟨h1.1, h2.2.1, le_trans h1.2.2 h2.2.2⟩

/-- Restriction preserves the order (PROOF.md §2.5). -/
theorem CLe.restrict {α : WithTop Th} {β : Th} (hβ : (β : WithTop Th) ≤ α) (h : CLe H α p q) :
    CLe H β (p.restrict β) (q.restrict β) :=
  ⟨restrict_mem_Cset h.1 hβ, restrict_mem_Cset h.2.1 hβ,
    CT.res_mono hβ (a := ⟨p, h.1⟩) (b := ⟨q, h.2.1⟩) h.2.2⟩

/-! ### Word legality -/

/-- The empty word is legal for every clique valuation. -/
theorem mem_inSWith_empty {cv : Th → Word → Set (Cond × Word)} {β : WithTop Th} (p : Cond) :
    p ∈ inSWith H cv β Word.empty :=
  ⟨Word.empty_fin, by rw [Word.supp_empty]; exact Set.empty_subset _, fun _ _ h => absurd rfl h,
    fun _ _ _ h => absurd (Word.restrict_empty _) h⟩

/-- The empty word is legal. -/
theorem mem_inS_empty {β : WithTop Th} (p : Cond) : p ∈ inS H β Word.empty := mem_inSWith_empty p

/-- `(p, ∅)` is a pair of `P_γ = C_γ * S_γ` for every `p ∈ C_γ`. -/
theorem pair_one_mem {γ : Th} (hp : p ∈ Cset H γ) :
    (p, Word.empty) ∈ PSet H (cliqueVal H) γ γ :=
  ⟨hp, mem_inS_empty p⟩

/-- A pair forcing a clique statement at `ρ` is a pair of `C_{ρ+1} * S_ρ`. -/
theorem mem_PSet_of_mem_cliqueVal {ρ : Th} (hR : ρ.IsR) {x : Cond × Word} {w : Word}
    (h : x ∈ cliqueVal H ρ w) : x ∈ PSet H (cliqueVal H) (ρ.succ : WithTop Th) ρ := by
  rw [cliqueVal_eq, ite_eq_left hR] at h
  obtain ⟨X, -, rfl⟩ := h
  exact X.mem

/-- The clique statement is downward closed in the condition. -/
theorem cliqueVal_mono {ρ : Th} (hR : ρ.IsR) {w s : Word}
    (hqp : CLe H (ρ.succ : WithTop Th) q p) (hqs : q ∈ inS H ρ s)
    (hp : (p, s) ∈ cliqueVal H ρ w) : (q, s) ∈ cliqueVal H ρ w := by
  rw [cliqueVal_eq, ite_eq_left hR] at hp ⊢
  obtain ⟨⟨⟨p', s'⟩, hmem⟩, hX, hXv⟩ := hp
  simp only [Prod.mk.injEq] at hXv
  obtain ⟨rfl, rfl⟩ := hXv
  obtain ⟨hq, _, hle⟩ := hqp
  exact ⟨⟨(q, s'), hq, hqs⟩, (cliqueRO H (cliqueVal H) ρ w).isRegular.down hX ⟨hle, le_rfl⟩, rfl⟩

/-- Monotonicity of word legality in the condition, given it at the `R` layers below `β`. -/
theorem inS_mono_of {β α : WithTop Th} (hβα : β ≤ α)
    (IH : ∀ ρ : Th, (ρ : WithTop Th) < β → ∀ (s : Word) (p q : Cond),
      CLe H (ρ.succ : WithTop Th) q p → p ∈ inS H ρ s → q ∈ inS H ρ s)
    {w : Word} (hqp : CLe H α q p) (hp : p ∈ inS H β w) : q ∈ inS H β w := by
  obtain ⟨hfin, hsupp, hRn, hR⟩ := hp
  refine ⟨hfin, hsupp, hRn, fun ρ hρR hρ hw => ?_⟩
  have h1 := hR ρ hρR hρ hw
  have hle : (ρ.succ : WithTop Th) ≤ α := le_trans (Th.succ_le_of_coe_lt hρ) hβα
  have hqp' := hqp.restrict hle
  have hpin : p.restrict ρ.succ ∈ inS H ρ (w.below ρ) := (mem_PSet_of_mem_cliqueVal hρR h1).2
  exact cliqueVal_mono hρR hqp' (IH ρ hρ _ _ _ hqp' hpin) h1

/-- Monotonicity of word legality in the condition at the layers `ρ`. -/
theorem inS_mono_th : ∀ ρ : Th, ∀ (s : Word) (p q : Cond) (α : WithTop Th),
    (ρ : WithTop Th) ≤ α → CLe H α q p → p ∈ inS H ρ s → q ∈ inS H ρ s := by
  intro ρ
  induction ρ using WellFoundedLT.induction with
  | ind ρ ih =>
    intro s p q α hρα hqp hp
    exact inS_mono_of hρα (fun ρ' hρ' s' p' q' h h' =>
      ih ρ' (Th.coe_lt_coe.1 hρ') s' p' q' _ (Th.coe_le_coe.2 (Th.lt_succ ρ').le) h h') hqp hp

/-- `p ⊩ w ∈ S_β` is preserved by strengthening `p`. -/
theorem inS_mono {β α : WithTop Th} (hβα : β ≤ α) {w : Word} (hqp : CLe H α q p)
    (hp : p ∈ inS H β w) : q ∈ inS H β w :=
  inS_mono_of hβα (fun ρ _ s p q h h' =>
    inS_mono_th ρ s p q _ (Th.coe_le_coe.2 (Th.lt_succ ρ).le) h h') hqp hp

/-! ### `p ⊩_C (1_S ⊩ φ)` -/

/-- `p ⊩_{C_γ} (1_{S_γ} ⊩ φ)` is `(p, ∅) ⊩ φ`. -/
theorem mem_forcedOne_iff {γ : Th} {φ : RO (PG H γ)} (hp : p ∈ Cset H γ) :
    p ∈ forcedOne H γ φ ↔ (⟨(p, Word.empty), pair_one_mem hp⟩ : PG H γ) ⊩ φ :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨_, h⟩⟩

/-- A condition forcing `1_S ⊩ φ` lies in `C_γ`. -/
theorem forcedOne_mem_Cset {γ : Th} {φ : RO (PG H γ)} (hp : p ∈ forcedOne H γ φ) :
    p ∈ Cset H γ := hp.1.1

/-- `p ⊩_C (1_S ⊩ φ)` is preserved by strengthening `p`. -/
theorem forcedOne_mono {γ : Th} {φ : RO (PG H γ)} (hqp : CLe H γ q p)
    (hp : p ∈ forcedOne H γ φ) : q ∈ forcedOne H γ φ := by
  obtain ⟨hq, _, hle⟩ := hqp
  obtain ⟨_, hφ⟩ := hp
  exact ⟨pair_one_mem hq, hφ.mono ⟨hle, le_rfl⟩⟩

/-- `p ⊩_C (1_S ⊩ φ)` is monotone in `φ`. -/
theorem forcedOne_le {γ : Th} {φ ψ : RO (PG H γ)} (h : φ ≤ ψ) (hp : p ∈ forcedOne H γ φ) :
    p ∈ forcedOne H γ ψ :=
  ⟨hp.1, hp.2.of_le h⟩

/-- `p ⊩_C (1_S ⊩ φ ∧ ψ)` iff `p` forces both. -/
theorem mem_forcedOne_inf {γ : Th} {φ ψ : RO (PG H γ)} :
    p ∈ forcedOne H γ (φ ⊓ ψ) ↔ p ∈ forcedOne H γ φ ∧ p ∈ forcedOne H γ ψ :=
  ⟨fun ⟨h, hφ⟩ => ⟨⟨h, (forces_inf.1 hφ).1⟩, ⟨h, (forces_inf.1 hφ).2⟩⟩,
    fun ⟨⟨h, hφ⟩, ⟨_, hψ⟩⟩ => ⟨h, forces_inf.2 ⟨hφ, hψ⟩⟩⟩

/-- `p ⊩_C (1_S ⊩ ⋀ φ_i)` iff `p` forces each. -/
theorem mem_forcedOne_iInf {γ : Th} {ι : Sort*} {φ : ι → RO (PG H γ)} (hp : p ∈ Cset H γ) :
    p ∈ forcedOne H γ (⨅ i, φ i) ↔ ∀ i, p ∈ forcedOne H γ (φ i) := by
  simp only [mem_forcedOne_iff hp, forces_iInf]

/-- `{p | p ⊩_C (1_S ⊩ φ)}` is regular: density below `p` suffices. -/
theorem forcedOne_of_dense {γ : Th} {φ : RO (PG H γ)} (hp : p ∈ Cset H γ)
    (h : ∀ q, CLe H γ q p → ∃ r, CLe H γ r q ∧ r ∈ forcedOne H γ φ) :
    p ∈ forcedOne H γ φ := by
  refine ⟨pair_one_mem hp, forces_of_dense fun X hX => ?_⟩
  obtain ⟨hXC, -⟩ := hX
  obtain ⟨r, ⟨hr', hq', hrq'⟩, hr⟩ := h X.val.1 ⟨X.mem.1, hp, hXC⟩
  have hrs : r ∈ inS H γ X.val.2 := inS_mono le_rfl ⟨hr', X.mem.1, hrq'⟩ X.mem.2
  refine ⟨⟨(r, X.val.2), hr', hrs⟩, ⟨hrq', le_rfl⟩, ?_⟩
  obtain ⟨_, hφ⟩ := hr
  exact hφ.mono ⟨le_rfl, Word.le_empty _⟩

/-- Forcing `forcedOneRO` is the pointwise statement. -/
theorem forces_forcedOneRO {γ : Th} {φ : RO (PG H γ)} (a : CT H γ) :
    a ⊩ forcedOneRO H γ φ ↔ a.val ∈ forcedOne H γ φ := by
  constructor
  · intro h
    refine forcedOne_of_dense a.mem fun q hq => ?_
    obtain ⟨hq1, _, hqp⟩ := hq
    obtain ⟨r, hrq, t, ht, hrt⟩ := RO.mem_reg.1 h ⟨q, hq1⟩ hqp
    exact ⟨r.val, ⟨r.mem, hq1, hrq⟩, forcedOne_mono ⟨r.mem, t.mem, hrt⟩ ht⟩
  · intro h
    exact RO.subset_reg h

end General

/-! ## Facts about codes used for the transitivity of `T` layers

Two statements about the Boolean values of codes: substituting old slots into a side item (rule 1)
and composing two sections (rule 2).  Both use that the old slots avoid all the sets (1) of the side
item, so that the section is independent (PROOF.md §1, §2.3「第二条中截面确为颜色，由第一条应用于
(1) 得到」). -/

section CodeFacts

variable {P : Type} [Preorder P] {W : Type} (atom : W → Set P)

/-- The tuple `Y` on `e` avoids every set (1) of `F` on `d`: `⋀_{σ,τ crossing} [Y_e ∉ D_{e,σ,τ}(F)]`. -/
noncomputable def dopAvoidRO (F : ColorCode W) (d e : Finset ℕ) (Y : ℕ → PtCode W) : RO P :=
  ⨅ (σ : FStem (d \ e)) (τ : FStem (d \ e)) (_ : Crossing (d \ e) σ.toStem τ.toStem),
    (memF atom (.dop F e σ.toStem τ.toStem) (fun i => (Y i).bits atom)).valᶜ

/-- `[x|m = ρ]` only reads `x` on the coordinates `d`. -/
theorem tupleStemF_congr {x x' : ℕ → Bits P} {d : Finset ℕ} (h : ∀ i ∈ d, x i = x' i) (m : ℕ)
    (ρ : LevelStem d m) : tupleStemF x d m ρ = tupleStemF x' d m ρ := by
  unfold tupleStemF
  congr 1
  funext ik
  rw [h ik.1 ik.1.2]

/-- `[x ∈ F]` only reads `x` on the coordinates of `F`. -/
theorem memF_congr {F : ColorCode W} {x x' : ℕ → Bits P} (h : ∀ i ∈ F.dim, x i = x' i) :
    memF atom F x = memF atom F x' := by
  simp only [memF, tupleStemF_congr h]

/-- A formal section only reads its points on the substituted coordinates. -/
theorem meetsF_sec_congr {F : ColorCode W} {e : Finset ℕ} {y y' : ℕ → PtCode W}
    (h : ∀ i ∈ e, y i = y' i) (σ : Stem) :
    meetsF atom (.sec F e y) σ = meetsF atom (.sec F e y') σ := by
  have h' : ∀ i ∈ e, (fun i => (y i).bits atom) i = (fun i => (y' i).bits atom) i :=
    fun i hi => by simp only [h i hi]
  simp only [meetsF, tupleStemF_congr h']

/-- `[F' = F[y]]` only reads `y` on the substituted coordinates. -/
theorem eqColorF_sec_congr {F F' : ColorCode W} {e : Finset ℕ} {y y' : ℕ → PtCode W}
    (h : ∀ i ∈ e, y i = y' i) :
    eqColorF atom F' (.sec F e y) = eqColorF atom F' (.sec F e y') := by
  simp only [eqColorF, meetsF_sec_congr atom h]

/-- Rule 1 through an intermediate side item: if `F' = F[Y_e]` (with `Y_e` avoiding the sets (1)
of `F`, so that the section is a color) and `X_{d∖e} ∉ F'`, where `X` agrees with `Y` on `e`, then
`X ∉ F`. -/
theorem sec_mem_le (F F' : ColorCode W) (d e : Finset ℕ) (Y : ℕ → PtCode W) (X : ℕ → Bits P)
    (hd : F.dim = d) (hd' : F'.dim = d \ e) (hX : ∀ i ∈ e, X i = (Y i).bits atom) :
    (eqColorF atom F' (.sec F e Y)).val ⊓ (memF atom F' X).valᶜ ⊓ dopAvoidRO atom F d e Y ≤
      (memF atom F X).valᶜ := by
  subst hd
  rw [dopAvoidRO, ← val_avoidDopF, ← BForm.val_not, ← BForm.val_not, ← BForm.val_and,
    ← BForm.val_and]
  refine BForm.val_le_of_holds fun G _ _ _ h => ?_
  simp only [BForm.holds_and, BForm.holds_not] at h ⊢
  obtain ⟨⟨hE, hM'⟩, hA⟩ := h
  intro hM
  apply hM'
  have hsec := eval_sec_of_avoid (genWords atom G) ((holds_avoidDopF_bits atom F e Y).1 hA)
  rw [holds_eqColorF_of_dim_eq atom (hd'.trans (ColorCode.dim_sec F e Y).symm)] at hE
  rw [holds_memF] at hM ⊢
  rw [hE, hsec]
  have key : merge e (evalTuple (genWords atom G) Y) (readTuple X G) = readTuple X G := by
    funext i
    by_cases hi : i ∈ e
    · rw [merge_apply_of_mem hi]
      simp only [readTuple, hX i hi, readBits_bits, evalTuple]
    · rw [merge_apply_of_notMem hi]
  simp only [Sec, Set.mem_ofPred_eq]
  rw [key]
  exact hM

/-- Rule 2 through an intermediate side item: sections compose,
`F'[Y'_{e₂}] = (F[Y_{e₁}])[Y'_{e₂}] = F[Y''_{e₁ ∪ e₂}]`, when `Y_{e₁}` avoids the sets (1) of `F`. -/
theorem sec_sec_le (F F' F'' : ColorCode W) (d e e1 e2 : Finset ℕ) (Y Y' Y'' : ℕ → PtCode W)
    (hd : F.dim = d) (hd' : F'.dim = d \ e1) (hd'' : F''.dim = d \ e) (he : e1 ∪ e2 = e)
    (hY1 : ∀ i ∈ e1, Y'' i = Y i) (hY2 : ∀ i ∈ e2, Y'' i = Y' i) :
    (eqColorF atom F' (.sec F e1 Y)).val ⊓ (eqColorF atom F'' (.sec F' e2 Y')).val ⊓
        dopAvoidRO atom F d e1 Y ≤
      (eqColorF atom F'' (.sec F e Y'')).val := by
  subst hd
  rw [dopAvoidRO, ← val_avoidDopF, ← BForm.val_and, ← BForm.val_and]
  refine BForm.val_le_of_holds fun G _ _ _ h => ?_
  simp only [BForm.holds_and] at h
  obtain ⟨⟨hE1, hE2⟩, hA⟩ := h
  have hdd : F'.dim \ e2 = F.dim \ e := by
    rw [hd', ← he]
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hsec := eval_sec_of_avoid (genWords atom G) ((holds_avoidDopF_bits atom F e1 Y).1 hA)
  rw [holds_eqColorF_of_dim_eq atom (hd'.trans (ColorCode.dim_sec F e1 Y).symm)] at hE1
  rw [holds_eqColorF_of_dim_eq atom
    (hd''.trans (hdd.symm.trans (ColorCode.dim_sec F' e2 Y').symm))] at hE2
  rw [holds_eqColorF_of_dim_eq atom (hd''.trans (ColorCode.dim_sec F e Y'').symm), hE2,
    ColorCode.eval_sec, ColorCode.eval_sec, hE1, hsec, hdd]
  have key : ∀ z, merge e1 (evalTuple (genWords atom G) Y)
      (merge e2 (evalTuple (genWords atom G) Y') z) = merge e (evalTuple (genWords atom G) Y'') z := by
    intro z
    funext i
    by_cases h1 : i ∈ e1
    · rw [merge_apply_of_mem h1, merge_apply_of_mem (he ▸ Finset.mem_union_left _ h1)]
      simp only [evalTuple, hY1 i h1]
    · rw [merge_apply_of_notMem h1]
      by_cases h2 : i ∈ e2
      · rw [merge_apply_of_mem h2, merge_apply_of_mem (he ▸ Finset.mem_union_right _ h2)]
        simp only [evalTuple, hY2 i h2]
      · have h3 : i ∉ e := fun h => by
          rw [← he, Finset.mem_union] at h
          tauto
        rw [merge_apply_of_notMem h2, merge_apply_of_notMem h3]
  congr 1
  ext z
  simp only [Sec, Set.mem_ofPred_eq]
  rw [key z]

end CodeFacts

/-! ## The `T` layers: transitivity -/

section TTrans

variable {H : Th → LayerSpec} {γ : Th}

/-- Forcing a bounded supremum with a side condition, pointwise. -/
theorem forces_biSup_prop {P : Type*} [Preorder P] {ι : Type*} {S : Set ι} {Q : ι → Prop}
    {φ : ι → RO P} {p : P} :
    p ⊩ (⨆ i ∈ S, ⨆ (_ : Q i), φ i) ↔ ∀ q ≤ p, ∃ r ≤ q, ∃ i ∈ S, Q i ∧ r ⊩ φ i := by
  rw [forces_biSup]
  constructor
  · intro h q hq
    obtain ⟨r, hr, i, hi, hri⟩ := h q hq
    rw [forces_iSup] at hri
    obtain ⟨r', hr', hQ, hr'φ⟩ := hri r le_rfl
    exact ⟨r', hr'.trans hr, i, hi, hQ, hr'φ⟩
  · intro h q hq
    obtain ⟨r, hr, i, hi, hQ, hrφ⟩ := h q hq
    exact ⟨r, hr, i, hi, hrφ.of_le (le_iSup (fun _ : Q i => φ i) hQ)⟩

/-- The rules of §2.3 in pointwise form. -/
theorem forces_tRules_iff {x' x : TData} (a : CT H γ) :
    a ⊩ tRules H γ x' x ↔ ∀ s ∈ x.side,
      (∀ ξs, NewSlots x' x s.d s.par ξs → a.val ∈ forcedOne H γ
        (memF wordAtom s.F (fun i => codeBits (tupleCodes x' s.par ξs i))).valᶜ) ∧
      (∀ e : Finset ℕ, e.Nonempty → e ⊂ s.d → ∀ ξs, NewSlots x' x e s.par ξs →
        a ⊩ ⨆ s' ∈ x'.side, ⨆ (_ : s'.d = s.d \ e ∧ ∀ i ∈ s.d \ e, s'.par i = s.par i),
          forcedOneRO H γ (eqColorF wordAtom s'.F (.sec s.F e (tupleCodes x' s.par ξs))).val) := by
  simp only [tRules, forces_iInf, forces_inf, forces_forcedOneRO]

/-- At old slots the stronger `T` datum has the same codes. -/
theorem tupleCodes_eq {c b : TData} (hst : ∀ t ∈ b.parents, ∀ ξ < b.height, c.stem t ξ = b.stem t ξ)
    {par : ℕ → Node} {ξs : ℕ → Om1} {i : ℕ} (hp : par i ∈ b.parents) (hξ : ξs i < b.height) :
    tupleCodes c par ξs i = tupleCodes b par ξs i := by
  unfold tupleCodes
  rw [hst _ hp _ hξ]

/-- Splitting a finite set by a predicate. -/
theorem filter_union_filter_not' (e : Finset ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    e.filter Q ∪ e.filter (fun i => ¬ Q i) = e := by
  ext i
  simp only [Finset.mem_union, Finset.mem_filter]
  by_cases hQ : Q i <;> simp [hQ]

/-- Removing both parts of a split is removing the whole set. -/
theorem sdiff_filter_split (d e : Finset ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    (d \ e.filter Q) \ e.filter (fun i => ¬ Q i) = d \ e := by
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_filter]
  by_cases hie : i ∈ e <;> by_cases hQ : Q i <;> simp [hie, hQ]

/-- PROOF.md §2.3「序有传递性」: the strengthening relation of a `T` layer is transitive.  The new
slots of the composed extension are split by the intermediate height; the earlier ones left their
sections in the intermediate side set, and the later extension applies both rules to these
sections. -/
theorem tLe_trans {D : Set Node} {x'' x' x : LDatum} {p : Cond}
    (hx : p ∈ tLegal H γ D x) (hx' : p ∈ tLegal H γ D x') (hx'' : p ∈ tLegal H γ D x'')
    (h1 : p ∈ tLe H γ x'' x') (h2 : p ∈ tLe H γ x' x) : p ∈ tLe H γ x'' x := by
  obtain ⟨hp, a1, a2, a3, a4, a5⟩ := h1
  obtain ⟨hp2, b1, b2, b3, b4, b5⟩ := h2
  refine ⟨hp, b1.trans a1, b2.trans a2, fun t ht ξ hξ => ?_, b4.trans a4, ?_⟩
  · rw [a3 t (b1 ht) ξ (lt_of_lt_of_le hξ b2), b3 t ht ξ hξ]
  rw [forces_tRules_iff] at a5 b5 ⊢
  have hsx := hx.2.2.2.2.2
  have hsx' := hx'.2.2.2.2.2
  have hsx'' := hx''.2.2.2.2.2
  intro s hs
  obtain ⟨_, hpar, hdim, _, hdop⟩ := hsx s hs
  have hcode : ∀ (ξs : ℕ → Om1), ∀ i ∈ s.d, ξs i < x'.t.height →
      tupleCodes x''.t s.par ξs i = tupleCodes x'.t s.par ξs i :=
    fun ξs i _ hξ => tupleCodes_eq a3 (b1 (hpar i)) hξ
  have hdopAvoid : ∀ (e1 : Finset ℕ) (ξs : ℕ → Om1), e1.Nonempty → e1 ⊂ s.d →
      NewSlots x'.t x.t e1 s.par ξs →
      p ∈ forcedOne H γ (dopAvoidRO wordAtom s.F s.d e1 (tupleCodes x'.t s.par ξs)) := by
    intro e1 ξs he1 he1d hN1
    rw [dopAvoidRO, mem_forcedOne_iInf hp]
    intro σ
    rw [mem_forcedOne_iInf hp]
    intro τ
    rw [mem_forcedOne_iInf hp]
    intro hστ
    exact (b5 _ (hdop e1 he1 he1d σ τ hστ)).1 ξs hN1
  -- the slots of `e` that are old in `x'` are new over `x`
  have hNold : ∀ (e : Finset ℕ) (ξs : ℕ → Om1), e ⊆ s.d → NewSlots x''.t x.t e s.par ξs →
      NewSlots x'.t x.t (e.filter fun i => ξs i < x'.t.height) s.par ξs := by
    intro e ξs hed hN
    refine ⟨fun i hi => ?_, fun i hi i' hi' hii' =>
      hN.2 i (Finset.filter_subset _ _ hi) i' (Finset.filter_subset _ _ hi') hii'⟩
    obtain ⟨hie, hlt⟩ := Finset.mem_filter.1 hi
    refine ⟨(hN.1 i hie).1, hlt, ?_⟩
    rw [← a3 _ (b1 (hpar i)) _ hlt]
    exact (hN.1 i hie).2.2
  -- the slots that are new in `x''` over `x'`, listed through an intermediate item `s'`
  have hNnew : ∀ (e : Finset ℕ) (ξs : ℕ → Om1) (par' : ℕ → Node), NewSlots x''.t x.t e s.par ξs →
      (∀ i ∈ e.filter (fun i => ¬ ξs i < x'.t.height), par' i = s.par i) →
      NewSlots x''.t x'.t (e.filter fun i => ¬ ξs i < x'.t.height) par' ξs := by
    intro e ξs par' hN hpar'
    refine ⟨fun i hi => ?_, fun i hi i' hi' hii' => ?_⟩
    · obtain ⟨hie, hge⟩ := Finset.mem_filter.1 hi
      rw [hpar' i hi]
      exact ⟨not_lt.1 hge, (hN.1 i hie).2.1, (hN.1 i hie).2.2⟩
    · rw [hpar' i hi, hpar' i' hi']
      exact hN.2 i (Finset.filter_subset _ _ hi) i' (Finset.filter_subset _ _ hi') hii'
  refine ⟨fun ξs hN => ?_, fun e he hed ξs hN => ?_⟩
  · -- rule 1
    set e1 := s.d.filter (fun i => ξs i < x'.t.height) with he1_def
    set e2 := s.d.filter (fun i => ¬ ξs i < x'.t.height) with he2_def
    by_cases hA : e1 = ∅
    · have hfe : e2 = s.d := by
        rw [← filter_union_filter_not' s.d (fun i => ξs i < x'.t.height), ← he1_def, ← he2_def,
          hA, Finset.empty_union]
      have hN' := hNnew s.d ξs s.par hN (fun _ _ => rfl)
      rw [← he2_def, hfe] at hN'
      exact (a5 s (b4 hs)).1 ξs hN'
    by_cases hB : e2 = ∅
    · have hfe : e1 = s.d := by
        rw [← filter_union_filter_not' s.d (fun i => ξs i < x'.t.height), ← he1_def, ← he2_def,
          hB, Finset.union_empty]
      have hN' := hNold s.d ξs subset_rfl hN
      rw [← he1_def, hfe] at hN'
      have hlt : ∀ i ∈ s.d, ξs i < x'.t.height := fun i hi => by
        rw [← hfe] at hi
        exact (Finset.mem_filter.1 hi).2
      have hm : memF (P := PG H γ) wordAtom s.F (fun i => codeBits (tupleCodes x'.t s.par ξs i)) =
          memF wordAtom s.F (fun i => codeBits (tupleCodes x''.t s.par ξs i)) :=
        memF_congr wordAtom fun i hi => by
          rw [hdim] at hi
          simp only [hcode ξs i hi (hlt i hi)]
      have := (b5 s hs).1 ξs hN'
      rwa [hm] at this
    have he1ne : e1.Nonempty := Finset.nonempty_iff_ne_empty.2 hA
    have he1d : e1 ⊂ s.d := by
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hB
      exact ⟨i, (Finset.mem_filter.1 hi).1, fun h => (Finset.mem_filter.1 hi).2
        (Finset.mem_filter.1 h).2⟩
    have hN1 : NewSlots x'.t x.t e1 s.par ξs := hNold s.d ξs subset_rfl hN
    have hR2 := (b5 s hs).2 e1 he1ne he1d ξs hN1
    have hD := hdopAvoid e1 ξs he1ne he1d hN1
    refine forcedOne_of_dense hp fun q hq => ?_
    obtain ⟨r, hrq, s', hs', ⟨hs'd, hs'par⟩, hr⟩ := forces_biSup_prop.1 hR2 ⟨q, hq.1⟩ hq.2.2
    have hrp : CLe H γ r.val p := ⟨r.mem, hp, le_trans hrq hq.2.2⟩
    have hE := (forces_forcedOneRO r).1 hr
    have hsub : s.d \ e1 = e2 := by
      ext i
      simp only [Finset.mem_sdiff, he1_def, he2_def, Finset.mem_filter]
      tauto
    have hN2 : NewSlots x''.t x'.t s'.d s'.par ξs := by
      have := hNnew s.d ξs s'.par hN (fun i hi => hs'par i (hsub ▸ hi))
      rwa [← he2_def, ← hsub, ← hs'd] at this
    have hM := forcedOne_mono hrp ((a5 s' (hs')).1 ξs hN2)
    have hD' := forcedOne_mono hrp hD
    refine ⟨r.val, ⟨r.mem, hq.1, hrq⟩, ?_⟩
    have hdim' : s'.F.dim = s.d \ e1 := ((hsx' s' hs').2.2.1).trans hs'd
    have hm : memF (P := PG H γ) wordAtom s'.F (fun i => codeBits (tupleCodes x''.t s'.par ξs i)) =
        memF wordAtom s'.F (fun i => codeBits (tupleCodes x''.t s.par ξs i)) :=
      memF_congr wordAtom fun i hi => by
        rw [hdim'] at hi
        simp only [tupleCodes, hs'par i hi]
    rw [hm] at hM
    refine forcedOne_le (sec_mem_le wordAtom s.F s'.F s.d e1 (tupleCodes x'.t s.par ξs) _ hdim hdim'
      fun i hi => ?_) (mem_forcedOne_inf.2 ⟨mem_forcedOne_inf.2 ⟨hE, hM⟩, hD'⟩)
    obtain ⟨hid, hlt⟩ := Finset.mem_filter.1 hi
    simp only [codeBits, hcode ξs i hid hlt]
  · -- rule 2
    have hed' : e ⊆ s.d := hed.1
    set e1 := e.filter (fun i => ξs i < x'.t.height) with he1_def
    set e2 := e.filter (fun i => ¬ ξs i < x'.t.height) with he2_def
    have he12 : e1 ∪ e2 = e := filter_union_filter_not' e _
    by_cases hA : e1 = ∅
    · have hfe : e2 = e := by rw [← he12, hA, Finset.empty_union]
      have hN' := hNnew e ξs s.par hN (fun _ _ => rfl)
      rw [← he2_def, hfe] at hN'
      exact (a5 s (b4 hs)).2 e he hed ξs hN'
    by_cases hB : e2 = ∅
    · have hfe : e1 = e := by rw [← he12, hB, Finset.union_empty]
      have hN' := hNold e ξs hed' hN
      rw [← he1_def, hfe] at hN'
      have hlt : ∀ i ∈ e, ξs i < x'.t.height := fun i hi => by
        rw [← hfe] at hi
        exact (Finset.mem_filter.1 hi).2
      have h := (b5 s hs).2 e he hed ξs hN'
      rw [forces_biSup_prop] at h ⊢
      intro q hq
      obtain ⟨r, hr, s', hs', hc, hφ⟩ := h q hq
      refine ⟨r, hr, s', a4 hs', hc, ?_⟩
      rwa [eqColorF_sec_congr wordAtom (y' := tupleCodes x''.t s.par ξs)
        (fun i hi => (hcode ξs i (hed' hi) (hlt i hi)).symm)] at hφ
    have he1ne : e1.Nonempty := Finset.nonempty_iff_ne_empty.2 hA
    have he2ne : e2.Nonempty := Finset.nonempty_iff_ne_empty.2 hB
    have he1e : e1 ⊆ e := Finset.filter_subset _ _
    have he2e : e2 ⊆ e := Finset.filter_subset _ _
    have he1d : e1 ⊂ s.d := Finset.ssubset_of_subset_of_ssubset he1e hed
    have hN1 : NewSlots x'.t x.t e1 s.par ξs := hNold e ξs hed' hN
    have hR2 := (b5 s hs).2 e1 he1ne he1d ξs hN1
    have hD := hdopAvoid e1 ξs he1ne he1d hN1
    rw [forces_biSup_prop]
    intro q hq
    obtain ⟨r, hrq, s', hs', ⟨hs'd, hs'par⟩, hr⟩ := forces_biSup_prop.1 hR2 q hq
    have he2s' : e2 ⊂ s'.d := by
      rw [hs'd, Finset.ssubset_iff_of_subset]
      · obtain ⟨i, hid, hie⟩ := Finset.exists_of_ssubset hed
        exact ⟨i, Finset.mem_sdiff.2 ⟨hid, fun h => hie (he1e h)⟩, fun h => hie (he2e h)⟩
      · intro i hi
        refine Finset.mem_sdiff.2 ⟨hed' (he2e hi), fun h => ?_⟩
        exact (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 h).2
    have hpar2 : ∀ i ∈ e2, s'.par i = s.par i := fun i hi =>
      hs'par i (by rw [← hs'd]; exact he2s'.1 hi)
    have hN2 : NewSlots x''.t x'.t e2 s'.par ξs := hNnew e ξs s'.par hN hpar2
    have hR2' := ((a5 s' hs').2 e2 he2ne he2s' ξs hN2).mono (le_trans hrq hq)
    obtain ⟨r', hr'r, s'', hs'', ⟨hs''d, hs''par⟩, hr'⟩ := forces_biSup_prop.1 hR2' r le_rfl
    have hs''d' : s''.d = s.d \ e := by
      rw [hs''d, hs'd, he1_def, he2_def, sdiff_filter_split]
    refine ⟨r', hr'r.trans hrq, s'', hs'', ⟨hs''d', fun i hi => ?_⟩, ?_⟩
    · have hi' : i ∈ s'.d \ e2 := hs''d ▸ (hs''d'.symm ▸ hi)
      rw [hs''par i hi', hs'par i (hs'd ▸ (Finset.mem_sdiff.1 hi').1)]
    have hr'p : CLe H γ r'.val p := ⟨r'.mem, hp, le_trans hr'r (le_trans hrq hq)⟩
    rw [forces_forcedOneRO]
    have hE1 := forcedOne_mono ⟨r'.mem, r.mem, hr'r⟩ ((forces_forcedOneRO r).1 hr)
    have hE2 := (forces_forcedOneRO r').1 hr'
    have hD' := forcedOne_mono hr'p hD
    have hdim' : s'.F.dim = s.d \ e1 := ((hsx' s' hs').2.2.1).trans hs'd
    have hdim'' : s''.F.dim = s.d \ e := ((hsx'' s'' hs'').2.2.1).trans hs''d'
    refine forcedOne_le (sec_sec_le wordAtom s.F s'.F s''.F s.d e e1 e2 (tupleCodes x'.t s.par ξs)
      (tupleCodes x''.t s'.par ξs) (tupleCodes x''.t s.par ξs) hdim hdim' hdim'' he12
      (fun i hi => ?_) (fun i hi => ?_))
      (mem_forcedOne_inf.2 ⟨mem_forcedOne_inf.2 ⟨hE1, hE2⟩, hD'⟩)
    · obtain ⟨hie, hlt⟩ := Finset.mem_filter.1 hi
      exact hcode ξs i (hed' hie) hlt
    · simp only [tupleCodes, hpar2 i hi]

end TTrans

/-- A datum has no new slots over itself. -/
theorem NewSlots.not_self {x : TData} {e : Finset ℕ} {par : ℕ → Node} {ξs : ℕ → Om1}
    (he : e.Nonempty) (h : NewSlots x x e par ξs) : False := by
  obtain ⟨i, hi⟩ := he
  exact absurd (lt_of_le_of_lt (h.1 i hi).1 (h.1 i hi).2.1) (lt_irrefl _)

/-- The `R` layers: the strengthening relation is transitive. -/
theorem rLe_trans {H : Th → LayerSpec} {ξ : Th} {x'' x' x : LDatum} {p : Cond}
    (h1 : p ∈ rLe H ξ x'' x') (h2 : p ∈ rLe H ξ x' x) : p ∈ rLe H ξ x'' x := by
  obtain ⟨hp, a1, a2, a3, a4⟩ := h1
  obtain ⟨-, b1, b2, b3, b4⟩ := h2
  refine ⟨hp, b1.trans a1, b2.trans a2, fun r hr ζ hζ => ?_,
    fun r hr r' hr' hpar ζ hζ1 hζ2 => ?_⟩
  · rw [a3 r (b1 hr) ζ (lt_of_lt_of_le hζ b2), b3 r hr ζ hζ]
  · by_cases hζ : ζ < x'.r.height
    · rw [a3 r (b1 hr) ζ hζ, a3 r' (b1 hr') ζ hζ]
      exact b4 r hr r' hr' hpar ζ hζ1 hζ
    · exact a4 r (b1 hr) r' (b1 hr') hpar ζ (not_lt.1 hζ) hζ2

/-! ## The layers of the construction -/

section Spec

variable {p q r : Cond}

/-- A prefix forcing legality lies in `C_η`. -/
theorem legal_mem_Cset {η : Th} {x : LDatum} (hp : p ∈ (spec η).legal x) : p ∈ Cset spec η := by
  rw [spec_legal] at hp
  split_ifs at hp
  · exact hp.1
  · exact hp.1
  · exact hp.1

/-- A prefix forcing a strengthening lies in `C_η`. -/
theorem le_mem_Cset {η : Th} {x' x : LDatum} (hp : p ∈ (spec η).le x' x) : p ∈ Cset spec η := by
  rw [spec_le] at hp
  split_ifs at hp
  · exact hp.1
  · exact hp.1
  · exact hp

/-- Legality of a datum is preserved by strengthening the prefix. -/
theorem legal_mono {η : Th} {x : LDatum} (hqp : CLe spec η q p) (hp : p ∈ (spec η).legal x) :
    q ∈ (spec η).legal x := by
  rw [spec_legal] at hp ⊢
  split_ifs at hp ⊢ with hT hR
  · obtain ⟨_, h1, h2, h3, h4, h5⟩ := hp
    exact ⟨hqp.1, h1, h2, h3, fun t ξ y hy =>
      ⟨(h4 t ξ y hy).1, forcedOne_mono hqp (h4 t ξ y hy).2⟩, h5⟩
  · obtain ⟨_, h1, h2, h3⟩ := hp
    exact ⟨hqp.1, h1, h2, h3⟩
  · exact ⟨hqp.1, hp.2⟩

/-- The strengthening relation at a layer is preserved by strengthening the prefix. -/
theorem le_mono {η : Th} {x' x : LDatum} (hqp : CLe spec η q p) (hp : p ∈ (spec η).le x' x) :
    q ∈ (spec η).le x' x := by
  rw [spec_le] at hp ⊢
  split_ifs at hp ⊢ with hT hR
  · obtain ⟨_, h1, h2, h3, h4, h5⟩ := hp
    obtain ⟨hq, _, hle⟩ := hqp
    exact ⟨hq, h1, h2, h3, h4, h5.mono hle⟩
  · obtain ⟨_, h1, h2, h3, h4⟩ := hp
    exact ⟨hqp.1, h1, h2, h3, h4⟩
  · exact hqp.1

/-- PROOF.md §2.5「省略的层为最大条件」: the empty datum is legal at every layer. -/
theorem legal_empty {η : Th} (hp : p ∈ Cset spec η) : p ∈ (spec η).legal LDatum.empty := by
  rw [spec_legal]
  split_ifs with hT hR
  · exact ⟨hp, rfl, TData.empty_small, Set.empty_subset _, fun _ _ _ h => (by cases h),
      fun s hs => absurd hs (Set.notMem_empty s)⟩
  · exact ⟨hp, rfl, RData.empty_small, Set.empty_subset _⟩
  · exact ⟨hp, rfl⟩

/-- Reflexivity at a layer. -/
theorem le_refl_of_legal {η : Th} {x : LDatum} (hp : p ∈ (spec η).legal x) :
    p ∈ (spec η).le x x := by
  rw [spec_legal] at hp
  rw [spec_le]
  split_ifs at hp ⊢ with hT hR
  · obtain ⟨hpC, -, -, -, -, hside⟩ := hp
    refine ⟨hpC, subset_rfl, le_rfl, fun _ _ _ _ => rfl, subset_rfl, ?_⟩
    rw [forces_tRules_iff]
    intro s hs
    exact ⟨fun ξs hN => (NewSlots.not_self (hside s hs).1 hN).elim,
      fun e he _ ξs hN => (NewSlots.not_self he hN).elim⟩
  · obtain ⟨hpC, -⟩ := hp
    exact ⟨hpC, subset_rfl, le_rfl, fun _ _ _ _ => rfl,
      fun _ _ _ _ _ ζ h1 h2 => absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)⟩
  · exact hp.1

/-- Every legal datum strengthens the empty datum. -/
theorem le_empty_of_legal {η : Th} {x : LDatum} (hp : p ∈ (spec η).legal x) :
    p ∈ (spec η).le x LDatum.empty := by
  rw [spec_legal] at hp
  rw [spec_le]
  split_ifs at hp ⊢ with hT hR
  · refine ⟨hp.1, Set.empty_subset _, Om1.zero_le _, fun t ht => absurd ht (Set.notMem_empty t),
      Set.empty_subset _, ?_⟩
    rw [forces_tRules_iff]
    intro s hs
    exact absurd hs (Set.notMem_empty s)
  · exact ⟨hp.1, Set.empty_subset _, Om1.zero_le _, fun r hr => absurd hr (Set.notMem_empty r),
      fun r hr => absurd hr (Set.notMem_empty r)⟩
  · exact hp.1

/-- Transitivity at a layer. -/
theorem le_trans_layer {η : Th} {x'' x' x : LDatum}
    (hx : p ∈ (spec η).legal x) (hx' : p ∈ (spec η).legal x') (hx'' : p ∈ (spec η).legal x'')
    (h1 : p ∈ (spec η).le x'' x') (h2 : p ∈ (spec η).le x' x) : p ∈ (spec η).le x'' x := by
  rw [spec_legal] at hx hx' hx''
  rw [spec_le] at h1 h2 ⊢
  split_ifs at hx hx' hx'' h1 h2 ⊢ with hT hR
  · exact tLe_trans hx hx' hx'' h1 h2
  · exact rLe_trans h1 h2
  · exact h1

/-- `Rle` is reflexive on `C_α`. -/
theorem Rle_refl {α : WithTop Th} (hp : p ∈ Cset spec α) : Rle spec α p p :=
  fun η hη => le_refl_of_legal (hp.2.2 η hη)

/-- PROOF.md §2.3「序有传递性」: `Rle` is transitive on `C_α`. -/
theorem Rle_trans {α : WithTop Th} (hp : p ∈ Cset spec α) (hq : q ∈ Cset spec α)
    (hr : r ∈ Cset spec α) (hpq : Rle spec α p q) (hqr : Rle spec α q r) : Rle spec α p r := by
  intro η hη
  have hle : (η : WithTop Th) ≤ α := hη.le
  have hpq' : CLe spec η (p.restrict η) (q.restrict η) :=
    CLe_of_Rle (restrict_mem_Cset hp hle) (restrict_mem_Cset hq hle) (Rle_restrict hle hpq)
  have hqr' : CLe spec η (q.restrict η) (r.restrict η) :=
    CLe_of_Rle (restrict_mem_Cset hq hle) (restrict_mem_Cset hr hle) (Rle_restrict hle hqr)
  exact le_trans_layer (legal_mono (hpq'.trans hqr') (hr.2.2 η hη)) (legal_mono hpq' (hq.2.2 η hη))
    (hp.2.2 η hη) (hpq η hη) (le_mono hpq' (hqr η hη))

/-- The order of `C_α` (the reflexive-transitive closure of `Rle`) is `Rle` itself. -/
theorem ct_le_iff {α : WithTop Th} {a b : CT spec α} : a ≤ b ↔ Rle spec α a.val b.val := by
  rw [CT.le_def]
  constructor
  · intro h
    induction h with
    | refl => exact Rle_refl a.mem
    | @tail b c _ hbc ih => exact Rle_trans a.mem b.mem c.mem ih hbc
  · exact fun h => Relation.ReflTransGen.single (r := fun a b : CT spec α => Rle spec α a.val b.val) h

/-- The order of `C_α` on raw conditions is `Rle`. -/
theorem CLe_iff {α : WithTop Th} :
    CLe spec α p q ↔ p ∈ Cset spec α ∧ q ∈ Cset spec α ∧ Rle spec α p q :=
  ⟨fun ⟨hp, hq, h⟩ => ⟨hp, hq, ct_le_iff.1 h⟩, fun ⟨hp, hq, h⟩ => ⟨hp, hq, ct_le_iff.2 h⟩⟩

/-- A strengthening in `C_α` is one step of `Rle` (PROOF.md「序有传递性」). -/
theorem Rle_of_CLe {α : WithTop Th} (h : CLe spec α p q) : Rle spec α p q := (CLe_iff.1 h).2.2

/-! ## Initial segments -/

/-- Conditions of `C_α` are determined by their raw conditions. -/
theorem CT.ext' {H : Th → LayerSpec} {α : WithTop Th} {a b : CT H α} (h : a.val = b.val) :
    a = b := by
  cases a
  cases b
  cases h
  rfl

/-- A condition of `C_β` is a condition of every `C_ζ`, `ζ ≥ β`. -/
theorem mem_Cset_layer {β : WithTop Th} (hp : p ∈ Cset spec β) :
    ∀ ζ : Th, β ≤ (ζ : WithTop Th) → p ∈ Cset spec ζ := by
  intro ζ
  induction ζ using WellFoundedLT.induction with
  | ind ζ ih =>
    intro hβζ
    refine ⟨hp.1, fun η hη => hp.2.1 η fun h => hη (lt_of_lt_of_le h hβζ), fun η hη => ?_⟩
    by_cases hηβ : (η : WithTop Th) < β
    · exact hp.2.2 η hηβ
    · rw [hp.2.1 η hηβ, restrict_eq_self_of_mem hp (not_lt.1 hηβ)]
      exact legal_empty (ih η (Th.coe_lt_coe.1 hη) (not_lt.1 hηβ))

/-- `C_β ⊆ C_α` for `β ≤ α`. -/
theorem mem_Cset_mono {β α : WithTop Th} (hβα : β ≤ α) (hp : p ∈ Cset spec β) :
    p ∈ Cset spec α := by
  refine ⟨hp.1, fun η hη => hp.2.1 η fun h => hη (lt_of_lt_of_le h hβα), fun η hη => ?_⟩
  by_cases hηβ : (η : WithTop Th) < β
  · exact hp.2.2 η hηβ
  · rw [hp.2.1 η hηβ, restrict_eq_self_of_mem hp (not_lt.1 hηβ)]
    exact legal_empty (mem_Cset_layer hp η (not_lt.1 hηβ))

/-- A relation between conditions of `C_β` holds in every `C_α`. -/
theorem Rle_mono {β α : WithTop Th} (hp : p ∈ Cset spec β) (hq : q ∈ Cset spec β)
    (h : Rle spec β p q) : Rle spec α p q := by
  intro η hη
  by_cases hηβ : (η : WithTop Th) < β
  · exact h η hηβ
  · rw [hp.2.1 η hηβ, hq.2.1 η hηβ, restrict_eq_self_of_mem hp (not_lt.1 hηβ)]
    exact le_refl_of_legal (legal_empty (mem_Cset_layer hp η (not_lt.1 hηβ)))

/-- The order of `C_β` is the order of `C_α` on `C_β` (`β ≤ α`). -/
theorem CLe_mono {β α : WithTop Th} (hβα : β ≤ α) (h : CLe spec β p q) : CLe spec α p q := by
  obtain ⟨hp, hq, hpq⟩ := CLe_iff.1 h
  exact CLe_iff.2 ⟨mem_Cset_mono hβα hp, mem_Cset_mono hβα hq, Rle_mono hp hq hpq⟩

/-- The inclusion `C_β → C_α`. -/
def CT.incl {β α : WithTop Th} (hβα : β ≤ α) (a : CT spec β) : CT spec α :=
  ⟨a.val, mem_Cset_mono hβα a.mem⟩

@[simp] theorem CT.incl_val {β α : WithTop Th} (hβα : β ≤ α) (a : CT spec β) :
    (CT.incl hβα a).val = a.val := rfl

/-- The inclusion `C_β → C_α` is monotone. -/
theorem CT.incl_mono {β α : WithTop Th} (hβα : β ≤ α) {a b : CT spec β} (h : a ≤ b) :
    CT.incl hβα a ≤ CT.incl hβα b := by
  rw [ct_le_iff] at h ⊢
  exact Rle_mono a.mem b.mem h

/-- Restricting an included condition gives it back. -/
theorem CT.res_incl {β : Th} {α : WithTop Th} (hβα : (β : WithTop Th) ≤ α) (a : CT spec β) :
    CT.res hβα (CT.incl hβα a) = a :=
  CT.ext' (restrict_eq_self_of_mem a.mem le_rfl)

/-- One step of the induction for `splice_mem`. -/
theorem splice_step {β : Th} (hq : q ∈ Cset spec β) {α : WithTop Th}
    (hβα : (β : WithTop Th) ≤ α)
    (IH : ∀ η : Th, (η : WithTop Th) < α → β ≤ η → ∀ p : Cond, p ∈ Cset spec η →
      Rle spec β q (p.restrict β) → q.splice p β ∈ Cset spec η ∧ Rle spec η (q.splice p β) p)
    (hp : p ∈ Cset spec α) (hqp : Rle spec β q (p.restrict β)) :
    q.splice p β ∈ Cset spec α ∧ Rle spec α (q.splice p β) p := by
  have hlayer : ∀ η : Th, (η : WithTop Th) < α →
      (q.splice p β).restrict η ∈ (spec η).legal ((q.splice p β) η) ∧
      (q.splice p β).restrict η ∈ (spec η).le ((q.splice p β) η) (p η) := by
    intro η hη
    by_cases hηβ : η < β
    · rw [Cond.restrict_splice_of_le q p hηβ.le, Cond.splice_of_lt q p hηβ]
      refine ⟨hq.2.2 η (Th.coe_lt_coe.2 hηβ), ?_⟩
      have := hqp η (Th.coe_lt_coe.2 hηβ)
      rwa [Cond.restrict_of_lt p hηβ] at this
    · have hβη : β ≤ η := not_lt.1 hηβ
      rw [Cond.restrict_splice_of_ge q p hβη, Cond.splice_of_not_lt q p hηβ]
      have hpη : p.restrict η ∈ Cset spec η := restrict_mem_Cset hp hη.le
      have hqpη : Rle spec β q ((p.restrict η).restrict β) := by
        rwa [Cond.restrict_restrict_of_le p hβη]
      obtain ⟨hs, hle⟩ := IH η hη hβη (p.restrict η) hpη hqpη
      have hl := legal_mono (CLe_of_Rle hs hpη hle) (hp.2.2 η hη)
      exact ⟨hl, le_refl_of_legal hl⟩
  refine ⟨⟨Cond.small_splice hq.1 hp.1 β, fun η hη => ?_, fun η hη => (hlayer η hη).1⟩,
    fun η hη => (hlayer η hη).2⟩
  have hηβ : ¬ η < β := fun h => hη (lt_of_lt_of_le (Th.coe_lt_coe.2 h) hβα)
  rw [Cond.splice_of_not_lt q p hηβ]
  exact hp.2.1 η hη

/-- `splice_mem` at the layers. -/
theorem splice_th {β : Th} (hq : q ∈ Cset spec β) :
    ∀ η : Th, β ≤ η → ∀ p : Cond, p ∈ Cset spec η → Rle spec β q (p.restrict β) →
      q.splice p β ∈ Cset spec η ∧ Rle spec η (q.splice p β) p := by
  intro η
  induction η using WellFoundedLT.induction with
  | ind η ih =>
    intro hβη p hp hqp
    exact splice_step hq (Th.coe_le_coe.2 hβη)
      (fun η' hη' hβη' => ih η' (Th.coe_lt_coe.1 hη') hβη') hp hqp

/-- PROOF.md §2.5「强者可以换掉前缀而保留其后数据」: replacing the prefix below `β` of `p ∈ C_α`
by a stronger `q ∈ C_β` gives a condition of `C_α` below `p`. -/
theorem splice_mem {β : Th} {α : WithTop Th} (hβα : (β : WithTop Th) ≤ α)
    (hp : p ∈ Cset spec α) (hqp : CLe spec β q (p.restrict β)) :
    q.splice p β ∈ Cset spec α ∧ CLe spec α (q.splice p β) p := by
  obtain ⟨hq, -, hqp'⟩ := CLe_iff.1 hqp
  obtain ⟨h1, h2⟩ := splice_step hq hβα
    (fun η _ hβη p hp hqp => splice_th hq η hβη p hp hqp) hp hqp'
  exact ⟨h1, CLe_of_Rle h1 hp h2⟩

/-- The spliced condition is also below the new prefix. -/
theorem splice_le_left {β : Th} {α : WithTop Th} (hβα : (β : WithTop Th) ≤ α)
    (hp : p ∈ Cset spec α) (hqp : CLe spec β q (p.restrict β)) :
    CLe spec α (q.splice p β) q := by
  have hq : q ∈ Cset spec β := hqp.1
  obtain ⟨hs, -⟩ := splice_mem hβα hp hqp
  refine CLe_of_Rle hs (mem_Cset_mono hβα hq) fun η hη => ?_
  have hl := hs.2.2 η hη
  by_cases hηβ : η < β
  · rw [Cond.restrict_splice_of_le q p hηβ.le, Cond.splice_of_lt q p hηβ] at hl ⊢
    exact le_refl_of_legal hl
  · rw [hq.2.1 η (fun h => hηβ (Th.coe_lt_coe.1 h))]
    rw [Cond.splice_of_not_lt q p hηβ] at hl ⊢
    exact le_empty_of_legal hl

/-- The restriction of the spliced condition is the new prefix. -/
theorem restrict_splice_self {β : Th} : (q.splice p β).restrict β = q.restrict β :=
  Cond.restrict_splice_of_le q p le_rfl

/-- The prefix of the spliced condition is the new prefix. -/
theorem splice_restrict_eq {β : Th} (hq : q ∈ Cset spec β) : (q.splice p β).restrict β = q :=
  (Cond.restrict_splice_of_le q p le_rfl).trans (restrict_eq_self_of_mem hq le_rfl)

/-- For `q ∈ C_β`, `p ≤ q` in `C_α` iff `p|β ≤ q` in `C_β` (restriction is a reduction). -/
theorem CLe_iff_restrict {α : WithTop Th} {β : Th} (hβα : (β : WithTop Th) ≤ α)
    (hp : p ∈ Cset spec α) (hq : q ∈ Cset spec β) :
    CLe spec α p q ↔ CLe spec β (p.restrict β) q := by
  constructor
  · intro h
    have := h.restrict hβα
    rwa [restrict_eq_self_of_mem hq le_rfl] at this
  · intro h
    obtain ⟨_, _, hR⟩ := CLe_iff.1 h
    refine CLe_iff.2 ⟨hp, mem_Cset_mono hβα hq, fun η hη => ?_⟩
    by_cases hηβ : η < β
    · have := hR η (Th.coe_lt_coe.2 hηβ)
      rwa [Cond.restrict_restrict_of_le p hηβ.le, Cond.restrict_of_lt p hηβ] at this
    · rw [hq.2.1 η (fun h' => hηβ (Th.coe_lt_coe.1 h'))]
      exact le_empty_of_legal (hp.2.2 η hη)

/-- PROOF.md §2.5「每个初段都是完备子序」: `C_β` is a complete suborder of `C_α`. -/
theorem completeEmb_incl {β : Th} {α : WithTop Th} (hβα : (β : WithTop Th) ≤ α) :
    CompleteEmb (CT.incl hβα : CT spec β → CT spec α) where
  mono _ _ h := CT.incl_mono hβα h
  incompat a b h := by
    rintro ⟨r, hra, hrb⟩
    apply h
    refine ⟨CT.res hβα r, ?_, ?_⟩
    · rw [← CT.res_incl hβα a]
      exact CT.res_mono hβα hra
    · rw [← CT.res_incl hβα b]
      exact CT.res_mono hβα hrb
  reduction a := by
    refine ⟨CT.res hβα a, fun q' hq' => ?_⟩
    have hc : CLe spec β q'.val (a.val.restrict β) := ⟨q'.mem, (CT.res hβα a).mem, hq'⟩
    obtain ⟨hs, hsp⟩ := splice_mem hβα a.mem hc
    exact ⟨⟨_, hs⟩, (splice_le_left hβα a.mem hc).2.2, hsp.2.2⟩

/-- The same for `C β ⊆ C α` with `β ≤ α` in `WithTop Th`. -/
theorem completeEmb_incl' {β α : WithTop Th} (hβα : β ≤ α) :
    CompleteEmb (CT.incl hβα : CT spec β → CT spec α) := by
  cases β with
  | top =>
    have hα : α = ⊤ := top_le_iff.1 hβα
    subst hα
    refine ⟨fun _ _ h => h, fun a b h hc => h ?_, fun a => ⟨a, fun q' hq' => ⟨q', le_rfl, hq'⟩⟩⟩
    obtain ⟨r, hra, hrb⟩ := hc
    exact ⟨r, hra, hrb⟩
  | coe β => exact completeEmb_incl hβα

end Spec

/-! ## Countable closure (PROOF.md §2.5) -/

/-- The least upper bound of countably many countable ordinals. -/
noncomputable def Om1.sup (h : ℕ → Om1) : Om1 :=
  (wellFounded_lt (α := Om1)).min {k | ∀ n, h n ≤ k}
    (let ⟨k, hk⟩ := Om1.exists_gt (Set.countable_range h); ⟨k, fun n => (hk _ ⟨n, rfl⟩).le⟩)

/-- The supremum is an upper bound. -/
theorem Om1.le_sup (h : ℕ → Om1) (n : ℕ) : h n ≤ Om1.sup h :=
  (wellFounded_lt.min_mem {k | ∀ n, h n ≤ k} _) n

/-- The supremum is the least upper bound. -/
theorem Om1.sup_le {h : ℕ → Om1} {k : Om1} (hk : ∀ n, h n ≤ k) : Om1.sup h ≤ k :=
  not_lt.1 (wellFounded_lt.not_lt_min {k | ∀ n, h n ≤ k} hk)

/-- Below the supremum means below some member. -/
theorem Om1.lt_sup_iff {h : ℕ → Om1} {ξ : Om1} : ξ < Om1.sup h ↔ ∃ n, ξ < h n := by
  constructor
  · intro hξ
    by_contra hc
    exact absurd (Om1.sup_le fun n => not_lt.1 fun h' => hc ⟨n, h'⟩) (not_le.2 hξ)
  · rintro ⟨n, hn⟩
    exact lt_of_lt_of_le hn (Om1.le_sup h n)

/-- The supremum of zeros is zero. -/
theorem Om1.sup_const_zero : Om1.sup (fun _ => Om1.zero) = Om1.zero :=
  le_antisymm (Om1.sup_le fun _ => le_rfl) (Om1.zero_le _)

/-- Finitely many slots below the supremum of an increasing sequence of heights lie below one of
the heights. -/
theorem Om1.exists_bound {hgt : ℕ → Om1} (hmono : ∀ m n, n ≤ m → hgt n ≤ hgt m) (e : Finset ℕ)
    (ξs : ℕ → Om1) (n : ℕ) (h : ∀ i ∈ e, ξs i < Om1.sup hgt) :
    ∃ M, n ≤ M ∧ ∀ i ∈ e, ξs i < hgt M := by
  induction e using Finset.induction_on with
  | empty => exact ⟨n, le_rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | @insert a e _ ih =>
    obtain ⟨M, hnM, hM⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨m, hm⟩ := Om1.lt_sup_iff.1 (h a (Finset.mem_insert_self a e))
    refine ⟨max M m, le_trans hnM (le_max_left _ _), fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact lt_of_lt_of_le hm (hmono _ _ (le_max_right _ _))
    · exact lt_of_lt_of_le (hM i hi) (hmono _ _ (le_max_left _ _))

/-- The union of a sequence of `T` data: union of the listed parents and side sets, supremum of
the heights, the stems taken from any member that fills the slot. -/
noncomputable def TData.iUnion (x : ℕ → TData) : TData where
  parents := ⋃ n, (x n).parents
  height := Om1.sup fun n => (x n).height
  stem := fun t ξ => if h : ∃ n, (x n).stem t ξ ≠ none then (x (Nat.find h)).stem t ξ else none
  side := ⋃ n, (x n).side

/-- The union of a sequence of `R` data. -/
noncomputable def RData.iUnion (x : ℕ → RData) : RData where
  nodes := ⋃ n, (x n).nodes
  height := Om1.sup fun n => (x n).height
  str := fun r ξ => decide (∃ n, (x n).str r ξ = true)

/-- The union of a sequence of data at one layer. -/
noncomputable def LDatum.iUnion (x : ℕ → LDatum) : LDatum :=
  ⟨TData.iUnion fun n => (x n).t, RData.iUnion fun n => (x n).r⟩

/-- The layerwise union of a sequence of conditions. -/
noncomputable def Cond.glb (f : ℕ → Cond) : Cond := fun η => LDatum.iUnion fun n => f n η

/-- The layerwise union at a layer. -/
theorem Cond.glb_apply (f : ℕ → Cond) (η : Th) :
    Cond.glb f η = LDatum.iUnion fun n => f n η := rfl

/-- The union of empty `T` data is empty. -/
theorem TData.iUnion_empty : TData.iUnion (fun _ => TData.empty) = TData.empty := by
  simp [TData.iUnion, TData.empty, Om1.sup_const_zero]

/-- The union of empty `R` data is empty. -/
theorem RData.iUnion_empty : RData.iUnion (fun _ => RData.empty) = RData.empty := by
  simp [RData.iUnion, RData.empty, Om1.sup_const_zero]

/-- The union of empty data is empty. -/
theorem LDatum.iUnion_empty : LDatum.iUnion (fun _ => LDatum.empty) = LDatum.empty := by
  show (⟨TData.iUnion fun _ => TData.empty, RData.iUnion fun _ => RData.empty⟩ : LDatum) =
    ⟨TData.empty, RData.empty⟩
  rw [TData.iUnion_empty, RData.iUnion_empty]

/-- The union of empty data is empty. -/
theorem LDatum.iUnion_of_forall {x : ℕ → LDatum} (h : ∀ n, x n = LDatum.empty) :
    LDatum.iUnion x = LDatum.empty := by
  rw [show x = fun _ => LDatum.empty from funext h]
  exact LDatum.iUnion_empty

/-- Restriction commutes with the layerwise union. -/
theorem Cond.restrict_glb (f : ℕ → Cond) (η : Th) :
    (Cond.glb f).restrict η = Cond.glb fun n => (f n).restrict η := by
  funext ξ
  by_cases h : ξ < η
  · rw [Cond.restrict_of_lt _ h]
    simp only [Cond.glb, Cond.restrict_of_lt _ h]
  · rw [Cond.restrict_of_not_lt _ h]
    simp only [Cond.glb, Cond.restrict_of_not_lt _ h]
    exact LDatum.iUnion_empty.symm

/-- The union of countably many countably determined `T` data is countably determined. -/
theorem TData.iUnion_small {x : ℕ → TData} (h : ∀ n, (x n).Small) : (TData.iUnion x).Small := by
  refine ⟨Set.countable_iUnion fun n => (h n).1, Set.countable_iUnion fun n => (h n).2.1,
    fun t ξ hne => ?_, fun t ξ y hy => ?_, fun s hs => ?_⟩
  · dsimp only [TData.iUnion] at hne
    split_ifs at hne with hex
    · obtain ⟨h1, h2⟩ := (h (Nat.find hex)).2.2.1 t ξ hne
      exact ⟨Set.mem_iUnion.2 ⟨_, h1⟩, lt_of_lt_of_le h2 (Om1.le_sup _ _)⟩
    · exact absurd rfl hne
  · dsimp only [TData.iUnion] at hy
    split_ifs at hy with hex
    exact (h (Nat.find hex)).2.2.2.1 t ξ y hy
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hs
    exact (h n).2.2.2.2 s hn

/-- The union of countably many countably determined `R` data is countably determined. -/
theorem RData.iUnion_small {x : ℕ → RData} (h : ∀ n, (x n).Small) : (RData.iUnion x).Small := by
  refine ⟨Set.countable_iUnion fun n => (h n).1, fun r ξ hr => ?_⟩
  dsimp only [RData.iUnion] at hr
  obtain ⟨n, hn⟩ := of_decide_eq_true hr
  obtain ⟨h1, h2⟩ := (h n).2 r ξ hn
  exact ⟨Set.mem_iUnion.2 ⟨n, h1⟩, lt_of_lt_of_le h2 (Om1.le_sup _ n)⟩

/-- The layerwise union of countably determined conditions is countably determined. -/
theorem Cond.glb_small {f : ℕ → Cond} (h : ∀ n, (f n).Small) : (Cond.glb f).Small := by
  refine ⟨(Set.countable_iUnion fun n => (h n).1).mono fun ξ hξ => ?_, fun ξ =>
    ⟨TData.iUnion_small fun n => ((h n).2 ξ).1, RData.iUnion_small fun n => ((h n).2 ξ).2⟩⟩
  by_contra hc
  simp only [Set.mem_iUnion, not_exists] at hc
  exact hξ (LDatum.iUnion_of_forall fun n => not_not.1 (hc n))

/-- In a descending sequence a filled stem is the stem of every later member, and of every member
listing the slot. -/
theorem TData.stem_coh {x : ℕ → TData} (hs : ∀ n, (x n).Small)
    (hc : ∀ m n, n ≤ m → ∀ t ∈ (x n).parents, ∀ ξ < (x n).height,
      (x m).stem t ξ = (x n).stem t ξ)
    {m n : ℕ} {t : Node} {ξ : Om1} (hm : (x m).stem t ξ ≠ none) (ht : t ∈ (x n).parents)
    (hξ : ξ < (x n).height) : (x n).stem t ξ = (x m).stem t ξ := by
  obtain ⟨htm, hξm⟩ := (hs m).2.2.1 t ξ hm
  rw [← hc (max m n) n (le_max_right _ _) t ht ξ hξ,
    hc (max m n) m (le_max_left _ _) t htm ξ hξm]

/-- The stems of the union of a descending sequence are those of its members. -/
theorem TData.iUnion_stem_eq {x : ℕ → TData} (hs : ∀ n, (x n).Small)
    (hc : ∀ m n, n ≤ m → ∀ t ∈ (x n).parents, ∀ ξ < (x n).height,
      (x m).stem t ξ = (x n).stem t ξ)
    {n : ℕ} {t : Node} {ξ : Om1} (ht : t ∈ (x n).parents) (hξ : ξ < (x n).height) :
    (TData.iUnion x).stem t ξ = (x n).stem t ξ := by
  dsimp only [TData.iUnion]
  split_ifs with hex
  · exact (TData.stem_coh hs hc (Nat.find_spec hex) ht hξ).symm
  · by_contra hne
    exact hex ⟨n, fun h => hne h.symm⟩

/-- The strings of the union of a descending sequence are those of its members. -/
theorem RData.str_coh {x : ℕ → RData} (hs : ∀ n, (x n).Small)
    (hc : ∀ m n, n ≤ m → ∀ r ∈ (x n).nodes, ∀ ζ < (x n).height, (x m).str r ζ = (x n).str r ζ)
    {n : ℕ} {r : Node} {ζ : Om1} (hr : r ∈ (x n).nodes) (hζ : ζ < (x n).height) :
    (RData.iUnion x).str r ζ = (x n).str r ζ := by
  dsimp only [RData.iUnion]
  by_cases hex : ∃ m, (x m).str r ζ = true
  · obtain ⟨m, hm⟩ := hex
    obtain ⟨hrm, hζm⟩ := (hs m).2 r ζ hm
    rw [decide_eq_true ⟨m, hm⟩, ← hc (max m n) n (le_max_right _ _) r hr ζ hζ,
      hc (max m n) m (le_max_left _ _) r hrm ζ hζm, hm]
  · rw [decide_eq_false hex]
    cases h : (x n).str r ζ
    · rfl
    · exact absurd ⟨n, h⟩ hex

/-- The combinatorial part of a descending sequence of `T` data. -/
def TDesc (X : ℕ → TData) : Prop :=
  ∀ m n, n ≤ m → (X n).parents ⊆ (X m).parents ∧ (X n).height ≤ (X m).height ∧
    (∀ t ∈ (X n).parents, ∀ ξ < (X n).height, (X m).stem t ξ = (X n).stem t ξ) ∧
    (X n).side ⊆ (X m).side

/-- A descending sequence of `T` data in the order of the layer. -/
theorem TDesc.of_tLe {H : Th → LayerSpec} {γ : Th} {x : ℕ → LDatum} {Q : ℕ → Cond}
    (h : ∀ m n, n ≤ m → Q m ∈ tLe H γ (x m) (x n)) : TDesc fun n => (x n).t := by
  intro m n hnm
  obtain ⟨_, h1, h2, h3, h4, _⟩ := h m n hnm
  exact ⟨h1, h2, h3, h4⟩

/-- A descending sequence of legal `T` data with a common prefix: the union is legal and is a lower
bound (PROOF.md §2.3「递降可数列的逐项并是最大下界，每个有限取槽要求在某一步就已出现」). -/
theorem tLe_iUnion {H : Th → LayerSpec} {γ : Th} {D : Set Node} {x : ℕ → LDatum} {P : Cond}
    (hl : ∀ n, P ∈ tLegal H γ D (x n)) (hle : ∀ m n, n ≤ m → P ∈ tLe H γ (x m) (x n)) :
    P ∈ tLegal H γ D (LDatum.iUnion x) ∧ ∀ n, P ∈ tLe H γ (LDatum.iUnion x) (x n) := by
  have hs : ∀ n, (x n).t.Small := fun n => (hl n).2.2.1
  have hd : TDesc fun n => (x n).t := TDesc.of_tLe hle
  have hc : ∀ m n, n ≤ m → ∀ t ∈ (x n).t.parents, ∀ ξ < (x n).t.height,
      (x m).t.stem t ξ = (x n).t.stem t ξ := fun m n h => (hd m n h).2.2.1
  have hP : P ∈ Cset H γ := (hl 0).1
  have hst : ∀ M t ξ, t ∈ (x M).t.parents → ξ < (x M).t.height →
      (LDatum.iUnion x).t.stem t ξ = (x M).t.stem t ξ :=
    fun M t ξ ht hξ => TData.iUnion_stem_eq hs hc ht hξ
  refine ⟨⟨hP, ?_, TData.iUnion_small hs, ?_, ?_, ?_⟩, fun n => ?_⟩
  · show RData.iUnion (fun n => (x n).r) = RData.empty
    rw [show (fun n => (x n).r) = fun _ => RData.empty from funext fun n => (hl n).2.1]
    exact RData.iUnion_empty
  · exact Set.iUnion_subset fun n => (hl n).2.2.2.1
  · intro t ξ y hy
    dsimp only [LDatum.iUnion, TData.iUnion] at hy
    split_ifs at hy with hex
    exact (hl (Nat.find hex)).2.2.2.2.1 t ξ y hy
  · intro s hs'
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hs'
    obtain ⟨h1, h2, h3, h4, h5⟩ := (hl n).2.2.2.2.2 s hn
    exact ⟨h1, fun i => Set.mem_iUnion.2 ⟨n, h2 i⟩, h3, h4,
      fun e he hed σ τ hc' => Set.mem_iUnion.2 ⟨n, h5 e he hed σ τ hc'⟩⟩
  refine ⟨hP, Set.subset_iUnion (fun n => (x n).t.parents) n, Om1.le_sup _ n,
    fun t ht ξ hξ => hst n t ξ ht hξ, Set.subset_iUnion (fun n => (x n).t.side) n, ?_⟩
  rw [forces_tRules_iff]
  intro s hs'
  obtain ⟨_, hpar, hdim, _, _⟩ := (hl n).2.2.2.2.2 s hs'
  have hmono : ∀ m k, k ≤ m → (x k).t.height ≤ (x m).t.height := fun m k h => (hd m k h).2.1
  have cover : ∀ (e : Finset ℕ) (ξs : ℕ → Om1),
      NewSlots (LDatum.iUnion x).t (x n).t e s.par ξs →
      ∃ M, n ≤ M ∧ NewSlots (x M).t (x n).t e s.par ξs ∧
        ∀ i ∈ e, tupleCodes (LDatum.iUnion x).t s.par ξs i = tupleCodes (x M).t s.par ξs i := by
    intro e ξs hN
    obtain ⟨M, hnM, hM⟩ := Om1.exists_bound hmono e ξs n fun i hi => (hN.1 i hi).2.1
    have hpM : ∀ i, s.par i ∈ (x M).t.parents := fun i => (hd M n hnM).1 (hpar i)
    refine ⟨M, hnM, ⟨fun i hi => ⟨(hN.1 i hi).1, hM i hi, ?_⟩, hN.2⟩, fun i hi => ?_⟩
    · rw [← hst M _ _ (hpM i) (hM i hi)]
      exact (hN.1 i hi).2.2
    · unfold tupleCodes
      rw [hst M _ _ (hpM i) (hM i hi)]
  refine ⟨fun ξs hN => ?_, fun e he hed ξs hN => ?_⟩
  · obtain ⟨M, hnM, hN', hcode⟩ := cover s.d ξs hN
    have h := (((forces_tRules_iff _).1 (hle M n hnM).2.2.2.2.2) s hs').1 ξs hN'
    have hm : memF (P := PG H γ) wordAtom s.F (fun i => codeBits (tupleCodes (x M).t s.par ξs i)) =
        memF wordAtom s.F (fun i => codeBits (tupleCodes (LDatum.iUnion x).t s.par ξs i)) :=
      memF_congr wordAtom fun i hi => by
        rw [hdim] at hi
        simp only [hcode i hi]
    rwa [hm] at h
  · obtain ⟨M, hnM, hN', hcode⟩ := cover e ξs hN
    have h := (((forces_tRules_iff _).1 (hle M n hnM).2.2.2.2.2) s hs').2 e he hed ξs hN'
    rw [forces_biSup_prop] at h ⊢
    intro q hq
    obtain ⟨r, hr, s', hs'', hcnd, hφ⟩ := h q hq
    refine ⟨r, hr, s', Set.mem_iUnion.2 ⟨M, hs''⟩, hcnd, ?_⟩
    rwa [eqColorF_sec_congr wordAtom (y' := tupleCodes (LDatum.iUnion x).t s.par ξs)
      (fun i hi => (hcode i hi).symm)] at hφ

/-- A descending sequence of legal `R` data with a common prefix: the union is legal and is a lower
bound (PROOF.md §2.4「此序的可数递降列以并为最大下界」). -/
theorem rLe_iUnion {H : Th → LayerSpec} {ξ : Th} {D : Set Node} {x : ℕ → LDatum} {P : Cond}
    (hl : ∀ n, P ∈ rLegal H ξ D (x n)) (hle : ∀ m n, n ≤ m → P ∈ rLe H ξ (x m) (x n)) :
    P ∈ rLegal H ξ D (LDatum.iUnion x) ∧ ∀ n, P ∈ rLe H ξ (LDatum.iUnion x) (x n) := by
  have hs : ∀ n, (x n).r.Small := fun n => (hl n).2.2.1
  have hc : ∀ m n, n ≤ m → ∀ r ∈ (x n).r.nodes, ∀ ζ < (x n).r.height,
      (x m).r.str r ζ = (x n).r.str r ζ := fun m n h => (hle m n h).2.2.2.1
  have hP : P ∈ Cset H ξ := (hl 0).1
  have hstr : ∀ M r ζ, r ∈ (x M).r.nodes → ζ < (x M).r.height →
      (LDatum.iUnion x).r.str r ζ = (x M).r.str r ζ :=
    fun M r ζ hr hζ => RData.str_coh hs hc hr hζ
  refine ⟨⟨hP, ?_, RData.iUnion_small hs, Set.iUnion_subset fun n => (hl n).2.2.2⟩, fun n =>
    ⟨hP, Set.subset_iUnion (fun n => (x n).r.nodes) n, Om1.le_sup _ n,
      fun r hr ζ hζ => hstr n r ζ hr hζ, fun r hr r' hr' hpar ζ hζ1 hζ2 => ?_⟩⟩
  · show TData.iUnion (fun n => (x n).t) = TData.empty
    rw [show (fun n => (x n).t) = fun _ => TData.empty from funext fun n => (hl n).2.1]
    exact TData.iUnion_empty
  · obtain ⟨m, hm⟩ := Om1.lt_sup_iff.1 hζ2
    have hnM : n ≤ max m n := le_max_right _ _
    have hmM : m ≤ max m n := le_max_left _ _
    have hgt : ζ < (x (max m n)).r.height := lt_of_lt_of_le hm (hle _ _ hmM).2.2.1
    have hnodes := (hle _ _ hnM).2.1
    rw [hstr _ r ζ (hnodes hr) hgt, hstr _ r' ζ (hnodes hr') hgt]
    exact (hle _ _ hnM).2.2.2.2 r hr r' hr' hpar ζ hζ1 hgt

/-- The union of a descending sequence of `T` data is the greatest lower bound. -/
theorem tLe_iUnion_greatest {H : Th → LayerSpec} {γ : Th} {x : ℕ → LDatum} {y : LDatum}
    {P : Cond} {Q : ℕ → Cond} (hs : ∀ n, (x n).t.Small)
    (hseq : ∀ m n, n ≤ m → Q m ∈ tLe H γ (x m) (x n))
    (hle : ∀ n, P ∈ tLe H γ y (x n)) : P ∈ tLe H γ y (LDatum.iUnion x) := by
  have hd := TDesc.of_tLe hseq
  have hc : ∀ m n, n ≤ m → ∀ t ∈ (x n).t.parents, ∀ ξ < (x n).t.height,
      (x m).t.stem t ξ = (x n).t.stem t ξ := fun m n h => (hd m n h).2.2.1
  refine ⟨(hle 0).1, Set.iUnion_subset fun n => (hle n).2.1, Om1.sup_le fun n => (hle n).2.2.1,
    fun t ht ξ hξ => ?_, Set.iUnion_subset fun n => (hle n).2.2.2.2.1, ?_⟩
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 ht
    obtain ⟨m, hm⟩ := Om1.lt_sup_iff.1 hξ
    have htM : t ∈ (x (max k m)).t.parents := (hd _ _ (le_max_left k m)).1 hk
    have hξM : ξ < (x (max k m)).t.height := lt_of_lt_of_le hm (hd _ _ (le_max_right k m)).2.1
    rw [(hle (max k m)).2.2.2.1 t htM ξ hξM]
    exact (TData.iUnion_stem_eq hs hc htM hξM).symm
  · rw [forces_tRules_iff]
    intro s hs'
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hs'
    have hR := ((forces_tRules_iff _).1 (hle k).2.2.2.2.2) s hk
    have hN : ∀ e ξs, NewSlots y.t (LDatum.iUnion x).t e s.par ξs →
        NewSlots y.t (x k).t e s.par ξs := fun e ξs hN =>
      ⟨fun i hi => ⟨le_trans (Om1.le_sup _ k) (hN.1 i hi).1, (hN.1 i hi).2.1, (hN.1 i hi).2.2⟩,
        hN.2⟩
    exact ⟨fun ξs h => hR.1 ξs (hN _ ξs h), fun e he hed ξs h => hR.2 e he hed ξs (hN e ξs h)⟩

/-- The union of a descending sequence of `R` data is the greatest lower bound. -/
theorem rLe_iUnion_greatest {H : Th → LayerSpec} {ξ : Th} {x : ℕ → LDatum} {y : LDatum}
    {P : Cond} {Q : ℕ → Cond} (hs : ∀ n, (x n).r.Small)
    (hseq : ∀ m n, n ≤ m → Q m ∈ rLe H ξ (x m) (x n))
    (hle : ∀ n, P ∈ rLe H ξ y (x n)) : P ∈ rLe H ξ y (LDatum.iUnion x) := by
  have hc : ∀ m n, n ≤ m → ∀ r ∈ (x n).r.nodes, ∀ ζ < (x n).r.height,
      (x m).r.str r ζ = (x n).r.str r ζ := fun m n h => (hseq m n h).2.2.2.1
  refine ⟨(hle 0).1, Set.iUnion_subset fun n => (hle n).2.1, Om1.sup_le fun n => (hle n).2.2.1,
    fun r hr ζ hζ => ?_, fun r hr r' hr' hpar ζ hζ1 hζ2 => ?_⟩
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hr
    obtain ⟨m, hm⟩ := Om1.lt_sup_iff.1 hζ
    have hrM : r ∈ (x (max k m)).r.nodes := (hseq _ _ (le_max_left k m)).2.1 hk
    have hζM : ζ < (x (max k m)).r.height :=
      lt_of_lt_of_le hm (hseq _ _ (le_max_right k m)).2.2.1
    rw [(hle (max k m)).2.2.2.1 r hrM ζ hζM]
    exact (RData.str_coh hs hc hrM hζM).symm
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hr
    obtain ⟨k', hk'⟩ := Set.mem_iUnion.1 hr'
    have h1 : r ∈ (x (max k k')).r.nodes := (hseq _ _ (le_max_left k k')).2.1 hk
    have h2 : r' ∈ (x (max k k')).r.nodes := (hseq _ _ (le_max_right k k')).2.1 hk'
    exact (hle (max k k')).2.2.2.2 r h1 r' h2 hpar ζ (le_trans (Om1.le_sup _ _) hζ1) hζ2

section SpecGlb

variable {p q r : Cond}

/-- At one layer of the construction: the union of a descending sequence of legal data with a
common prefix is legal and is a lower bound. -/
theorem layer_iUnion {η : Th} {x : ℕ → LDatum} {P : Cond}
    (hl : ∀ n, P ∈ (spec η).legal (x n)) (hle : ∀ m n, n ≤ m → P ∈ (spec η).le (x m) (x n)) :
    P ∈ (spec η).legal (LDatum.iUnion x) ∧ ∀ n, P ∈ (spec η).le (LDatum.iUnion x) (x n) := by
  by_cases hT : η.IsT
  · simp only [spec_legal_T hT, spec_le_T hT] at hl hle ⊢
    exact tLe_iUnion hl hle
  by_cases hR : η.IsR
  · simp only [spec_legal_R hR, spec_le_R hR] at hl hle ⊢
    exact rLe_iUnion hl hle
  · simp only [spec_legal_triv hT hR, spec_le_triv hT hR, Set.mem_ofPred_eq] at hl hle ⊢
    exact ⟨⟨(hl 0).1, LDatum.iUnion_of_forall fun n => (hl n).2⟩, fun _ => (hl 0).1⟩

/-- At one layer of the construction: the union of a descending sequence is the greatest lower bound. -/
theorem layer_iUnion_greatest {η : Th} {x : ℕ → LDatum} {y : LDatum} {P : Cond} {Q : ℕ → Cond}
    (hl : ∀ n, Q n ∈ (spec η).legal (x n)) (hseq : ∀ m n, n ≤ m → Q m ∈ (spec η).le (x m) (x n))
    (hle : ∀ n, P ∈ (spec η).le y (x n)) : P ∈ (spec η).le y (LDatum.iUnion x) := by
  by_cases hT : η.IsT
  · simp only [spec_legal_T hT, spec_le_T hT] at hl hseq hle ⊢
    exact tLe_iUnion_greatest (fun n => (hl n).2.2.1) hseq hle
  by_cases hR : η.IsR
  · simp only [spec_legal_R hR, spec_le_R hR] at hl hseq hle ⊢
    exact rLe_iUnion_greatest (fun n => (hl n).2.2.1) hseq hle
  · simp only [spec_le_triv hT hR] at hle ⊢
    exact hle 0

/-- A descending sequence step by step is descending. -/
theorem Rle_of_succ {α : WithTop Th} {f : ℕ → Cond} (hf : ∀ n, f n ∈ Cset spec α)
    (h : ∀ n, Rle spec α (f (n + 1)) (f n)) : ∀ m n, n ≤ m → Rle spec α (f m) (f n) := by
  intro m n hnm
  induction m, hnm using Nat.le_induction with
  | base => exact Rle_refl (hf n)
  | succ m _ ih => exact Rle_trans (hf _) (hf _) (hf _) (h m) ih

/-- One step of the induction for `glb_mem`. -/
theorem glb_step {α : WithTop Th}
    (IH : ∀ η : Th, (η : WithTop Th) < α → ∀ f : ℕ → Cond, (∀ n, f n ∈ Cset spec η) →
      (∀ m n, n ≤ m → Rle spec η (f m) (f n)) →
        Cond.glb f ∈ Cset spec η ∧ ∀ n, Rle spec η (Cond.glb f) (f n))
    (f : ℕ → Cond) (hf : ∀ n, f n ∈ Cset spec α)
    (hdesc : ∀ m n, n ≤ m → Rle spec α (f m) (f n)) :
    Cond.glb f ∈ Cset spec α ∧ ∀ n, Rle spec α (Cond.glb f) (f n) := by
  have hlayer : ∀ η : Th, (η : WithTop Th) < α →
      (Cond.glb f).restrict η ∈ (spec η).legal (Cond.glb f η) ∧
        ∀ n, (Cond.glb f).restrict η ∈ (spec η).le (Cond.glb f η) (f n η) := by
    intro η hη
    have hf' : ∀ n, (f n).restrict η ∈ Cset spec η := fun n => restrict_mem_Cset (hf n) hη.le
    obtain ⟨hg, hlow⟩ := IH η hη (fun n => (f n).restrict η) hf'
      (fun m n h => Rle_restrict hη.le (hdesc m n h))
    rw [Cond.restrict_glb]
    have hPn : ∀ n, CLe spec η (Cond.glb fun n => (f n).restrict η) ((f n).restrict η) :=
      fun n => CLe_of_Rle hg (hf' n) (hlow n)
    exact layer_iUnion (fun n => legal_mono (hPn n) ((hf n).2.2 η hη))
      (fun m n h => le_mono (hPn m) (hdesc m n h η hη))
  refine ⟨⟨Cond.glb_small fun n => (hf n).1, fun η hη => ?_, fun η hη => (hlayer η hη).1⟩,
    fun n η hη => (hlayer η hη).2 n⟩
  exact LDatum.iUnion_of_forall fun n => (hf n).2.1 η hη

/-- `glb_mem` at the layers. -/
theorem glb_th : ∀ η : Th, ∀ f : ℕ → Cond, (∀ n, f n ∈ Cset spec η) →
    (∀ m n, n ≤ m → Rle spec η (f m) (f n)) →
      Cond.glb f ∈ Cset spec η ∧ ∀ n, Rle spec η (Cond.glb f) (f n) := by
  intro η
  induction η using WellFoundedLT.induction with
  | ind η ih => exact glb_step fun η' hη' => ih η' (Th.coe_lt_coe.1 hη')

/-- PROOF.md §2.5「逐层取并给出递降可数列的最大下界」: the layerwise union of a descending sequence is
a lower bound. -/
theorem glb_mem {α : WithTop Th} (f : ℕ → Cond) (hf : ∀ n, f n ∈ Cset spec α)
    (hdesc : ∀ m n, n ≤ m → Rle spec α (f m) (f n)) :
    Cond.glb f ∈ Cset spec α ∧ ∀ n, Rle spec α (Cond.glb f) (f n) :=
  glb_step (fun η _ => glb_th η) f hf hdesc

/-- ... and the greatest lower bound. -/
theorem glb_greatest {α : WithTop Th} (f : ℕ → Cond) (hf : ∀ n, f n ∈ Cset spec α)
    (hdesc : ∀ m n, n ≤ m → Rle spec α (f m) (f n)) (hrf : ∀ n, Rle spec α r (f n)) :
    Rle spec α r (Cond.glb f) := by
  intro η hη
  rw [Cond.glb_apply]
  exact layer_iUnion_greatest (fun n => (hf n).2.2 η hη) (fun m n h => hdesc m n h η hη)
    (fun n => hrf n η hη)

/-- The layerwise union of a sequence descending step by step in `C_α` lies in `C_α` and is a
lower bound (PROOF.md §2.5). -/
theorem glb_cle {α : WithTop Th} {f : ℕ → Cond} (h : ∀ n, CLe spec α (f (n + 1)) (f n)) :
    Cond.glb f ∈ Cset spec α ∧ ∀ n, CLe spec α (Cond.glb f) (f n) := by
  have hf : ∀ n, f n ∈ Cset spec α := fun n => (h n).2.1
  obtain ⟨hg, hlow⟩ := glb_mem f hf (Rle_of_succ hf fun n => Rle_of_CLe (h n))
  exact ⟨hg, fun n => CLe_of_Rle hg (hf n) (hlow n)⟩

/-- ... and the greatest lower bound. -/
theorem glb_cle_greatest {α : WithTop Th} {f : ℕ → Cond} (h : ∀ n, CLe spec α (f (n + 1)) (f n))
    (hr : ∀ n, CLe spec α r (f n)) : CLe spec α r (Cond.glb f) := by
  have hf : ∀ n, f n ∈ Cset spec α := fun n => (h n).2.1
  exact CLe_of_Rle (hr 0).1 (glb_cle h).1 (glb_greatest f hf
    (Rle_of_succ hf fun n => Rle_of_CLe (h n)) fun n => Rle_of_CLe (hr n))

/-- The greatest lower bound in `C_α` of a descending sequence. -/
def CT.glb {α : WithTop Th} (f : ℕ → CT spec α) (hf : ∀ n, f (n + 1) ≤ f n) : CT spec α :=
  ⟨Cond.glb fun n => (f n).val,
    (glb_mem _ (fun n => (f n).mem)
      (Rle_of_succ (fun n => (f n).mem) fun n => ct_le_iff.1 (hf n))).1⟩

/-- The layerwise union is a lower bound (PROOF.md §2.5). -/
theorem CT.glb_le {α : WithTop Th} (f : ℕ → CT spec α) (hf : ∀ n, f (n + 1) ≤ f n) (n : ℕ) :
    CT.glb f hf ≤ f n :=
  ct_le_iff.2 ((glb_mem _ (fun n => (f n).mem)
    (Rle_of_succ (fun n => (f n).mem) fun n => ct_le_iff.1 (hf n))).2 n)

/-- The layerwise union is the greatest lower bound (PROOF.md §2.5). -/
theorem CT.le_glb {α : WithTop Th} (f : ℕ → CT spec α) (hf : ∀ n, f (n + 1) ≤ f n)
    {a : CT spec α} (ha : ∀ n, a ≤ f n) : a ≤ CT.glb f hf :=
  ct_le_iff.2 (glb_greatest _ (fun n => (f n).mem)
    (Rle_of_succ (fun n => (f n).mem) fun n => ct_le_iff.1 (hf n)) fun n => ct_le_iff.1 (ha n))

/-- PROOF.md §2.5「这也证明所有 C_α 可数闭」. -/
theorem countablyClosed_C (α : WithTop Th) : CountablyClosed (C α) :=
  fun f hf => ⟨CT.glb f hf, CT.glb_le f hf⟩

end SpecGlb

/-! ## Word legality -/

section Words

variable {H : Th → LayerSpec} {p : Cond}

/-- Weaker words of words with finite support have finite support. -/
theorem Word.fin_of_ge {w v : Word} (hvw : w ≤ v) (hw : w.Fin) : v.Fin := by
  refine ⟨hw.1.subset fun i hi => ?_, hw.2.subset fun rn hrn => ?_⟩
  · intro hwi
    have h := hvw.1 i
    rw [hwi] at h
    exact hi (List.prefix_nil.1 h)
  · intro hw'
    have h := hvw.2 rn.1 rn.2
    exact hrn (Finset.subset_empty.1 (hw' ▸ h))

/-- A weaker word uses fewer nodes. -/
theorem Word.supp_subset_of_ge {w v : Word} (hvw : w ≤ v) : v.supp ⊆ w.supp := by
  rintro n (⟨i, rfl, hi⟩ | ⟨k, hk⟩)
  · refine Or.inl ⟨i, rfl, fun hwi => hi ?_⟩
    have h := hvw.1 i
    rw [hwi] at h
    exact List.prefix_nil.1 h
  · exact Or.inr ⟨k, fun hw' => hk (Finset.subset_empty.1 (hw' ▸ hvw.2 n k))⟩

/-- A word using a node of the restricting set has a nonempty restriction. -/
theorem Word.restrict_ne_empty {w : Word} {J : Set Node} {n : Node} (hn : n ∈ w.supp)
    (hJ : n ∈ J) : w.restrict J ≠ Word.empty := by
  intro h
  rcases hn with ⟨i, rfl, hi⟩ | ⟨k, hk⟩
  · have := congrArg (fun v : Word => v.str i) h
    simp only [Word.restrict, Word.empty, ite_eq_left hJ] at this
    exact hi this
  · have := congrArg (fun v : Word => v.fin n k) h
    simp only [Word.restrict, Word.empty, ite_eq_left hJ] at this
    exact hk this

/-- `D_{<β} ⊆ D_{<β'}` for `β ≤ β'`. -/
theorem nodesBelow_mono {β β' : WithTop Th} (h : β ≤ β') : nodesBelow H β ⊆ nodesBelow H β' :=
  fun _ ⟨η, hη, hn⟩ => ⟨η, lt_of_lt_of_le hη h, hn⟩

/-- The clique statement at `ρ` only reads the finite sets listed at `ρ`. -/
theorem cliqueRO_congr_word {cv : Th → Word → Set (Cond × Word)} {ρ : Th} {w w' : Word}
    (h : ∀ r n, r.layer = ρ → w.fin r n = w'.fin r n) :
    cliqueRO H cv ρ w = cliqueRO H cv ρ w' := by
  unfold cliqueRO
  refine iInf_congr fun r => iInf_congr fun n => iInf_congr fun hr => ?_
  rw [h r n hr]

/-- Listing fewer slots weakens the clique statement. -/
theorem cliqueRO_anti {cv : Th → Word → Set (Cond × Word)} {ρ : Th} {w v : Word}
    (h : ∀ r n, r.layer = ρ → v.fin r n ⊆ w.fin r n) :
    cliqueRO H cv ρ w ≤ cliqueRO H cv ρ v := by
  unfold cliqueRO
  refine iInf_mono fun r => iInf_mono fun n => iInf_mono fun hr => inf_le_inf ?_ ?_
  · exact le_iInf₂ fun ξ hξ => iInf₂_le_of_le ξ (h r n hr hξ) le_rfl
  · exact le_iInf₂ fun ξ hξ => le_iInf₂ fun ξ' hξ' =>
      iInf₂_le_of_le ξ (h r n hr hξ) (iInf₂_le_of_le ξ' (h r n hr hξ') le_rfl)

/-- The clique statement at `ρ` only reads the finite sets listed at `ρ`. -/
theorem cliqueVal_congr_word {ρ : Th} {w w' : Word}
    (h : ∀ r n, r.layer = ρ → w.fin r n = w'.fin r n) : cliqueVal H ρ w = cliqueVal H ρ w' := by
  rw [cliqueVal_eq, cliqueVal_eq, cliqueRO_congr_word h]

/-- Listing fewer slots weakens the clique statement. -/
theorem cliqueVal_anti {ρ : Th} {w v : Word} (h : ∀ r n, r.layer = ρ → v.fin r n ⊆ w.fin r n) :
    cliqueVal H ρ w ⊆ cliqueVal H ρ v := by
  rw [cliqueVal_eq, cliqueVal_eq]
  split_ifs
  · exact Set.image_mono (cliqueRO_anti h)
  · exact subset_rfl

/-- Word legality is inherited by a weaker word whose strictly earlier part is unchanged at every
`R` layer where it lists something. -/
theorem inS_of_ge {β : WithTop Th} {w v : Word} (hvw : w ≤ v)
    (hbelow : ∀ ρ : Th, ρ.IsR → (ρ : WithTop Th) < β → v.atLayer ρ ≠ Word.empty →
      v.below ρ = w.below ρ)
    (hp : p ∈ inS H β w) : p ∈ inS H β v := by
  obtain ⟨hfin, hsupp, hRn, hR⟩ := hp
  refine ⟨Word.fin_of_ge hvw hfin, (Word.supp_subset_of_ge hvw).trans hsupp,
    fun r n hrn => hRn r n fun hw => hrn (Finset.subset_empty.1 (hw ▸ hvw.2 r n)),
    fun ρ hρR hρ hv => ?_⟩
  obtain ⟨n, hn, hnJ⟩ := Word.exists_mem_supp_of_restrict_ne hv
  have hw : w.atLayer ρ ≠ Word.empty :=
    Word.restrict_ne_empty (Word.supp_subset_of_ge hvw hn) hnJ
  rw [hbelow ρ hρR hρ hv]
  exact cliqueVal_anti (fun r k _ => hvw.2 r k) (hR ρ hρR hρ hw)

/-- `β ≤ β'`: legality in `S_β` is legality in `S_β'`. -/
theorem inS_mono_level {β β' : WithTop Th} (hββ' : β ≤ β') {w : Word}
    (hp : p ∈ inS spec β w) : p ∈ inS spec β' w := by
  obtain ⟨hfin, hsupp, hRn, hR⟩ := hp
  refine ⟨hfin, hsupp.trans (nodesBelow_mono hββ'), hRn, fun ρ hρR _ hw => ?_⟩
  obtain ⟨n, hn, hnJ⟩ := Word.exists_mem_supp_of_restrict_ne hw
  obtain ⟨η, hη, hnη⟩ := hsupp hn
  have hl : n.layer = η := layer_of_mem_spec_nodes hnη
  have hρ : (ρ : WithTop Th) < β := by
    have : n.layer = ρ := hnJ
    rw [← this, hl]
    exact hη
  exact hR ρ hρR hρ hw

/-- `β ≤ β'`: a word supported below `β` that is legal in `S_β'` is legal in `S_β`. -/
theorem inS_of_mono_level {β β' : WithTop Th} (hββ' : β ≤ β') {w : Word}
    (hsupp : w.supp ⊆ nodesBelow H β) (hp : p ∈ inS H β' w) : p ∈ inS H β w := by
  obtain ⟨hfin, -, hRn, hR⟩ := hp
  exact ⟨hfin, hsupp, hRn, fun ρ hρR hρ hw => hR ρ hρR (lt_of_lt_of_le hρ hββ') hw⟩

/-- `n ∈ D_{<β}` iff the layer of `n` is below `β` and `n ∈ D(layer n)`. -/
theorem mem_nodesBelow_spec {β : WithTop Th} {n : Node} :
    n ∈ nodesBelow spec β ↔ (n.layer : WithTop Th) < β ∧ n ∈ (spec n.layer).nodes := by
  constructor
  · rintro ⟨η, hη, hn⟩
    rw [layer_of_mem_spec_nodes hn]
    exact ⟨hη, hn⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, h1, h2⟩

/-- The restriction of a legal word to the layers below `ζ` is legal in `S_ζ`. -/
theorem inS_below {β : WithTop Th} {ζ : Th} (hζ : (ζ : WithTop Th) ≤ β) {w : Word}
    (hp : p ∈ inS spec β w) : p ∈ inS spec ζ (w.below ζ) := by
  obtain ⟨hfin, hsupp, hRn, hR⟩ := hp
  refine ⟨Word.fin_restrict hfin _, fun n hn => ?_, fun r k hrk => ?_, fun ρ hρR hρ hw => ?_⟩
  · obtain ⟨hnw, hnJ⟩ := Word.supp_restrict_subset w _ hn
    have hnJ' : n.layer < ζ := hnJ
    exact mem_nodesBelow_spec.2 ⟨Th.coe_lt_coe.2 hnJ', (mem_nodesBelow_spec.1 (hsupp hnw)).2⟩
  · refine hRn r k fun h => hrk ?_
    simp only [Word.below, Word.restrict]
    split_ifs
    · exact h
    · rfl
  · have hρζ : ρ < ζ := Th.coe_lt_coe.1 hρ
    have hJ : {n : Node | n.layer < ζ} ∩ {n : Node | n.layer = ρ} = {n : Node | n.layer = ρ} := by
      ext n
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      intro h
      rw [h]
      exact hρζ
    have hJ' : {n : Node | n.layer < ζ} ∩ {n : Node | n.layer < ρ} = {n : Node | n.layer < ρ} := by
      ext n
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      exact fun h => lt_trans h hρζ
    have hat : (w.below ζ).atLayer ρ = w.atLayer ρ := by
      unfold Word.atLayer Word.below
      rw [Word.restrict_restrict, hJ]
    have hbl : (w.below ζ).below ρ = w.below ρ := by
      unfold Word.below
      rw [Word.restrict_restrict, hJ']
    rw [hat] at hw
    rw [hbl, cliqueVal_congr_word (w' := w) fun r n hr => ?_]
    · exact hR ρ hρR (lt_of_lt_of_le hρ hζ) hw
    · simp only [Word.below, Word.restrict]
      exact ite_eq_left (show r ∈ {n : Node | n.layer < ζ} from
        (show r.layer < ζ by rw [hr]; exact hρζ))

end Words

/-! ## The nodes used by a condition -/

section Nodes

variable {p : Cond}

/-- At a `T` layer a condition lists parent nodes of that layer, fills slots with codes over
earlier nodes and puts codes over earlier nodes into its side set (PROOF.md §2.2–§2.3). -/
theorem Cset.nodes_T {α : WithTop Th} (hp : p ∈ Cset spec α) {η : Th}
    (hη : (η : WithTop Th) < α) (hT : η.IsT) :
    (p η).t.parents ⊆ (spec η).nodes ∧
      (∀ t ξ y, (p η).t.stem t ξ = some y → y.nodes ⊆ nodesBelow spec η) ∧
      ∀ s ∈ (p η).t.side, s.F.nodes ⊆ nodesBelow spec η := by
  have h := hp.2.2 η hη
  rw [spec_legal_T hT] at h
  obtain ⟨_, _, hsmall, hpar, hstem, hside⟩ := h
  refine ⟨hpar, fun t ξ y hy => ?_, fun s hs => (hside s hs).2.2.2.1⟩
  have ht : t ∈ (spec η).nodes := hpar (hsmall.2.2.1 t ξ (by rw [hy]; exact Option.some_ne_none y)).1
  rw [spec_nodes_T hT] at ht
  obtain ⟨j, i, τ, rfl, hj, hinc⟩ := ht
  have himg : imageOf (Node.parent η j i) = Set.range τ.e := by
    simp only [imageOf, typeOf, hj]
  exact ((hstem _ ξ y hy).1.trans himg.le).trans hinc.2.2.1

/-- At an `R` layer a condition lists nodes of that layer and has no `T` data. -/
theorem Cset.nodes_R {α : WithTop Th} (hp : p ∈ Cset spec α) {η : Th}
    (hη : (η : WithTop Th) < α) (hR : η.IsR) :
    (p η).r.nodes ⊆ (spec η).nodes ∧ (p η).t = TData.empty := by
  have h := hp.2.2 η hη
  rw [spec_legal_R hR] at h
  exact ⟨h.2.2.2, h.2.1⟩

/-- At a `T` layer a condition has no `R` data. -/
theorem Cset.r_empty_T {α : WithTop Th} (hp : p ∈ Cset spec α) {η : Th}
    (hη : (η : WithTop Th) < α) (hT : η.IsT) : (p η).r = RData.empty := by
  have h := hp.2.2 η hη
  rw [spec_legal_T hT] at h
  exact h.2.1

/-- At the Cohen layer and the trivial layers a condition is empty. -/
theorem Cset.eq_empty_triv {α : WithTop Th} (hp : p ∈ Cset spec α) {η : Th}
    (hT : ¬ η.IsT) (hR : ¬ η.IsR) : p η = LDatum.empty := by
  by_cases hη : (η : WithTop Th) < α
  · have h := hp.2.2 η hη
    rw [spec_legal_triv hT hR] at h
    exact h.2
  · exact hp.2.1 η hη

end Nodes

end

end OCA
