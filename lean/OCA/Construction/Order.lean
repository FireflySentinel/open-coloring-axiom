import OCA.Construction.Unfold
import OCA.Construction.API
import OCA.Codes.Eval

/-!
# The order of `C_α` (§3.2)

* restriction `p ↦ p.restrict β` maps `C_α` to `C_β` and preserves the order;
* the defining relation `Rle` of the order of `C_α` is reflexive and transitive (§3.2「For
  transitivity consider two successive extensions …」: the part of a straddling tuple in the first
  interval avoids the projections (1) of the color by (ii) for the first extension, so by
  Lemma 2.2 the formal section at it is the actual section; this section is among the intermediate
  colors since the entry is closed under sections at its own codes, and (ii) for the second
  extension gives (2) for the whole tuple), hence the order of `CT spec α` is `Rle`;
* splicing (a stronger prefix may be substituted while keeping the rest of a condition) and the
  initial segments `C_β` are complete suborders of `C_α`, with restriction as reduction;
* the coordinatewise union of a descending `ω`-sequence is its greatest lower bound, so every
  `C_α` is countably closed;
* properties of word legality `inS`.
-/

namespace OCA

open Classical

noncomputable section

/-! ## Raw conditions -/

namespace Cond

variable {p q : Cond} {α β η ξ : Th}

/-- Below `α` the restriction is the condition. -/
theorem restrict_of_lt (p : Cond) (h : ξ < α) : p.restrict α ξ = p ξ := ite_eq_left h

/-- From `α` on the restriction is empty. -/
theorem restrict_of_not_lt (p : Cond) (h : ¬ ξ < α) : p.restrict α ξ = Datum.empty :=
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
theorem restrict_eq_self (h : ∀ ξ, ¬ ξ < β → p ξ = Datum.empty) : p.restrict β = p := by
  funext ξ
  by_cases h1 : ξ < β
  · exact restrict_of_lt p h1
  · rw [restrict_of_not_lt p h1, h ξ h1]

end Cond

/-- The empty entry is countably determined. -/
theorem Datum.empty_small : Datum.empty.Small :=
  ⟨Set.countable_empty, Set.countable_empty, fun _ _ h => absurd rfl h, fun _ _ _ h => (by cases h),
    fun F hF => absurd hF (Set.notMem_empty F)⟩

namespace Cond

variable {p q : Cond} {β : Th}

/-- Restrictions of countably determined conditions are countably determined. -/
theorem small_restrict (hp : p.Small) (β : Th) : (p.restrict β).Small := by
  refine ⟨hp.1.mono fun ξ hξ => ?_, fun ξ => ?_⟩
  · have hξ' : p.restrict β ξ ≠ Datum.empty := hξ
    show p ξ ≠ Datum.empty
    by_cases h : ξ < β
    · rwa [restrict_of_lt p h] at hξ'
    · exact absurd (restrict_of_not_lt p h) hξ'
  · by_cases h : ξ < β
    · rw [restrict_of_lt p h]
      exact hp.2 ξ
    · rw [restrict_of_not_lt p h]
      exact Datum.empty_small

/-- Splicing countably determined conditions gives a countably determined condition. -/
theorem small_splice (hq : q.Small) (hp : p.Small) (β : Th) : (q.splice p β).Small := by
  refine ⟨(hq.1.union hp.1).mono fun ξ hξ => ?_, fun ξ => ?_⟩
  · have hξ' : q.splice p β ξ ≠ Datum.empty := hξ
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

/-- The empty word is the largest word. -/
theorem le_empty (w : Word) : w ≤ Word.empty :=
  ⟨fun _ => List.nil_prefix, fun _ => Finset.empty_subset _⟩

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
  · rintro (⟨i, -, hi⟩ | hk)
    · exact hi rfl
    · exact hk rfl
  · intro h
    exact absurd h (Set.notMem_empty n)

/-- Restrictions of words with finite support have finite support. -/
theorem fin_restrict {w : Word} (hw : w.Fin) (J : Set Node) : (w.restrict J).Fin := by
  refine ⟨hw.1.subset fun i hi => ?_, hw.2.subset fun r hr => ?_⟩
  · have hi' : (if Node.cohen i ∈ J then w.str i else []) ≠ [] := hi
    split_ifs at hi' with hJ
    · exact hi'
    · exact absurd rfl hi'
  · have hr' : (if r ∈ J then w.fin r else ∅) ≠ ∅ := hr
    split_ifs at hr' with hJ
    · exact hr'
    · exact absurd rfl hr'

/-- A restriction only uses nodes of the word in the restricting set. -/
theorem supp_restrict_subset (w : Word) (J : Set Node) : (w.restrict J).supp ⊆ w.supp ∩ J := by
  rintro n (⟨i, rfl, hi⟩ | hk)
  · have hi' : (if Node.cohen i ∈ J then w.str i else []) ≠ [] := hi
    split_ifs at hi' with hJ
    · exact ⟨Or.inl ⟨i, rfl, hi'⟩, hJ⟩
    · exact absurd rfl hi'
  · have hk' : (if n ∈ J then w.fin n else ∅) ≠ ∅ := hk
    split_ifs at hk' with hJ
    · exact ⟨Or.inr hk', hJ⟩
    · exact absurd rfl hk'

/-- A word restricted to a set it does not use is empty. -/
theorem restrict_eq_empty {w : Word} {J : Set Node} (h : ∀ n ∈ w.supp, n ∉ J) :
    w.restrict J = Word.empty := by
  have hs : ∀ i, (if Node.cohen i ∈ J then w.str i else []) = [] := fun i => by
    split_ifs with hJ
    · by_contra hne
      exact h _ (Or.inl ⟨i, rfl, hne⟩) hJ
    · rfl
  have hf : ∀ r, (if r ∈ J then w.fin r else ∅) = ∅ := fun r => by
    split_ifs with hJ
    · by_contra hne
      exact h _ (Or.inr hne) hJ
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
  · funext r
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
  · funext r
    by_cases hr : w.fin r = ∅
    · simp [hr]
    · rw [h _ (Or.inr hr)]

end Word

/-! ## `C_α` for an arbitrary history -/

section General

variable {H : Th → LayerSpec} {p q r : Cond}

/-- The conditions of `C_α`: countably determined, empty from `α` on, and each entry legal as
forced by its prefix. -/
theorem mem_Cset_iff {α : WithTop Th} :
    p ∈ Cset H α ↔ p.Small ∧ (∀ η : Th, ¬ (η : WithTop Th) < α → p η = Datum.empty) ∧
      ∀ η : Th, (η : WithTop Th) < α → p.restrict η ∈ (H η).legal (p η) := Iff.rfl

/-- Conditions of `C_α` are countably determined. -/
theorem Cset.small {α : WithTop Th} (hp : p ∈ Cset H α) : p.Small := hp.1

/-- Conditions of `C_α` are empty from `α` on. -/
theorem Cset.eq_empty {α : WithTop Th} (hp : p ∈ Cset H α) {η : Th}
    (hη : ¬ (η : WithTop Th) < α) : p η = Datum.empty := hp.2.1 η hη

/-- In a condition of `C_α` each entry below `α` is legal as forced by its prefix. -/
theorem Cset.legal {α : WithTop Th} (hp : p ∈ Cset H α) {η : Th} (hη : (η : WithTop Th) < α) :
    p.restrict η ∈ (H η).legal (p η) := hp.2.2 η hη

/-- A condition of `C_β` is its own restriction to `β`, and to every later stage. -/
theorem restrict_eq_self_of_mem {β : WithTop Th} {ζ : Th} (hp : p ∈ Cset H β)
    (h : β ≤ (ζ : WithTop Th)) : p.restrict ζ = p :=
  Cond.restrict_eq_self fun ξ hξ =>
    hp.2.1 ξ fun h' => hξ (Th.coe_lt_coe.1 (lt_of_lt_of_le h' h))

/-- Restriction maps `C_α` into `C_β`. -/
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

/-- Restriction is monotone. -/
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

/-- Restriction preserves the order. -/
theorem CLe.restrict {α : WithTop Th} {β : Th} (hβ : (β : WithTop Th) ≤ α) (h : CLe H α p q) :
    CLe H β (p.restrict β) (q.restrict β) :=
  ⟨restrict_mem_Cset h.1 hβ, restrict_mem_Cset h.2.1 hβ,
    CT.res_mono hβ (a := ⟨p, h.1⟩) (b := ⟨q, h.2.1⟩) h.2.2⟩

/-! ### Word legality -/

/-- The empty word is legal for every clique valuation. -/
theorem mem_inSWith_empty {cv : Th → Word → Set (Cond × Word)} {β : WithTop Th} (p : Cond) :
    p ∈ inSWith H cv β Word.empty :=
  ⟨Word.empty_fin, by rw [Word.supp_empty]; exact Set.empty_subset _, fun _ h => absurd rfl h,
    fun _ _ _ h => absurd (Word.restrict_empty _) h⟩

/-- The empty word is legal. -/
theorem mem_inS_empty {β : WithTop Th} (p : Cond) : p ∈ inS H β Word.empty := mem_inSWith_empty p

/-- `(p, ∅)` is a pair of `P_γ = C_γ * S_γ` for every `p ∈ C_γ`. -/
theorem pair_one_mem {γ : Th} (hp : p ∈ Cset H γ) :
    (p, Word.empty) ∈ PSet H (cliqueVal H) γ γ :=
  ⟨hp, mem_inS_empty p⟩

/-- A pair forcing a clique statement at the positive stage `ρ` is a pair of `C_{ρ+1} * S_ρ`. -/
theorem mem_PSet_of_mem_cliqueVal {ρ : Th} (h0 : ¬ ρ.IsZero) {x : Cond × Word} {w : Word}
    (h : x ∈ cliqueVal H ρ w) : x ∈ PSet H (cliqueVal H) (ρ.succ : WithTop Th) ρ := by
  rw [cliqueVal_pos H h0] at h
  obtain ⟨X, -, rfl⟩ := h
  exact X.mem

/-- The clique statement is downward closed in the condition. -/
theorem cliqueVal_mono {ρ : Th} (h0 : ¬ ρ.IsZero) {w s : Word}
    (hqp : CLe H (ρ.succ : WithTop Th) q p) (hqs : q ∈ inS H ρ s)
    (hp : (p, s) ∈ cliqueVal H ρ w) : (q, s) ∈ cliqueVal H ρ w := by
  rw [cliqueVal_pos H h0] at hp ⊢
  obtain ⟨⟨⟨p', s'⟩, hmem⟩, hX, hXv⟩ := hp
  simp only [Prod.mk.injEq] at hXv
  obtain ⟨rfl, rfl⟩ := hXv
  obtain ⟨hq, _, hle⟩ := hqp
  exact ⟨⟨(q, s'), hq, hqs⟩, (cliqueRO H (cliqueVal H) ρ w).isRegular.down hX ⟨hle, le_rfl⟩, rfl⟩

/-- Monotonicity of word legality in the condition, given it at the positive stages below `β`. -/
theorem inS_mono_of {β α : WithTop Th} (hβα : β ≤ α)
    (IH : ∀ ρ : Th, (ρ : WithTop Th) < β → ∀ (s : Word) (p q : Cond),
      CLe H (ρ.succ : WithTop Th) q p → p ∈ inS H ρ s → q ∈ inS H ρ s)
    {w : Word} (hqp : CLe H α q p) (hp : p ∈ inS H β w) : q ∈ inS H β w := by
  obtain ⟨hfin, hsupp, hRn, hR⟩ := hp
  refine ⟨hfin, hsupp, hRn, fun ρ hρ0 hρ hw => ?_⟩
  have h1 := hR ρ hρ0 hρ hw
  have hle : (ρ.succ : WithTop Th) ≤ α := le_trans (Th.succ_le_of_coe_lt hρ) hβα
  have hqp' := hqp.restrict hle
  have hpin : p.restrict ρ.succ ∈ inS H ρ (w.below ρ) := (mem_PSet_of_mem_cliqueVal hρ0 h1).2
  exact cliqueVal_mono hρ0 hqp' (IH ρ hρ _ _ _ hqp' hpin) h1

/-- Monotonicity of word legality in the condition at the stages `ρ`. -/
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

/-! ## Facts about codes used for transitivity

If a tuple `Y` on the coordinates `e` avoids every set (1) of `F`, then the formal section
`F[Y]` reads as the actual section (Lemma 2.2), so a tuple agreeing with `Y` on `e` and avoiding
`F[Y]` on the remaining coordinates avoids `F`. -/

section CodeFacts

variable {P : Type} {W : Type} (atom : W → Set P)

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

variable [Preorder P]

/-- The section step of transitivity: if `Y` on `e` avoids all sets (1) of `F` and `X` agrees
with `Y` on `e`, then `X ∉ F[Y]` gives `X ∉ F`. -/
theorem sec_avoid_le (F : ColorCode W) (e : Finset ℕ) (Y : ℕ → PtCode W) (X : ℕ → Bits P)
    (hX : ∀ i ∈ e, X i = (Y i).bits atom) :
    (memF atom (.sec F e Y) X).valᶜ ⊓ (avoidDopF atom F e (fun i => (Y i).bits atom)).val ≤
      (memF atom F X).valᶜ := by
  have hm : mergeBits e (fun i => (Y i).bits atom) X = X := funext fun i => by
    unfold mergeBits
    split_ifs with hi
    · exact (hX i hi).symm
    · rfl
  have h := val_avoidDopF_inf_memF_le atom F e Y X
  rw [hm] at h
  rw [le_compl_iff_disjoint_right, disjoint_iff_inf_le, inf_assoc]
  exact (inf_le_inf_left _ h).trans (compl_inf_self _).le

end CodeFacts

/-! ## The positive stages: transitivity -/

section PosTrans

variable {H : Th → LayerSpec} {γ : Th}

/-- Rule (ii) in pointwise form. -/
theorem forces_posRules_iff {x' x : Datum} (a : CT H γ) :
    a ⊩ posRules H γ x' x ↔ ∀ F ∈ x.colors, ∀ (ts : ℕ → Node) (ξs : ℕ → Om1),
      NewSlots x' x F.dim ts ξs → a.val ∈ forcedOne H γ
        (memF wordAtom F (fun i => codeBits (tupleCodes x' ts ξs i))).valᶜ := by
  simp only [posRules, forces_iInf, forces_forcedOneRO]

/-- At old places the stronger entry has the same codes. -/
theorem tupleCodes_eq {c b : Datum} (hst : ∀ t ∈ b.listed, ∀ ξ < b.height, c.seq t ξ = b.seq t ξ)
    {ts : ℕ → Node} {ξs : ℕ → Om1} {i : ℕ} (hp : ts i ∈ b.listed) (hξ : ξs i < b.height) :
    tupleCodes c ts ξs i = tupleCodes b ts ξs i := by
  unfold tupleCodes
  rw [hst _ hp _ hξ]

/-- A nonblank place gives a code of the entry. -/
theorem tupleCodes_mem_codes {x : Datum} {ts : ℕ → Node} {ξs : ℕ → Om1} {i : ℕ}
    (h : x.seq (ts i) (ξs i) ≠ none) : tupleCodes x ts ξs i ∈ x.codes := by
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists.1 h
  refine ⟨ts i, ξs i, ?_⟩
  unfold tupleCodes
  rw [← hy]
  rfl

/-- Splitting a finite set by a predicate. -/
theorem filter_union_filter_not' (e : Finset ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    e.filter Q ∪ e.filter (fun i => ¬ Q i) = e := by
  ext i
  simp only [Finset.mem_union, Finset.mem_filter]
  by_cases hQ : Q i <;> simp [hQ]

/-- The complement of a filter. -/
theorem sdiff_filter_eq_filter_not (e : Finset ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    e \ e.filter Q = e.filter (fun i => ¬ Q i) := by
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_filter]
  tauto

/-- §3.2「For transitivity consider two successive extensions and a tuple straddling their
intervals」: the strengthening relation at a positive stage is transitive.  The part `y` of a
tuple in the first interval avoids the projections of `F` by (ii) for the first extension; the
formal section at `y` (a color of the intermediate entry, which is closed under sections at its
own codes) is then the actual section, and (ii) for the second extension gives (2) for the
whole tuple. -/
theorem posLe_trans {D : Set Node} {x'' x' x : Datum} {p : Cond}
    (hx : p ∈ posLegal H γ D x) (hx' : p ∈ posLegal H γ D x')
    (h1 : p ∈ posLe H γ x'' x') (h2 : p ∈ posLe H γ x' x) : p ∈ posLe H γ x'' x := by
  obtain ⟨hp, a1, a2, a3, a4, a5, a6⟩ := h1
  obtain ⟨hp2, b1, b2, b3, b4, b5, b6⟩ := h2
  refine ⟨hp, b1.trans a1, b2.trans a2, fun t ht ξ hξ => ?_, b4.trans a4,
    fun t ht t' ht' hpred ξ hξ1 hξ2 => ?_, ?_⟩
  · rw [a3 t (b1 ht) ξ (lt_of_lt_of_le hξ b2), b3 t ht ξ hξ]
  · by_cases hξ : ξ < x'.height
    · rw [a3 t (b1 ht) ξ hξ, a3 t' (b1 ht') ξ hξ]
      exact b5 t ht t' ht' hpred ξ hξ1 hξ
    · exact a5 t (b1 ht) t' (b1 ht') hpred ξ (not_lt.1 hξ) hξ2
  rw [forces_posRules_iff] at a6 b6 ⊢
  obtain ⟨-, -, -, -, -, hdopx, -⟩ := hx
  obtain ⟨-, -, -, -, -, -, hsecx'⟩ := hx'
  intro F hF ts ξs hN
  have hcode : ∀ i, ts i ∈ x.listed → ξs i < x'.height →
      tupleCodes x'' ts ξs i = tupleCodes x' ts ξs i :=
    fun i ht hξ => tupleCodes_eq a3 (b1 ht) hξ
  set e1 := F.dim.filter (fun i => ξs i < x'.height) with he1_def
  set e2 := F.dim.filter (fun i => ¬ ξs i < x'.height) with he2_def
  -- the places of the tuple in the first interval are new in `x'` over `x`
  have hN1 : NewSlots x' x e1 ts ξs := by
    refine ⟨fun i hi => ?_, fun i hi i' hi' hii' =>
      hN.2 i (Finset.filter_subset _ _ hi) i' (Finset.filter_subset _ _ hi') hii'⟩
    obtain ⟨hid, hlt⟩ := Finset.mem_filter.1 hi
    obtain ⟨ht, hle, -, hne⟩ := hN.1 i hid
    refine ⟨ht, hle, hlt, ?_⟩
    rw [← a3 _ (b1 ht) _ hlt]
    exact hne
  -- the places in the second interval are new in `x''` over `x'`
  have hN2 : NewSlots x'' x' e2 ts ξs := by
    refine ⟨fun i hi => ?_, fun i hi i' hi' hii' =>
      hN.2 i (Finset.filter_subset _ _ hi) i' (Finset.filter_subset _ _ hi') hii'⟩
    obtain ⟨hid, hge⟩ := Finset.mem_filter.1 hi
    obtain ⟨ht, -, hlt, hne⟩ := hN.1 i hid
    exact ⟨b1 ht, not_lt.1 hge, hlt, hne⟩
  by_cases hA : e1 = ∅
  · -- the whole tuple lies in the second interval
    have hfe : e2 = F.dim := by
      rw [← filter_union_filter_not' F.dim (fun i => ξs i < x'.height), ← he1_def, ← he2_def,
        hA, Finset.empty_union]
    rw [hfe] at hN2
    exact a6 F (b4 hF) ts ξs hN2
  by_cases hB : e2 = ∅
  · -- the whole tuple lies in the first interval
    have hfe : e1 = F.dim := by
      rw [← filter_union_filter_not' F.dim (fun i => ξs i < x'.height), ← he1_def, ← he2_def,
        hB, Finset.union_empty]
    have hlt : ∀ i ∈ F.dim, ξs i < x'.height := fun i hi => by
      rw [← hfe] at hi
      exact (Finset.mem_filter.1 hi).2
    rw [hfe] at hN1
    have hm : memF (P := PG H γ) wordAtom F (fun i => codeBits (tupleCodes x' ts ξs i)) =
        memF wordAtom F (fun i => codeBits (tupleCodes x'' ts ξs i)) :=
      memF_congr wordAtom fun i hi => by
        simp only [hcode i (hN.1 i hi).1 (hlt i hi)]
    have := b6 F hF ts ξs hN1
    rwa [hm] at this
  -- a straddling tuple
  have he1ne : e1.Nonempty := Finset.nonempty_iff_ne_empty.2 hA
  have he1d : e1 ⊂ F.dim := by
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hB
    exact ⟨i, (Finset.mem_filter.1 hi).1, fun h => (Finset.mem_filter.1 hi).2
      (Finset.mem_filter.1 h).2⟩
  -- the codes of the first part, as a tuple of codes of the intermediate entry
  set Y : ℕ → PCode := fun i => if i ∈ e1 then tupleCodes x' ts ξs i else ⟨∅⟩ with hY_def
  have hY : Y ∈ secCodes x' e1 := by
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [hY_def]
      dsimp only
      rw [ite_eq_left hi]
      exact tupleCodes_mem_codes (hN1.1 i hi).2.2.2
    · rw [hY_def]
      dsimp only
      rw [ite_eq_right hi]
  have hsec : ColorCode.sec F e1 Y ∈ x'.colors := hsecx' F (b4 hF) e1 he1ne he1d Y hY
  -- (ii) for the first extension: `Y` avoids the projections (1) of `F`
  have hD : p ∈ forcedOne H γ (avoidDopF wordAtom F e1 (fun i => (Y i).bits wordAtom)).val := by
    rw [val_avoidDopF, mem_forcedOne_iInf hp]
    intro σ
    rw [mem_forcedOne_iInf hp]
    intro τ
    rw [mem_forcedOne_iInf hp]
    intro hστ
    have hdop := hdopx F hF e1 he1ne he1d σ τ hστ
    have h := b6 _ hdop ts ξs hN1
    have hm : memF (P := PG H γ) wordAtom (ColorCode.dop F e1 σ.toStem τ.toStem)
        (fun i => codeBits (tupleCodes x' ts ξs i)) =
        memF wordAtom (ColorCode.dop F e1 σ.toStem τ.toStem) (fun i => (Y i).bits wordAtom) :=
      memF_congr wordAtom fun i hi => by
        rw [ColorCode.dim_dop] at hi
        rw [hY_def]
        dsimp only
        rw [ite_eq_left hi]
        rfl
    rwa [hm] at h
  -- (ii) for the second extension at the intermediate color `F[Y]`
  have hsub : (ColorCode.sec F e1 Y).dim = e2 := by
    rw [ColorCode.dim_sec, he1_def, he2_def, sdiff_filter_eq_filter_not]
  have hM := a6 _ hsec ts ξs (by rw [hsub]; exact hN2)
  refine forcedOne_le (sec_avoid_le wordAtom F e1 Y _ fun i hi => ?_)
    (mem_forcedOne_inf.2 ⟨hM, hD⟩)
  obtain ⟨hid, hlt⟩ := Finset.mem_filter.1 hi
  show codeBits (tupleCodes x'' ts ξs i) = (Y i).bits wordAtom
  rw [hcode i (hN.1 i hid).1 hlt, hY_def]
  dsimp only
  rw [ite_eq_left hi]
  rfl

end PosTrans

/-- An entry has no new places over itself. -/
theorem NewSlots.not_self {x : Datum} {d : Finset ℕ} {ts : ℕ → Node} {ξs : ℕ → Om1}
    (hd : d.Nonempty) (h : NewSlots x x d ts ξs) : False := by
  obtain ⟨i, hi⟩ := hd
  exact absurd (lt_of_le_of_lt (h.1 i hi).2.1 (h.1 i hi).2.2.1) (lt_irrefl _)

/-! ## The stages of the construction -/

section Spec

variable {p q r : Cond}

/-- A prefix forcing legality lies in `C_η`. -/
theorem legal_mem_Cset {η : Th} {x : Datum} (hp : p ∈ (spec η).legal x) : p ∈ Cset spec η := by
  rw [spec_legal] at hp
  split_ifs at hp
  · exact hp.1
  · exact hp.1

/-- A prefix forcing a strengthening lies in `C_η`. -/
theorem le_mem_Cset {η : Th} {x' x : Datum} (hp : p ∈ (spec η).le x' x) : p ∈ Cset spec η := by
  rw [spec_le] at hp
  split_ifs at hp
  · exact hp
  · exact hp.1

/-- Legality of an entry is preserved by strengthening the prefix. -/
theorem legal_mono {η : Th} {x : Datum} (hqp : CLe spec η q p) (hp : p ∈ (spec η).legal x) :
    q ∈ (spec η).legal x := by
  rw [spec_legal] at hp ⊢
  split_ifs at hp ⊢
  · exact ⟨hqp.1, hp.2⟩
  · exact ⟨hqp.1, hp.2⟩

/-- The strengthening relation at a stage is preserved by strengthening the prefix. -/
theorem le_mono {η : Th} {x' x : Datum} (hqp : CLe spec η q p) (hp : p ∈ (spec η).le x' x) :
    q ∈ (spec η).le x' x := by
  rw [spec_le] at hp ⊢
  split_ifs at hp ⊢
  · exact hqp.1
  · obtain ⟨_, h1, h2, h3, h4, h5, h6⟩ := hp
    obtain ⟨hq, _, hle⟩ := hqp
    exact ⟨hq, h1, h2, h3, h4, h5, h6.mono hle⟩

/-- Missing entries are empty of height zero: the empty entry is legal at every stage. -/
theorem legal_empty {η : Th} (hp : p ∈ Cset spec η) : p ∈ (spec η).legal Datum.empty := by
  rw [spec_legal]
  split_ifs
  · exact ⟨hp, rfl⟩
  · exact ⟨hp, Datum.empty_small, Set.empty_subset _, fun _ _ _ h => (by cases h),
      fun F hF => absurd hF (Set.notMem_empty F), fun F hF => absurd hF (Set.notMem_empty F),
      fun F hF => absurd hF (Set.notMem_empty F)⟩

/-- Reflexivity at a stage. -/
theorem le_refl_of_legal {η : Th} {x : Datum} (hp : p ∈ (spec η).legal x) :
    p ∈ (spec η).le x x := by
  rw [spec_legal] at hp
  rw [spec_le]
  split_ifs at hp ⊢
  · exact hp.1
  · obtain ⟨hpC, -, -, -, hcol, -, -⟩ := hp
    refine ⟨hpC, subset_rfl, le_rfl, fun _ _ _ _ => rfl, subset_rfl,
      fun _ _ _ _ _ ζ h1 h2 => absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _), ?_⟩
    rw [forces_posRules_iff]
    intro F hF ts ξs hN
    exact (NewSlots.not_self (hcol F hF).1 hN).elim

/-- Every legal entry strengthens the empty entry. -/
theorem le_empty_of_legal {η : Th} {x : Datum} (hp : p ∈ (spec η).legal x) :
    p ∈ (spec η).le x Datum.empty := by
  rw [spec_legal] at hp
  rw [spec_le]
  split_ifs at hp ⊢
  · exact hp.1
  · refine ⟨hp.1, Set.empty_subset _, Om1.zero_le _, fun t ht => absurd ht (Set.notMem_empty t),
      Set.empty_subset _, fun t ht => absurd ht (Set.notMem_empty t), ?_⟩
    rw [forces_posRules_iff]
    intro F hF
    exact absurd hF (Set.notMem_empty F)

/-- Transitivity at a stage. -/
theorem le_trans_layer {η : Th} {x'' x' x : Datum}
    (hx : p ∈ (spec η).legal x) (hx' : p ∈ (spec η).legal x')
    (h1 : p ∈ (spec η).le x'' x') (h2 : p ∈ (spec η).le x' x) : p ∈ (spec η).le x'' x := by
  rw [spec_legal] at hx hx'
  rw [spec_le] at h1 h2 ⊢
  split_ifs at hx hx' h1 h2 ⊢
  · exact h1
  · exact posLe_trans hx hx' h1 h2

/-- `Rle` is reflexive on `C_α`. -/
theorem Rle_refl {α : WithTop Th} (hp : p ∈ Cset spec α) : Rle spec α p p :=
  fun η hη => le_refl_of_legal (hp.2.2 η hη)

/-- §3.2: `Rle` is transitive on `C_α`. -/
theorem Rle_trans {α : WithTop Th} (hp : p ∈ Cset spec α) (hq : q ∈ Cset spec α)
    (hr : r ∈ Cset spec α) (hpq : Rle spec α p q) (hqr : Rle spec α q r) : Rle spec α p r := by
  intro η hη
  have hle : (η : WithTop Th) ≤ α := hη.le
  have hpq' : CLe spec η (p.restrict η) (q.restrict η) :=
    CLe_of_Rle (restrict_mem_Cset hp hle) (restrict_mem_Cset hq hle) (Rle_restrict hle hpq)
  have hqr' : CLe spec η (q.restrict η) (r.restrict η) :=
    CLe_of_Rle (restrict_mem_Cset hq hle) (restrict_mem_Cset hr hle) (Rle_restrict hle hqr)
  exact le_trans_layer (legal_mono (hpq'.trans hqr') (hr.2.2 η hη)) (legal_mono hpq' (hq.2.2 η hη))
    (hpq η hη) (le_mono hpq' (hqr η hη))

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

/-- A strengthening in `C_α` is one step of `Rle`. -/
theorem Rle_of_CLe {α : WithTop Th} (h : CLe spec α p q) : Rle spec α p q := (CLe_iff.1 h).2.2

/-- The order of `C_α` at a positive stage below `α`: the entry of the stronger condition
strengthens that of the weaker one as forced by its prefix. -/
theorem CLe.le_at {α : WithTop Th} (h : CLe spec α p q) {η : Th} (hη : (η : WithTop Th) < α)
    (h0 : ¬ η.IsZero) : p.restrict η ∈ posLe spec η (p η) (q η) := by
  have := Rle_of_CLe h η hη
  rwa [spec_le_pos h0] at this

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

/-- `splice_mem` at the stages. -/
theorem splice_th {β : Th} (hq : q ∈ Cset spec β) :
    ∀ η : Th, β ≤ η → ∀ p : Cond, p ∈ Cset spec η → Rle spec β q (p.restrict β) →
      q.splice p β ∈ Cset spec η ∧ Rle spec η (q.splice p β) p := by
  intro η
  induction η using WellFoundedLT.induction with
  | ind η ih =>
    intro hβη p hp hqp
    exact splice_step hq (Th.coe_le_coe.2 hβη)
      (fun η' hη' hβη' => ih η' (Th.coe_lt_coe.1 hη') hβη') hp hqp

/-- §3.2「A stronger prefix may always be substituted while keeping the rest of a condition」:
replacing the prefix below `β` of `p ∈ C_α` by a stronger `q ∈ C_β` gives a condition of `C_α`
below `p`. -/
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

/-- A condition is stronger than its restriction. -/
theorem CLe_restrict_self {α : WithTop Th} {β : Th} (hβα : (β : WithTop Th) ≤ α)
    (hp : p ∈ Cset spec α) : CLe spec α p (p.restrict β) :=
  (CLe_iff_restrict hβα hp (restrict_mem_Cset hp hβα)).2 (CLe.refl (restrict_mem_Cset hp hβα))

/-- §3.2「each `C_γ` is a complete initial segment, with restriction as reduction」. -/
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

/-! ## Countable closure (§3.2) -/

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

/-- Finitely many eventually true monotone statements are eventually true together. -/
theorem Nat.exists_eventually_finset {e : Finset ℕ} {Q : ℕ → ℕ → Prop}
    (hQ : ∀ i ∈ e, ∃ n, ∀ m, n ≤ m → Q i m) (k : ℕ) : ∃ M, k ≤ M ∧ ∀ i ∈ e, Q i M := by
  induction e using Finset.induction_on generalizing k with
  | empty => exact ⟨k, le_rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | @insert a e _ ih =>
    obtain ⟨n, hn⟩ := hQ a (Finset.mem_insert_self a e)
    obtain ⟨M, hkM, hM⟩ := ih (fun i hi => hQ i (Finset.mem_insert_of_mem hi)) (max k n)
    refine ⟨M, le_trans (le_max_left _ _) hkM, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hn M (le_trans (le_max_right _ _) hkM)
    · exact hM i hi

/-- Finitely many places below the supremum of an increasing sequence of heights lie below one of
the heights. -/
theorem Om1.exists_bound {hgt : ℕ → Om1} (hmono : ∀ m n, n ≤ m → hgt n ≤ hgt m) (e : Finset ℕ)
    (ξs : ℕ → Om1) (n : ℕ) (h : ∀ i ∈ e, ξs i < Om1.sup hgt) :
    ∃ M, n ≤ M ∧ ∀ i ∈ e, ξs i < hgt M := by
  refine Nat.exists_eventually_finset (fun i hi => ?_) n
  obtain ⟨m, hm⟩ := Om1.lt_sup_iff.1 (h i hi)
  exact ⟨m, fun M hM => lt_of_lt_of_le hm (hmono _ _ hM)⟩

/-- The union of a sequence of entries: union of the listed nodes and of the colors, supremum of
the heights, the sequences taken from any member that fills the place. -/
noncomputable def Datum.iUnion (x : ℕ → Datum) : Datum where
  listed := ⋃ n, (x n).listed
  height := Om1.sup fun n => (x n).height
  seq := fun t ξ => if h : ∃ n, (x n).seq t ξ ≠ none then (x (Nat.find h)).seq t ξ else none
  colors := ⋃ n, (x n).colors

/-- The coordinatewise union of a sequence of conditions. -/
noncomputable def Cond.glb (f : ℕ → Cond) : Cond := fun η => Datum.iUnion fun n => f n η

/-- The coordinatewise union at a stage. -/
theorem Cond.glb_apply (f : ℕ → Cond) (η : Th) :
    Cond.glb f η = Datum.iUnion fun n => f n η := rfl

/-- The union of empty entries is empty. -/
theorem Datum.iUnion_empty : Datum.iUnion (fun _ => Datum.empty) = Datum.empty := by
  simp [Datum.iUnion, Datum.empty, Om1.sup_const_zero]

/-- The union of empty entries is empty. -/
theorem Datum.iUnion_of_forall {x : ℕ → Datum} (h : ∀ n, x n = Datum.empty) :
    Datum.iUnion x = Datum.empty := by
  rw [show x = fun _ => Datum.empty from funext h]
  exact Datum.iUnion_empty

/-- Restriction commutes with the coordinatewise union. -/
theorem Cond.restrict_glb (f : ℕ → Cond) (η : Th) :
    (Cond.glb f).restrict η = Cond.glb fun n => (f n).restrict η := by
  funext ξ
  by_cases h : ξ < η
  · rw [Cond.restrict_of_lt _ h]
    simp only [Cond.glb, Cond.restrict_of_lt _ h]
  · rw [Cond.restrict_of_not_lt _ h]
    simp only [Cond.glb, Cond.restrict_of_not_lt _ h]
    exact Datum.iUnion_empty.symm

/-- The union of countably many countably determined entries is countably determined. -/
theorem Datum.iUnion_small {x : ℕ → Datum} (h : ∀ n, (x n).Small) : (Datum.iUnion x).Small := by
  refine ⟨Set.countable_iUnion fun n => (h n).1, Set.countable_iUnion fun n => (h n).2.1,
    fun t ξ hne => ?_, fun t ξ y hy => ?_, fun F hF => ?_⟩
  · dsimp only [Datum.iUnion] at hne
    split_ifs at hne with hex
    · obtain ⟨h1, h2⟩ := (h (Nat.find hex)).2.2.1 t ξ hne
      exact ⟨Set.mem_iUnion.2 ⟨_, h1⟩, lt_of_lt_of_le h2 (Om1.le_sup _ _)⟩
    · exact absurd rfl hne
  · dsimp only [Datum.iUnion] at hy
    split_ifs at hy with hex
    exact (h (Nat.find hex)).2.2.2.1 t ξ y hy
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hF
    exact (h n).2.2.2.2 F hn

/-- The coordinatewise union of countably determined conditions is countably determined. -/
theorem Cond.glb_small {f : ℕ → Cond} (h : ∀ n, (f n).Small) : (Cond.glb f).Small := by
  refine ⟨(Set.countable_iUnion fun n => (h n).1).mono fun ξ hξ => ?_, fun ξ =>
    Datum.iUnion_small fun n => (h n).2 ξ⟩
  by_contra hc
  simp only [Set.mem_iUnion, not_exists] at hc
  exact hξ (Datum.iUnion_of_forall fun n => not_not.1 (hc n))

/-- In a descending sequence a filled place has the same value in every member listing it below
its height. -/
theorem Datum.seq_coh {x : ℕ → Datum} (hs : ∀ n, (x n).Small)
    (hc : ∀ m n, n ≤ m → ∀ t ∈ (x n).listed, ∀ ξ < (x n).height,
      (x m).seq t ξ = (x n).seq t ξ)
    {m n : ℕ} {t : Node} {ξ : Om1} (hm : (x m).seq t ξ ≠ none) (ht : t ∈ (x n).listed)
    (hξ : ξ < (x n).height) : (x n).seq t ξ = (x m).seq t ξ := by
  obtain ⟨htm, hξm⟩ := (hs m).2.2.1 t ξ hm
  rw [← hc (max m n) n (le_max_right _ _) t ht ξ hξ,
    hc (max m n) m (le_max_left _ _) t htm ξ hξm]

/-- The sequences of the union of a descending sequence are those of its members. -/
theorem Datum.iUnion_seq_eq {x : ℕ → Datum} (hs : ∀ n, (x n).Small)
    (hc : ∀ m n, n ≤ m → ∀ t ∈ (x n).listed, ∀ ξ < (x n).height,
      (x m).seq t ξ = (x n).seq t ξ)
    {n : ℕ} {t : Node} {ξ : Om1} (ht : t ∈ (x n).listed) (hξ : ξ < (x n).height) :
    (Datum.iUnion x).seq t ξ = (x n).seq t ξ := by
  dsimp only [Datum.iUnion]
  split_ifs with hex
  · exact (Datum.seq_coh hs hc (Nat.find_spec hex) ht hξ).symm
  · by_contra hne
    exact hex ⟨n, fun h => hne h.symm⟩

/-- A code of the union of a descending sequence is a code of all later members. -/
theorem Datum.iUnion_codes {x : ℕ → Datum} (hs : ∀ n, (x n).Small)
    (hc : ∀ m n, n ≤ m → ∀ t ∈ (x n).listed, ∀ ξ < (x n).height,
      (x m).seq t ξ = (x n).seq t ξ)
    {y : PCode} (hy : y ∈ (Datum.iUnion x).codes) : ∃ n, ∀ m, n ≤ m → y ∈ (x m).codes := by
  obtain ⟨t, ξ, hy⟩ := hy
  dsimp only [Datum.iUnion] at hy
  split_ifs at hy with hex
  refine ⟨Nat.find hex, fun m hm => ⟨t, ξ, ?_⟩⟩
  obtain ⟨ht, hξ⟩ := (hs (Nat.find hex)).2.2.1 t ξ (by rw [hy]; exact Option.some_ne_none y)
  rw [hc m _ hm t ht ξ hξ]
  exact hy

/-- The combinatorial part of a descending sequence of entries. -/
def DDesc (X : ℕ → Datum) : Prop :=
  ∀ m n, n ≤ m → (X n).listed ⊆ (X m).listed ∧ (X n).height ≤ (X m).height ∧
    (∀ t ∈ (X n).listed, ∀ ξ < (X n).height, (X m).seq t ξ = (X n).seq t ξ) ∧
    (X n).colors ⊆ (X m).colors

/-- A descending sequence of entries in the order of a positive stage. -/
theorem DDesc.of_posLe {H : Th → LayerSpec} {γ : Th} {x : ℕ → Datum} {Q : ℕ → Cond}
    (h : ∀ m n, n ≤ m → Q m ∈ posLe H γ (x m) (x n)) : DDesc x := by
  intro m n hnm
  obtain ⟨_, h1, h2, h3, h4, _⟩ := h m n hnm
  exact ⟨h1, h2, h3, h4⟩

/-- A descending sequence of legal entries with a common prefix: the union is legal and is a lower
bound (§3.2「any finite tuple in an extension test already occurs at a finite step … The same
finiteness gives closure of the union of the color sets」). -/
theorem posLe_iUnion {H : Th → LayerSpec} {γ : Th} {D : Set Node} {x : ℕ → Datum} {P : Cond}
    (hl : ∀ n, P ∈ posLegal H γ D (x n)) (hle : ∀ m n, n ≤ m → P ∈ posLe H γ (x m) (x n)) :
    P ∈ posLegal H γ D (Datum.iUnion x) ∧ ∀ n, P ∈ posLe H γ (Datum.iUnion x) (x n) := by
  have hs : ∀ n, (x n).Small := fun n => (hl n).2.1
  have hd : DDesc x := DDesc.of_posLe hle
  have hc : ∀ m n, n ≤ m → ∀ t ∈ (x n).listed, ∀ ξ < (x n).height,
      (x m).seq t ξ = (x n).seq t ξ := fun m n h => (hd m n h).2.2.1
  have hP : P ∈ Cset H γ := (hl 0).1
  have hst : ∀ M t ξ, t ∈ (x M).listed → ξ < (x M).height →
      (Datum.iUnion x).seq t ξ = (x M).seq t ξ :=
    fun M t ξ ht hξ => Datum.iUnion_seq_eq hs hc ht hξ
  have hmono : ∀ m k, k ≤ m → (x k).height ≤ (x m).height := fun m k h => (hd m k h).2.1
  refine ⟨⟨hP, Datum.iUnion_small hs, Set.iUnion_subset fun n => (hl n).2.2.1, ?_, ?_, ?_, ?_⟩,
    fun n => ?_⟩
  · intro t ξ y hy
    dsimp only [Datum.iUnion] at hy
    split_ifs at hy with hex
    exact (hl (Nat.find hex)).2.2.2.1 t ξ y hy
  · intro F hF
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hF
    exact (hl n).2.2.2.2.1 F hn
  · intro F hF e he hed σ τ hστ
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hF
    exact Set.mem_iUnion.2 ⟨n, (hl n).2.2.2.2.2.1 F hn e he hed σ τ hστ⟩
  · intro F hF e he hed y hy
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hF
    obtain ⟨M, hkM, hM⟩ := Nat.exists_eventually_finset
      (Q := fun i m => y i ∈ (x m).codes)
      (fun i hi => Datum.iUnion_codes hs hc (hy.1 i hi)) k
    exact Set.mem_iUnion.2 ⟨M, (hl M).2.2.2.2.2.2 F ((hd M k hkM).2.2.2 hk) e he hed y
      ⟨hM, hy.2⟩⟩
  refine ⟨hP, Set.subset_iUnion (fun n => (x n).listed) n, Om1.le_sup _ n,
    fun t ht ξ hξ => hst n t ξ ht hξ, Set.subset_iUnion (fun n => (x n).colors) n,
    fun t ht t' ht' hpred ξ hξ1 hξ2 => ?_, ?_⟩
  · obtain ⟨m, hm⟩ := Om1.lt_sup_iff.1 hξ2
    have hnM : n ≤ max m n := le_max_right _ _
    have hgt : ξ < (x (max m n)).height := lt_of_lt_of_le hm (hmono _ _ (le_max_left _ _))
    have hlist := (hd _ _ hnM).1
    rw [hst _ t ξ (hlist ht) hgt, hst _ t' ξ (hlist ht') hgt]
    exact (hle _ _ hnM).2.2.2.2.2.1 t ht t' ht' hpred ξ hξ1 hgt
  rw [forces_posRules_iff]
  intro F hF ts ξs hN
  obtain ⟨M, hnM, hM⟩ := Om1.exists_bound hmono F.dim ξs n fun i hi => (hN.1 i hi).2.2.1
  have hlM : ∀ i ∈ F.dim, ts i ∈ (x M).listed := fun i hi => (hd M n hnM).1 (hN.1 i hi).1
  have hN' : NewSlots (x M) (x n) F.dim ts ξs := by
    refine ⟨fun i hi => ⟨(hN.1 i hi).1, (hN.1 i hi).2.1, hM i hi, ?_⟩, hN.2⟩
    rw [← hst M _ _ (hlM i hi) (hM i hi)]
    exact (hN.1 i hi).2.2.2
  have h := ((forces_posRules_iff _).1 (hle M n hnM).2.2.2.2.2.2) F hF ts ξs hN'
  have hm : memF (P := PG H γ) wordAtom F (fun i => codeBits (tupleCodes (x M) ts ξs i)) =
      memF wordAtom F (fun i => codeBits (tupleCodes (Datum.iUnion x) ts ξs i)) :=
    memF_congr wordAtom fun i hi => by
      simp only [tupleCodes, hst M _ _ (hlM i hi) (hM i hi)]
  rwa [hm] at h

/-- The union of a descending sequence of entries is the greatest lower bound. -/
theorem posLe_iUnion_greatest {H : Th → LayerSpec} {γ : Th} {x : ℕ → Datum} {y : Datum}
    {P : Cond} {Q : ℕ → Cond} (hs : ∀ n, (x n).Small)
    (hseq : ∀ m n, n ≤ m → Q m ∈ posLe H γ (x m) (x n))
    (hle : ∀ n, P ∈ posLe H γ y (x n)) : P ∈ posLe H γ y (Datum.iUnion x) := by
  have hd := DDesc.of_posLe hseq
  have hc : ∀ m n, n ≤ m → ∀ t ∈ (x n).listed, ∀ ξ < (x n).height,
      (x m).seq t ξ = (x n).seq t ξ := fun m n h => (hd m n h).2.2.1
  refine ⟨(hle 0).1, Set.iUnion_subset fun n => (hle n).2.1, Om1.sup_le fun n => (hle n).2.2.1,
    fun t ht ξ hξ => ?_, Set.iUnion_subset fun n => (hle n).2.2.2.2.1,
    fun t ht t' ht' hpred ξ hξ1 hξ2 => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 ht
    obtain ⟨m, hm⟩ := Om1.lt_sup_iff.1 hξ
    have htM : t ∈ (x (max k m)).listed := (hd _ _ (le_max_left k m)).1 hk
    have hξM : ξ < (x (max k m)).height := lt_of_lt_of_le hm (hd _ _ (le_max_right k m)).2.1
    rw [(hle (max k m)).2.2.2.1 t htM ξ hξM]
    exact (Datum.iUnion_seq_eq hs hc htM hξM).symm
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 ht
    obtain ⟨k', hk'⟩ := Set.mem_iUnion.1 ht'
    have h1 : t ∈ (x (max k k')).listed := (hd _ _ (le_max_left k k')).1 hk
    have h2 : t' ∈ (x (max k k')).listed := (hd _ _ (le_max_right k k')).1 hk'
    exact (hle (max k k')).2.2.2.2.2.1 t h1 t' h2 hpred ξ (le_trans (Om1.le_sup _ _) hξ1) hξ2
  · rw [forces_posRules_iff]
    intro F hF ts ξs hN
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hF
    obtain ⟨M, hkM, hM⟩ := Nat.exists_eventually_finset
      (Q := fun i m => ts i ∈ (x m).listed) (fun i hi => by
        obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hN.1 i hi).1
        exact ⟨n, fun m hm => (hd m n hm).1 hn⟩) k
    have hN' : NewSlots y (x M) F.dim ts ξs :=
      ⟨fun i hi => ⟨hM i hi, le_trans (Om1.le_sup _ M) (hN.1 i hi).2.1, (hN.1 i hi).2.2⟩, hN.2⟩
    exact ((forces_posRules_iff _).1 (hle M).2.2.2.2.2.2) F ((hd M k hkM).2.2.2 hk) ts ξs hN'

section SpecGlb

variable {p q r : Cond}

/-- At one stage of the construction: the union of a descending sequence of legal entries with a
common prefix is legal and is a lower bound. -/
theorem layer_iUnion {η : Th} {x : ℕ → Datum} {P : Cond}
    (hl : ∀ n, P ∈ (spec η).legal (x n)) (hle : ∀ m n, n ≤ m → P ∈ (spec η).le (x m) (x n)) :
    P ∈ (spec η).legal (Datum.iUnion x) ∧ ∀ n, P ∈ (spec η).le (Datum.iUnion x) (x n) := by
  by_cases h0 : η.IsZero
  · simp only [spec_legal, spec_le, h0, ite_true, Set.mem_ofPred_eq] at hl hle ⊢
    exact ⟨⟨(hl 0).1, Datum.iUnion_of_forall fun n => (hl n).2⟩, fun _ => (hl 0).1⟩
  · simp only [spec_legal_pos h0, spec_le_pos h0] at hl hle ⊢
    exact posLe_iUnion hl hle

/-- At one stage of the construction: the union of a descending sequence is the greatest lower
bound. -/
theorem layer_iUnion_greatest {η : Th} {x : ℕ → Datum} {y : Datum} {P : Cond} {Q : ℕ → Cond}
    (hl : ∀ n, Q n ∈ (spec η).legal (x n)) (hseq : ∀ m n, n ≤ m → Q m ∈ (spec η).le (x m) (x n))
    (hle : ∀ n, P ∈ (spec η).le y (x n)) : P ∈ (spec η).le y (Datum.iUnion x) := by
  by_cases h0 : η.IsZero
  · simp only [spec_le, h0, ite_true] at hle ⊢
    exact hle 0
  · simp only [spec_legal_pos h0, spec_le_pos h0] at hl hseq hle ⊢
    exact posLe_iUnion_greatest (fun n => (hl n).2.1) hseq hle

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
  exact Datum.iUnion_of_forall fun n => (hf n).2.1 η hη

/-- `glb_mem` at the stages. -/
theorem glb_th : ∀ η : Th, ∀ f : ℕ → Cond, (∀ n, f n ∈ Cset spec η) →
    (∀ m n, n ≤ m → Rle spec η (f m) (f n)) →
      Cond.glb f ∈ Cset spec η ∧ ∀ n, Rle spec η (Cond.glb f) (f n) := by
  intro η
  induction η using WellFoundedLT.induction with
  | ind η ih => exact glb_step fun η' hη' => ih η' (Th.coe_lt_coe.1 hη')

/-- §3.2「The coordinatewise union of a decreasing `ω`-sequence is its greatest lower bound」:
the union is a lower bound. -/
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

/-- The coordinatewise union of a sequence descending step by step in `C_α` lies in `C_α` and is
a lower bound. -/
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

/-- The coordinatewise union is a lower bound. -/
theorem CT.glb_le {α : WithTop Th} (f : ℕ → CT spec α) (hf : ∀ n, f (n + 1) ≤ f n) (n : ℕ) :
    CT.glb f hf ≤ f n :=
  ct_le_iff.2 ((glb_mem _ (fun n => (f n).mem)
    (Rle_of_succ (fun n => (f n).mem) fun n => ct_le_iff.1 (hf n))).2 n)

/-- The coordinatewise union is the greatest lower bound. -/
theorem CT.le_glb {α : WithTop Th} (f : ℕ → CT spec α) (hf : ∀ n, f (n + 1) ≤ f n)
    {a : CT spec α} (ha : ∀ n, a ≤ f n) : a ≤ CT.glb f hf :=
  ct_le_iff.2 (glb_greatest _ (fun n => (f n).mem)
    (Rle_of_succ (fun n => (f n).mem) fun n => ct_le_iff.1 (hf n)) fun n => ct_le_iff.1 (ha n))

/-- Every `C_α` is countably closed. -/
theorem countablyClosed_C (α : WithTop Th) : CountablyClosed (C α) :=
  fun f hf => ⟨CT.glb f hf, CT.glb_le f hf⟩

end SpecGlb

/-! ## Word legality -/

section Words

variable {H : Th → LayerSpec} {p : Cond}

/-- Weaker words of words with finite support have finite support. -/
theorem Word.fin_of_ge {w v : Word} (hvw : w ≤ v) (hw : w.Fin) : v.Fin := by
  refine ⟨hw.1.subset fun i hi => ?_, hw.2.subset fun r hr => ?_⟩
  · intro hwi
    have h := hvw.1 i
    rw [hwi] at h
    exact hi (List.prefix_nil.1 h)
  · intro hw'
    exact hr (Finset.subset_empty.1 (hw' ▸ hvw.2 r))

/-- A weaker word uses fewer nodes. -/
theorem Word.supp_subset_of_ge {w v : Word} (hvw : w ≤ v) : v.supp ⊆ w.supp := by
  rintro n (⟨i, rfl, hi⟩ | hk)
  · refine Or.inl ⟨i, rfl, fun hwi => hi ?_⟩
    have h := hvw.1 i
    rw [hwi] at h
    exact List.prefix_nil.1 h
  · exact Or.inr fun hw' => hk (Finset.subset_empty.1 (hw' ▸ hvw.2 n))

/-- A word using a node of the restricting set has a nonempty restriction. -/
theorem Word.restrict_ne_empty {w : Word} {J : Set Node} {n : Node} (hn : n ∈ w.supp)
    (hJ : n ∈ J) : w.restrict J ≠ Word.empty := by
  intro h
  rcases hn with ⟨i, rfl, hi⟩ | hk
  · have := congrArg (fun v : Word => v.str i) h
    simp only [Word.restrict, Word.empty, ite_eq_left hJ] at this
    exact hi this
  · have := congrArg (fun v : Word => v.fin n) h
    simp only [Word.restrict, Word.empty, ite_eq_left hJ] at this
    exact hk this

/-- `D_{<β} ⊆ D_{<β'}` for `β ≤ β'`. -/
theorem nodesBelow_mono {β β' : WithTop Th} (h : β ≤ β') : nodesBelow H β ⊆ nodesBelow H β' :=
  fun _ ⟨η, hη, hn⟩ => ⟨η, lt_of_lt_of_le hη h, hn⟩

/-- The clique statement at `ρ` only reads the finite sets written at `ρ`. -/
theorem cliqueRO_congr_word {cv : Th → Word → Set (Cond × Word)} {ρ : Th} {w w' : Word}
    (h : ∀ r, r.layer = ρ → w.fin r = w'.fin r) :
    cliqueRO H cv ρ w = cliqueRO H cv ρ w' := by
  unfold cliqueRO
  refine iInf_congr fun r => iInf_congr fun hr => ?_
  rw [h r hr]

/-- Writing fewer indices weakens the clique statement. -/
theorem cliqueRO_anti {cv : Th → Word → Set (Cond × Word)} {ρ : Th} {w v : Word}
    (h : ∀ r, r.layer = ρ → v.fin r ⊆ w.fin r) :
    cliqueRO H cv ρ w ≤ cliqueRO H cv ρ v := by
  unfold cliqueRO
  refine iInf_mono fun r => iInf_mono fun hr => inf_le_inf ?_ ?_
  · exact le_iInf₂ fun ξ hξ => iInf₂_le_of_le ξ (h r hr hξ) le_rfl
  · exact le_iInf₂ fun ξ hξ => le_iInf₂ fun ξ' hξ' =>
      iInf₂_le_of_le ξ (h r hr hξ) (iInf₂_le_of_le ξ' (h r hr hξ') le_rfl)

/-- The clique statement at `ρ` only reads the finite sets written at `ρ`. -/
theorem cliqueVal_congr_word {ρ : Th} {w w' : Word}
    (h : ∀ r, r.layer = ρ → w.fin r = w'.fin r) : cliqueVal H ρ w = cliqueVal H ρ w' := by
  rw [cliqueVal_eq, cliqueVal_eq, cliqueRO_congr_word h]

/-- Writing fewer indices weakens the clique statement. -/
theorem cliqueVal_anti {ρ : Th} {w v : Word} (h : ∀ r, r.layer = ρ → v.fin r ⊆ w.fin r) :
    cliqueVal H ρ w ⊆ cliqueVal H ρ v := by
  rw [cliqueVal_eq, cliqueVal_eq]
  split_ifs
  · exact subset_rfl
  · exact Set.image_mono (cliqueRO_anti h)

/-- Word legality is inherited by a weaker word whose earlier part is unchanged at every positive
stage where it writes something. -/
theorem inS_of_ge {β : WithTop Th} {w v : Word} (hvw : w ≤ v)
    (hbelow : ∀ ρ : Th, ¬ ρ.IsZero → (ρ : WithTop Th) < β → v.atLayer ρ ≠ Word.empty →
      v.below ρ = w.below ρ)
    (hp : p ∈ inS H β w) : p ∈ inS H β v := by
  obtain ⟨hfin, hsupp, hRn, hR⟩ := hp
  refine ⟨Word.fin_of_ge hvw hfin, (Word.supp_subset_of_ge hvw).trans hsupp,
    fun r hrn => hRn r fun hw => hrn (Finset.subset_empty.1 (hw ▸ hvw.2 r)),
    fun ρ hρ0 hρ hv => ?_⟩
  obtain ⟨n, hn, hnJ⟩ := Word.exists_mem_supp_of_restrict_ne hv
  have hw : w.atLayer ρ ≠ Word.empty :=
    Word.restrict_ne_empty (Word.supp_subset_of_ge hvw hn) hnJ
  rw [hbelow ρ hρ0 hρ hv]
  exact cliqueVal_anti (fun r _ => hvw.2 r) (hR ρ hρ0 hρ hw)

/-- `β ≤ β'`: legality in `S_β` is legality in `S_β'`. -/
theorem inS_mono_level {β β' : WithTop Th} (hββ' : β ≤ β') {w : Word}
    (hp : p ∈ inS spec β w) : p ∈ inS spec β' w := by
  obtain ⟨hfin, hsupp, hRn, hR⟩ := hp
  refine ⟨hfin, hsupp.trans (nodesBelow_mono hββ'), hRn, fun ρ hρ0 _ hw => ?_⟩
  obtain ⟨n, hn, hnJ⟩ := Word.exists_mem_supp_of_restrict_ne hw
  obtain ⟨η, hη, hnη⟩ := hsupp hn
  have hl : n.layer = η := layer_of_mem_spec_nodes hnη
  have hρ : (ρ : WithTop Th) < β := by
    have : n.layer = ρ := hnJ
    rw [← this, hl]
    exact hη
  exact hR ρ hρ0 hρ hw

/-- `β ≤ β'`: a word supported below `β` that is legal in `S_β'` is legal in `S_β`. -/
theorem inS_of_mono_level {β β' : WithTop Th} (hββ' : β ≤ β') {w : Word}
    (hsupp : w.supp ⊆ nodesBelow H β) (hp : p ∈ inS H β' w) : p ∈ inS H β w := by
  obtain ⟨hfin, -, hRn, hR⟩ := hp
  exact ⟨hfin, hsupp, hRn, fun ρ hρ0 hρ hw => hR ρ hρ0 (lt_of_lt_of_le hρ hββ') hw⟩

/-- The restriction of a legal word to the stages below `ζ` is legal in `S_ζ`. -/
theorem inS_below {β : WithTop Th} {ζ : Th} (hζ : (ζ : WithTop Th) ≤ β) {w : Word}
    (hp : p ∈ inS spec β w) : p ∈ inS spec ζ (w.below ζ) := by
  obtain ⟨hfin, hsupp, hRn, hR⟩ := hp
  refine ⟨Word.fin_restrict hfin _, fun n hn => ?_, fun r hrk => ?_, fun ρ hρ0 hρ hw => ?_⟩
  · obtain ⟨hnw, hnJ⟩ := Word.supp_restrict_subset w _ hn
    have hnJ' : n.layer < ζ := hnJ
    exact mem_nodesBelow_spec.2 ⟨Th.coe_lt_coe.2 hnJ', (mem_nodesBelow_spec.1 (hsupp hnw)).2⟩
  · refine hRn r fun h => hrk ?_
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
    rw [hbl, cliqueVal_congr_word (w' := w) fun r hr => ?_]
    · exact hR ρ hρ0 (lt_of_lt_of_le hρ hζ) hw
    · simp only [Word.below, Word.restrict]
      exact ite_eq_left (show r ∈ {n : Node | n.layer < ζ} from
        (show r.layer < ζ by rw [hr]; exact hρζ))

end Words

/-! ## The nodes used by a condition -/

section Nodes

variable {p : Cond}

/-- At a positive stage below `α` the entry of a condition of `C_α` is legal as forced by its
prefix. -/
theorem Cset.legal_pos {α : WithTop Th} (hp : p ∈ Cset spec α) {η : Th}
    (hη : (η : WithTop Th) < α) (h0 : ¬ η.IsZero) :
    p.restrict η ∈ posLegal spec η (spec η).nodes (p η) := by
  have h := hp.2.2 η hη
  rwa [spec_legal_pos h0] at h

/-- At a positive stage a condition lists nodes of that stage, writes codes supported by the
predecessors of each node (hence by earlier nodes) and has colors on earlier nodes (§3.2). -/
theorem Cset.nodes_pos {α : WithTop Th} (hp : p ∈ Cset spec α) {η : Th}
    (hη : (η : WithTop Th) < α) (h0 : ¬ η.IsZero) :
    (p η).listed ⊆ (spec η).nodes ∧
      (∀ t ξ y, (p η).seq t ξ = some y → t ∈ (p η).listed ∧ ξ < (p η).height ∧
        y.nodes ⊆ t.pred ∧ y.nodes ⊆ nodesBelow spec η) ∧
      ∀ F ∈ (p η).colors, F.dim.Nonempty ∧ F.nodes ⊆ nodesBelow spec η := by
  obtain ⟨_, hsmall, hlist, hcode, hcol, -, -⟩ := Cset.legal_pos hp hη h0
  refine ⟨hlist, fun t ξ y hy => ?_, hcol⟩
  obtain ⟨ht, hξ⟩ := hsmall.2.2.1 t ξ (by rw [hy]; exact Option.some_ne_none y)
  exact ⟨ht, hξ, hcode t ξ y hy,
    (hcode t ξ y hy).trans (pred_subset_of_mem_spec_nodes (hlist ht))⟩

/-- At stage `0` a condition is empty. -/
theorem Cset.eq_empty_zero {α : WithTop Th} (hp : p ∈ Cset spec α) : p Th.zero = Datum.empty := by
  by_cases hη : (Th.zero : WithTop Th) < α
  · have h := hp.2.2 Th.zero hη
    rw [spec_legal_zero] at h
    exact h.2
  · exact hp.2.1 Th.zero hη

/-- A condition is empty at every stage `0`. -/
theorem Cset.eq_empty_of_isZero {α : WithTop Th} (hp : p ∈ Cset spec α) {η : Th}
    (h0 : η.IsZero) : p η = Datum.empty := by
  rw [Th.isZero_iff] at h0
  subst h0
  exact Cset.eq_empty_zero hp

end Nodes

end

end OCA
