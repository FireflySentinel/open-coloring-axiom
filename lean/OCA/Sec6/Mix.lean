import OCA.Construction.API
import OCA.Codes.Eval
import OCA.Forcing.Names

/-!
# PROOF.md §6: mixing point codes along an antichain of words

Lemma 7 picks, in `V[H]`, a countable maximal antichain `(a_k)` of `S[I]` and for each `k` an
active entry `(p_k, s_k, y_k)` of the table with `a_k ≤ s_k` forcing that `y_k` avoids the given
colors.  The point code `mixCode a y` has the entries of each `y_k` with their words merged with
`a_k`; it reads as `y_k` in every filter meeting `a_k` (and no other `a_l`).  Here we prove the
resulting forcing statement (`forcedOne_mix`).
-/

namespace OCA

open Classical

noncomputable section

namespace Sec6

/-! ## Merging comparable words -/

theorem Word.comparable_of_le {w v s : Word} (hw : s ≤ w) (hv : s ≤ v) : Word.Comparable w v :=
  fun i => List.prefix_or_prefix_of_prefix ((Word.le_def.1 hw).1 i) ((Word.le_def.1 hv).1 i)

theorem Word.le_merge_iff {w v s : Word} (hc : Word.Comparable w v) :
    s ≤ Word.merge w v ↔ s ≤ w ∧ s ≤ v := by
  constructor
  · intro h
    have h1 := (Word.le_def.1 h).1
    have h2 := (Word.le_def.1 h).2
    refine ⟨Word.le_def.2 ⟨fun i => ?_, fun r n => ?_⟩, Word.le_def.2 ⟨fun i => ?_, fun r n => ?_⟩⟩
    · have hi := h1 i
      simp only [Word.merge] at hi
      split_ifs at hi with hvw
      · exact hi
      · rcases hc i with h' | h'
        · exact h'.trans hi
        · exact absurd h' hvw
    · exact Finset.subset_union_left.trans (h2 r n)
    · have hi := h1 i
      simp only [Word.merge] at hi
      split_ifs at hi with hvw
      · exact hvw.trans hi
      · exact hi
    · exact Finset.subset_union_right.trans (h2 r n)
  · rintro ⟨hw, hv⟩
    refine Word.le_def.2 ⟨fun i => ?_, fun r n => ?_⟩
    · simp only [Word.merge]
      split_ifs
      · exact (Word.le_def.1 hw).1 i
      · exact (Word.le_def.1 hv).1 i
    · exact Finset.union_subset ((Word.le_def.1 hw).2 r n) ((Word.le_def.1 hv).2 r n)

theorem Word.merge_le_left {w v : Word} (hc : Word.Comparable w v) : Word.merge w v ≤ w :=
  ((Word.le_merge_iff hc).1 le_rfl).1

theorem Word.merge_le_right {w v : Word} (hc : Word.Comparable w v) : Word.merge w v ≤ v :=
  ((Word.le_merge_iff hc).1 le_rfl).2

theorem Word.Fin.merge {w v : Word} (hw : w.Fin) (hv : v.Fin) : (Word.merge w v).Fin := by
  refine ⟨(hw.1.union hv.1).subset fun i hi => ?_, (hw.2.union hv.2).subset fun rn hrn => ?_⟩
  · simp only [Set.mem_ofPred_eq, Word.merge] at hi
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    split_ifs at hi
    · exact Or.inl hi
    · exact Or.inr hi
  · simp only [Set.mem_ofPred_eq, Word.merge] at hrn
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_contra hn
    push Not at hn
    exact hrn (by rw [hn.1, hn.2, Finset.empty_union])

theorem Word.supp_merge_subset (w v : Word) : (Word.merge w v).supp ⊆ w.supp ∪ v.supp := by
  rintro n (⟨i, rfl, hi⟩ | ⟨k, hk⟩)
  · simp only [Word.merge] at hi
    split_ifs at hi
    · exact Or.inl (Or.inl ⟨i, rfl, hi⟩)
    · exact Or.inr (Or.inl ⟨i, rfl, hi⟩)
  · simp only [Word.merge] at hk
    by_cases h : w.fin n k = ∅
    · rw [h, Finset.empty_union] at hk
      exact Or.inr (Or.inr ⟨k, hk⟩)
    · exact Or.inl (Or.inr ⟨k, h⟩)

/-! ## The mixed code -/

/-- The entries of `y k`, with words merged with `a k` (only comparable words are kept; the others
are incompatible with `a k` anyway). -/
def mixCode (a : ℕ → Word) (y : ℕ → PCode) : PCode :=
  ⟨{e | ∃ k w, (e.1, e.2.1, w) ∈ (y k).entries ∧ Word.Comparable w (a k) ∧
      e.2.2 = Word.merge w (a k)}⟩

theorem mixCode_ctbl {a : ℕ → Word} {y : ℕ → PCode} (hy : ∀ k, (y k).Ctbl) :
    (mixCode a y).Ctbl := by
  refine (Set.countable_iUnion fun k => (hy k).image
    (fun e : ℕ × Bool × Word => (e.1, e.2.1, Word.merge e.2.2 (a k)))).mono ?_
  rintro ⟨n, b, w'⟩ ⟨k, w, hw, -, hw'⟩
  simp only at hw'
  subst hw'
  exact Set.mem_iUnion.2 ⟨k, ⟨(n, b, w), hw, rfl⟩⟩

theorem mixCode_words {a : ℕ → Word} {y : ℕ → PCode} {w' : Word} (hw' : w' ∈ (mixCode a y).words) :
    ∃ k, ∃ w ∈ (y k).words, w' = Word.merge w (a k) := by
  obtain ⟨n, b, k, w, hw, -, hw'⟩ := hw'
  exact ⟨k, w, ⟨n, b, hw⟩, hw'⟩

theorem mixCode_words_fin {a : ℕ → Word} {y : ℕ → PCode} (ha : ∀ k, (a k).Fin)
    (hy : ∀ k, ∀ w ∈ (y k).words, w.Fin) : ∀ w ∈ (mixCode a y).words, w.Fin := by
  intro w' hw'
  obtain ⟨k, w, hw, rfl⟩ := mixCode_words hw'
  exact Word.Fin.merge (hy k w hw) (ha k)

theorem mixCode_nodes {a : ℕ → Word} {y : ℕ → PCode} {J : Set Node} (ha : ∀ k, (a k).supp ⊆ J)
    (hy : ∀ k, (y k).nodes ⊆ J) : (mixCode a y).nodes ⊆ J := by
  intro n hn
  obtain ⟨w', hw', hn⟩ := Set.mem_iUnion₂.1 hn
  obtain ⟨k, w, hw, rfl⟩ := mixCode_words hw'
  rcases Word.supp_merge_subset w (a k) hn with h | h
  · exact hy k (Set.mem_iUnion₂.2 ⟨w, hw, h⟩)
  · exact ha k h

/-! ## Reading the mixed code in a filter -/

section Filter

variable {H : Th → LayerSpec} {cv : Th → Word → Set (Cond × Word)} {α β : WithTop Th}

theorem wordAtom_merge {w v : Word} (hc : Word.Comparable w v) :
    (wordAtom (Word.merge w v) : Set (PT H cv α β)) = wordAtom w ∩ wordAtom v := by
  ext x
  simp only [wordAtom, Set.mem_ofPred_eq, Set.mem_inter_iff]
  exact Word.le_merge_iff hc

theorem mem_codeBits {y : PCode} {n : ℕ} {b : Bool} {c : PT H cv α β} :
    c ∈ (codeBits y n b : Set (PT H cv α β)) ↔ ∃ w, (n, b, w) ∈ y.entries ∧ c.val.2 ≤ w := by
  simp only [codeBits, PtCode.bits, Set.mem_iUnion₂, wordAtom, Set.mem_ofPred_eq]
  exact ⟨fun ⟨w, hw, hc⟩ => ⟨w, hw, hc⟩, fun ⟨w, hw, hc⟩ => ⟨w, hw, hc⟩⟩

/-- In a filter meeting `a k₀` and no other `a l`, the bits of the mixed code are those of
`y k₀`. -/
theorem mix_bits_iff {G : Set (PT H cv α β)} (hG : IsFilterP G) {a : ℕ → Word} {y : ℕ → PCode}
    {k₀ : ℕ} (hk₀ : (G ∩ wordAtom (a k₀)).Nonempty)
    (hoth : ∀ l, (G ∩ wordAtom (a l)).Nonempty → y l = y k₀) (n : ℕ) (b : Bool) :
    (G ∩ codeBits (mixCode a y) n b).Nonempty ↔ (G ∩ codeBits (y k₀) n b).Nonempty := by
  constructor
  · rintro ⟨c, hcG, hc⟩
    obtain ⟨w', ⟨k, w, hw, hcmp, hw'⟩, hcw'⟩ := mem_codeBits.1 hc
    simp only at hw'
    subst hw'
    have hcw : c.val.2 ≤ w ∧ c.val.2 ≤ a k := (Word.le_merge_iff hcmp).1 hcw'
    have hk : y k = y k₀ := hoth k ⟨c, hcG, hcw.2⟩
    rw [hk] at hw
    exact ⟨c, hcG, mem_codeBits.2 ⟨w, hw, hcw.1⟩⟩
  · rintro ⟨c, hcG, hc⟩
    obtain ⟨w, hw, hcw⟩ := mem_codeBits.1 hc
    obtain ⟨d, hdG, hd⟩ := hk₀
    obtain ⟨e, heG, hec, hed⟩ := hG.directed hcG hdG
    have h1 : e.val.2 ≤ w := hec.2.trans hcw
    have h2 : e.val.2 ≤ a k₀ := hed.2.trans hd
    have hcmp := Word.comparable_of_le h1 h2
    refine ⟨e, heG, mem_codeBits.2 ⟨Word.merge w (a k₀), ⟨k₀, w, hw, hcmp, rfl⟩, ?_⟩⟩
    exact (Word.le_merge_iff hcmp).2 ⟨h1, h2⟩

/-- Below `(q, a k)`, where the `(q, a l)` with `a l ≠ a k` are incompatible with it and `y`
depends only on the word `a l`, the mixed code equals `y k`. -/
theorem mix_forces_eqF {q : Cond} {a : ℕ → Word} {y : ℕ → PCode}
    (ha : ∀ l, (q, a l) ∈ PSet H cv α β) {k : ℕ}
    (hinc : ∀ l, a l ≠ a k → ¬ Compat (⟨(q, a k), ha k⟩ : PT H cv α β) ⟨(q, a l), ha l⟩)
    (hy : ∀ l, a l = a k → y l = y k)
    {c : PT H cv α β} (hc : c ≤ ⟨(q, a k), ha k⟩) :
    c ⊩ (eqF (codeBits (mixCode a y)) (codeBits (y k))).val := by
  rw [BForm.forces_val_iff]
  intro G hG hcG _
  rw [holds_eqF]
  refine readBits_congr fun n b => mix_bits_iff hG ⟨c, hcG, hc.2⟩ ?_ n b
  rintro l ⟨d, hdG, hd⟩
  by_contra hne
  have hal : a l ≠ a k := fun h => hne (hy l h)
  obtain ⟨e, -, hec, hed⟩ := hG.directed hcG hdG
  exact hinc l hal ⟨e, hec.trans hc, ⟨(hec.trans hc).1, hed.2.trans hd⟩⟩

end Filter

/-! ## Transfer along equal points -/

theorem eqF_inf_compl_memF_le {P : Type} [Preorder P] {W : Type} (atom : W → Set P)
    (F : ColorCode W) (x y : Bits P) :
    (eqF x y).val ⊓ (memF atom F (fun _ => y)).valᶜ ≤ (memF atom F (fun _ => x)).valᶜ := by
  have key := BForm.val_le_of_holds (φ := BForm.and (eqF x y) (BForm.not (memF atom F fun _ => y)))
    (ψ := BForm.not (memF atom F fun _ => x)) (fun G _ _ _ h => by
      rw [BForm.holds_and, BForm.holds_not] at h
      rw [BForm.holds_not]
      intro hx
      apply h.2
      rw [holds_memF] at hx ⊢
      have hxy : readTuple (fun _ => x) G = readTuple (fun _ => y) G :=
        funext fun _ => (holds_eqF x y).1 h.1
      rwa [← hxy])
  simpa only [BForm.val_and, BForm.val_not] using key

/-! ## The forcing statement for the mixed code -/

section Mix

variable {γ : Th}

theorem forces_meets_of_mem {P : Type} [Preorder P] {A : Set P} {c : P} (hc : c ∈ A) :
    c ⊩ (BForm.meets A).val := by
  rw [BForm.val_meets, forces_iSup_ι]
  intro q hq
  exact ⟨q, le_rfl, c, hc, hq⟩

/-- The mixed code lies in `X(𝒳)` and avoids the colors `E j`, forced over `1_{S_γ}` by `q`. -/
theorem forcedOne_mix {τ : TypeData} {E : ℕ → CCode} {q : Cond}
    (hq0 : (q, Word.empty) ∈ PSet spec (cliqueVal spec) γ γ)
    {a : ℕ → Word} {ent : ℕ → Cond × Word × PCode}
    (ha : ∀ k, (q, a k) ∈ PSet spec (cliqueVal spec) γ γ)
    (hinc : ∀ k l, a l ≠ a k → ¬ Compat (⟨(q, a k), ha k⟩ : PG spec γ) ⟨(q, a l), ha l⟩)
    (hent : ∀ k l, a l = a k → ent l = ent k)
    (hpre : (⟨(q, Word.empty), hq0⟩ : PG spec γ) ⊩
      ⨆ k, (BForm.meets (wordAtom (a k) : Set (PG spec γ))).val)
    (htab : ∀ k, ent k ∈ τ.tab) (hle1 : ∀ k, Cle γ q (ent k).1) (hle2 : ∀ k, a k ≤ (ent k).2.1)
    (havoid : ∀ k, (⟨(q, a k), ha k⟩ : PG spec γ) ⊩
      ⨅ j, (memF wordAtom (E j) (fun _ => codeBits (ent k).2.2)).valᶜ) :
    q ∈ forcedOne spec γ (inXRO spec γ τ (codeBits (mixCode a fun k => (ent k).2.2)) ⊓
      ⨅ j, (memF wordAtom (E j) (fun _ => codeBits (mixCode a fun k => (ent k).2.2))).valᶜ) := by
  refine ⟨hq0, forces_of_dense fun c hc => ?_⟩
  obtain ⟨c1, hc1, k, hk⟩ := forces_iSup.1 (hpre.mono hc) c le_rfl
  rw [BForm.val_meets, forces_iSup_ι] at hk
  obtain ⟨c2, hc2, d, hdA, hc2d⟩ := hk c1 le_rfl
  have hcq : c2 ≤ c := hc2.trans hc1
  have hle : c2 ≤ (⟨(q, a k), ha k⟩ : PG spec γ) :=
    ⟨(hcq.trans hc).1, hc2d.2.trans hdA⟩
  refine ⟨c2, hcq, ?_⟩
  have heq := mix_forces_eqF (y := fun k => (ent k).2.2) ha (fun l hl => hinc k l hl)
    (fun l hl => by simp only [hent k l hl]) hle
  refine forces_inf.2 ⟨?_, ?_⟩
  · -- the entry `ent k` is active below `c2`
    refine forces_iSup_of (ent k) (forces_iSup_of (htab k) ?_)
    obtain ⟨hq1, he1, hqe⟩ := hle1 k
    have hcond : c2 ∈ (condAtom (ent k).1 : Set (PG spec γ)) :=
      ⟨c2.mem.1, he1, le_trans hle.1 hqe⟩
    have hword : c2 ∈ (wordAtom (ent k).2.1 : Set (PG spec γ)) := hle.2.trans (hle2 k)
    exact forces_inf.2 ⟨forces_inf.2 ⟨forces_meets_of_mem hcond, forces_meets_of_mem hword⟩, heq⟩
  · refine forces_iInf.2 fun j => ?_
    exact eqF_inf_compl_memF_le wordAtom (E j) _ _
      (forces_inf.2 ⟨heq, forces_iInf.1 ((havoid k).mono hle) j⟩)

end Mix

end Sec6

end

end OCA
