import OCA.Sec6.Witness
import OCA.Construction.Perm.Action

/-!
# Finite Cohen words and the countability of the nodes of codes

Used by the witnesses of PROOF.md §5 「证明的准备」 (they do not depend on the setting of §5):

* `CohW L`: the finite Cohen words on `L`, a countable set when `L` is countable;
* `ccode_nodes_countable`: a countable code with finite words has countably many nodes;
* `cohen_free`: a finite Cohen word outside `K` is compatible with every condition of `S[K]`.
-/

namespace OCA

open Classical

noncomputable section

namespace Sec6

/-! ## Finite Cohen words -/

/-- Finite Cohen words (strings only) on `L`. -/
def CohW (L : Set Node) : Set Word := {a | a.Fin ∧ a.supp ⊆ L ∧ ∀ r n, a.fin r n = ∅}

theorem empty_mem_CohW (L : Set Node) : Word.empty ∈ CohW L :=
  ⟨⟨by simp [Word.empty], by simp [Word.empty]⟩, empty_supp_subset L, fun _ _ => rfl⟩

theorem CohW_countable {L : Set Node} (hL : L.Countable) : (CohW L).Countable := by
  let L' : Set Dl := {i | Node.cohen i ∈ L}
  have hL' : L'.Countable := hL.preimage fun _ _ h => Node.cohen.inj h
  let gr : Word → Set (Dl × List Bool) := fun a => {e | a.str e.1 = e.2 ∧ e.2 ≠ []}
  have hgr : Set.InjOn gr (CohW L) := by
    intro a ha b hb h
    refine Word.ext' ?_ ?_
    · intro i
      by_cases hai : a.str i = []
      · by_cases hbi : b.str i = []
        · rw [hai, hbi]
        · have : (i, b.str i) ∈ gr b := ⟨rfl, hbi⟩
          rw [← h] at this
          exact absurd (this.1.trans rfl) (by rw [hai]; exact fun h' => hbi h'.symm)
      · have : (i, a.str i) ∈ gr a := ⟨rfl, hai⟩
        rw [h] at this
        exact this.1.symm
    · intro r n
      rw [ha.2.2 r n, hb.2.2 r n]
  have hsub : gr '' CohW L ⊆ {t | t.Finite ∧ t ⊆ L' ×ˢ (Set.univ : Set (List Bool))} := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨(ha.1.1.image fun i => (i, a.str i)).subset ?_, ?_⟩
    · rintro ⟨i, s⟩ ⟨h1, h2⟩
      simp only at h1 h2
      refine ⟨i, ?_, ?_⟩
      · show a.str i ≠ []
        rw [h1]; exact h2
      · show (i, a.str i) = (i, s)
        rw [h1]
    · rintro ⟨i, s⟩ ⟨h1, h2⟩
      simp only at h1 h2
      refine ⟨ha.2.1 (Or.inl ⟨i, rfl, ?_⟩), trivial⟩
      rw [h1]
      exact h2
  have hc := (Set.countable_setOf_finite_subset (hL'.prod Set.countable_univ)).mono hsub
  exact (Set.MapsTo.countable_of_injOn (Set.mapsTo_image gr _) hgr hc)

/-! ## Words and nodes of codes -/

theorem ccode_words_countable : ∀ {F : CCode}, F.Ctbl → F.words.Countable
  | .tree _ T, h => (h.image Prod.snd).mono (by rintro w ⟨σ, hσ⟩; exact ⟨(σ, w), hσ, rfl⟩)
  | .dop F _ _ _, h => ccode_words_countable (F := F) h
  | .sec F _ y, h => (ccode_words_countable (F := F) h.1).union
      (Set.countable_iUnion fun i => ((h.2 i).image fun e => e.2.2).mono
        (by rintro w ⟨n, b, hw⟩; exact ⟨(n, b, w), hw, rfl⟩))

theorem word_supp_finite {w : Word} (hw : w.Fin) : w.supp.Finite := by
  refine ((hw.1.image Node.cohen).union (hw.2.image Prod.fst)).subset ?_
  rintro n (⟨i, rfl, hi⟩ | ⟨k, hk⟩)
  · exact Or.inl ⟨i, hi, rfl⟩
  · exact Or.inr ⟨(n, k), hk, rfl⟩

theorem ccode_nodes_countable {F : CCode} (hFc : F.Ctbl) (hFw : ∀ w ∈ F.words, w.Fin) :
    F.nodes.Countable :=
  (ccode_words_countable hFc).biUnion fun w hw => (word_supp_finite (hFw w hw)).countable

/-- A finite Cohen word outside `K` is compatible with every condition of `S[K]`. -/
theorem cohen_free {l : Th} (hl : Th.zero < l) {K : Set Node} (hKd : DownClosed K) {L : Set Node}
    (hLK : Disjoint K L) (hLc : ∀ n ∈ L, n.IsCohen) {a : Word} (ha : a ∈ CohW L) :
    ∀ c : PG spec l, c.val.2.supp ⊆ K → ∃ e ≤ c, e ∈ (wordAtom a : Set (PG spec l)) := by
  intro c hcK
  have hcmp : Word.Comparable c.val.2 a := by
    intro i
    by_cases hi : c.val.2.str i = []
    · rw [hi]; exact Or.inl List.nil_prefix
    · have hiK : Node.cohen i ∈ K := hcK (Or.inl ⟨i, rfl, hi⟩)
      have hai : a.str i = [] := by
        by_contra hne
        exact Set.disjoint_left.1 hLK hiK (ha.2.1 (Or.inl ⟨i, rfl, hne⟩))
      rw [hai]; exact Or.inr List.nil_prefix
  have hLD : a.supp ⊆ D Th.zero := by
    intro n hn
    obtain ⟨i, rfl⟩ : ∃ i, n = Node.cohen i := by
      have := hLc n (ha.2.1 hn)
      cases n with
      | cohen i => exact ⟨i, rfl⟩
      | parent => exact this.elim
      | rnode => exact this.elim
    show Node.cohen i ∈ (spec Th.zero).nodes
    rw [spec_nodes_zero]
    exact ⟨i, rfl⟩
  have hdisj : Disjoint K a.supp := Set.disjoint_of_subset_right ha.2.1 hLK
  have hw : (c.val.2.merge a).supp ⊆ K ∪ a.supp := (Word.supp_merge_subset _ _).trans
    (Set.union_subset_union hcK le_rfl)
  have hwF : (c.val.2.merge a).Fin := Word.Fin.merge c.mem.2.1 ha.1
  have hleg : c.val.1 ∈ Sok (l : WithTop Th) (c.val.2.merge a) := by
    refine (lemma1_decomp_notR Th.not_isR_zero hKd hLD c.mem.1 hwF hw).2 ⟨?_, ?_, ?_⟩
    · rw [L1.merge_restrict_left hcK le_rfl hdisj]
      exact c.mem.2
    · rw [L1.merge_restrict_right hcK le_rfl hdisj]
      exact ha.2.2
    · intro _
      exact WithTop.coe_lt_coe.2 hl
  refine ⟨⟨(c.val.1, c.val.2.merge a), c.mem.1, hleg⟩, ⟨le_rfl, Word.merge_le_left hcmp⟩, ?_⟩
  exact Word.merge_le_right hcmp

end Sec6

end

end OCA
