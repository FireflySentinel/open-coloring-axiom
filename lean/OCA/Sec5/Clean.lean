import OCA.Sec5.Setting
import OCA.Construction.Perm.CodeNat

/-!
# Codes without junk words, and normalized side items

A word is *R-shaped* if its finite sets sit at `R` nodes only; legal words of `S` are R-shaped
(`inSWith`), so a word that is not R-shaped is never in the generic.  Removing the words that are
not R-shaped from a code (`cleanC`, `cleanP`) does not change any statement about the code: the
atoms of the removed words are empty.  The cleaned code uses only Cohen and `R` nodes, so a
permutation of parent nodes does not move it (PROOF.md: "T 节点本身不写入 S 字").

A side item is *normalized* (`normItem`) when its parents outside its coordinates repeat the
parent of its least coordinate; the rules of §2.3 only read the parents on the coordinates.
-/

namespace OCA

open Classical

noncomputable section

namespace Sec5

/-! ## R-shaped words -/

theorem dim_cleanC : ∀ F : CCode, (cleanC F).dim = F.dim
  | .tree _ _ => rfl
  | .dop _ _ _ _ => rfl
  | .sec F e _ => by
    show (cleanC F).dim \ e = F.dim \ e
    rw [dim_cleanC F]

theorem words_cleanP (y : PCode) : (cleanP y).words = {w | w ∈ y.words ∧ RShaped w} := by
  ext w
  simp only [cleanP, PtCode.words, Set.mem_setOf_eq]
  constructor
  · rintro ⟨n, b, he, hw⟩
    exact ⟨⟨n, b, he⟩, hw⟩
  · rintro ⟨⟨n, b, he⟩, hw⟩
    exact ⟨n, b, he, hw⟩

theorem words_cleanC : ∀ F : CCode, (cleanC F).words ⊆ {w | w ∈ F.words ∧ RShaped w}
  | .tree d T => by
    rintro w ⟨σ, hT, hw⟩
    exact ⟨⟨σ, hT⟩, hw⟩
  | .dop F _ _ _ => words_cleanC F
  | .sec F e y => by
    rintro w (hw | hw)
    · obtain ⟨h1, h2⟩ := words_cleanC F hw
      exact ⟨Or.inl h1, h2⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hw
      rw [words_cleanP] at hi
      exact ⟨Or.inr (Set.mem_iUnion.2 ⟨i, hi.1⟩), hi.2⟩

theorem ctbl_cleanP {y : PCode} (h : y.Ctbl) : (cleanP y).Ctbl :=
  h.mono fun _ he => he.1

theorem ctbl_cleanC : ∀ {F : CCode}, F.Ctbl → (cleanC F).Ctbl
  | .tree _ T, h => (show T.Countable from h).mono fun _ he => he.1
  | .dop F _ _ _, h => ctbl_cleanC (F := F) h
  | .sec F _ y, h => ⟨ctbl_cleanC (F := F) h.1, fun i => ctbl_cleanP (h.2 i)⟩

theorem nodes_cleanC_subset (F : CCode) : (cleanC F).nodes ⊆ F.nodes := by
  intro n hn
  obtain ⟨w, hw, hn⟩ := Set.mem_iUnion₂.1 hn
  exact Set.mem_iUnion₂.2 ⟨w, (words_cleanC F hw).1, hn⟩

/-- The nodes of an R-shaped word are Cohen or `R` nodes. -/
theorem RShaped.supp {w : Word} (hw : RShaped w) {n : Node} (hn : n ∈ w.supp) :
    n.IsCohen ∨ n.IsRNode := by
  rcases hn with ⟨i, rfl, -⟩ | ⟨k, hk⟩
  · exact Or.inl trivial
  · exact Or.inr (hw n k hk)

theorem nodes_cleanC_kind (F : CCode) {n : Node} (hn : n ∈ (cleanC F).nodes) :
    n.IsCohen ∨ n.IsRNode := by
  obtain ⟨w, hw, hn⟩ := Set.mem_iUnion₂.1 hn
  exact (words_cleanC F hw).2.supp hn

/-! ## The atoms of junk words are empty -/

theorem wordAtom_eq_empty {H : Th → LayerSpec} {cv : Th → Word → Set (Cond × Word)}
    {α β : WithTop Th} {w : Word} (hw : ¬ RShaped w) :
    (wordAtom w : Set (PT H cv α β)) = ∅ := by
  ext x
  simp only [wordAtom, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  intro hx
  apply hw
  intro r n hrn
  have hsub : w.fin r n ⊆ x.val.2.fin r n := hx.2 r n
  have hne : x.val.2.fin r n ≠ ∅ := by
    intro h
    rw [h, Finset.subset_empty] at hsub
    exact hrn hsub
  exact x.mem.2.2.2.1 r n hne

section Values

variable {H : Th → LayerSpec} {cv : Th → Word → Set (Cond × Word)} {α β : WithTop Th}

theorem bits_cleanP (y : PCode) :
    (cleanP y).bits (wordAtom : Word → Set (PT H cv α β)) = y.bits wordAtom := by
  funext n b
  ext x
  simp only [PtCode.bits, cleanP, Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
  constructor
  · rintro ⟨w, ⟨he, -⟩, hx⟩
    exact ⟨w, he, hx⟩
  · rintro ⟨w, he, hx⟩
    refine ⟨w, ⟨he, ?_⟩, hx⟩
    by_contra hw
    rw [wordAtom_eq_empty hw] at hx
    exact hx

theorem anyIn_clean (T : Set (Stem × Word)) (σ : Stem) :
    anyIn (wordAtom : Word → Set (PT H cv α β)) {w | (σ, w) ∈ {e | e ∈ T ∧ RShaped e.2}} =
      anyIn wordAtom {w | (σ, w) ∈ T} := by
  unfold anyIn
  congr 1
  ext x
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
  constructor
  · rintro ⟨w, ⟨he, -⟩, hx⟩
    exact ⟨w, he, hx⟩
  · rintro ⟨w, he, hx⟩
    refine ⟨w, ⟨he, ?_⟩, hx⟩
    by_contra hw
    rw [wordAtom_eq_empty hw] at hx
    exact hx

theorem rawTreeMeetsF_clean (d : Finset ℕ) (T : Set (Stem × Word)) :
    rawTreeMeetsF (wordAtom : Word → Set (PT H cv α β)) d {e | e ∈ T ∧ RShaped e.2} =
      rawTreeMeetsF wordAtom d T := by
  funext σ
  simp only [rawTreeMeetsF, anyIn_clean]

/-- Removing junk words does not change the box-meeting statements. -/
theorem meetsF_cleanC : ∀ F : CCode,
    meetsF (wordAtom : Word → Set (PT H cv α β)) (cleanC F) = meetsF wordAtom F
  | .tree d T => by
    funext σ
    simp only [cleanC, meetsF, rawTreeMeetsF_clean]
  | .dop F e σ' τ' => by
    funext σ
    simp only [cleanC, meetsF, meetsF_cleanC F, dim_cleanC]
  | .sec F e y => by
    funext σ
    simp only [cleanC, meetsF, meetsF_cleanC F, bits_cleanP, dim_cleanC]

/-- Removing junk words does not change membership statements. -/
theorem memF_cleanC (F : CCode) (x : ℕ → Bits (PT H cv α β)) :
    memF wordAtom (cleanC F) x = memF wordAtom F x := by
  rw [memF_eq_memAux, memF_eq_memAux, meetsF_cleanC, dim_cleanC]

end Values

/-! ## Cleaning commutes with admissible renamings -/

theorem isRNode_map {π : NodeEquiv} (hπ : IsShape π) (n : Node) :
    (π.toEquiv n).IsRNode ↔ n.IsRNode := by
  cases n with
  | cohen i => rw [π.map_cohen]; exact Iff.rfl
  | parent γ j i =>
    obtain ⟨j', i', h⟩ := hπ.parent γ j i
    rw [h]
    exact Iff.rfl
  | rnode γ j i k =>
    obtain ⟨j', i', k', -, h⟩ := hπ.rnode γ j i k
    rw [h]
    exact Iff.rfl

theorem rShaped_map {π : NodeEquiv} (hπ : IsShape π) (w : Word) :
    RShaped (w.map π) ↔ RShaped w := by
  constructor
  · intro h r n hrn
    have := h (π.toEquiv r) n (by simpa using hrn)
    exact (isRNode_map hπ r).1 this
  · intro h r n hrn
    have := h (π.toEquiv.symm r) n hrn
    have h2 := (isRNode_map hπ (π.toEquiv.symm r)).2 this
    simpa using h2

theorem cleanP_map {π : NodeEquiv} (hπ : IsShape π) (y : PCode) :
    (cleanP y).map π = cleanP (y.map π) := by
  simp only [PCode.map, PtCode.map, cleanP, PtCode.mk.injEq]
  ext e
  simp only [Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨e', ⟨he', hr⟩, rfl⟩
    exact ⟨⟨e', he', rfl⟩, (rShaped_map hπ _).2 hr⟩
  · rintro ⟨⟨e', he', rfl⟩, hr⟩
    exact ⟨e', ⟨he', (rShaped_map hπ _).1 hr⟩, rfl⟩

theorem cleanC_map {π : NodeEquiv} (hπ : IsShape π) :
    ∀ F : CCode, (cleanC F).map π = cleanC (F.map π)
  | .tree d T => by
    simp only [cleanC, CCode.map, ColorCode.map, ColorCode.tree.injEq, true_and]
    ext e
    simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨e', ⟨he', hr⟩, rfl⟩
      exact ⟨⟨e', he', rfl⟩, (rShaped_map hπ _).2 hr⟩
    · rintro ⟨⟨e', he', rfl⟩, hr⟩
      exact ⟨e', ⟨he', (rShaped_map hπ _).1 hr⟩, rfl⟩
  | .dop F e σ τ => by
    have := cleanC_map hπ F
    simp only [CCode.map] at this
    simp only [cleanC, CCode.map, ColorCode.map, this]
  | .sec F e y => by
    have := cleanC_map hπ F
    simp only [CCode.map] at this
    simp only [cleanC, CCode.map, ColorCode.map, this]
    congr 1
    funext i
    exact cleanP_map hπ (y i)

/-! ## Side items -/

theorem normItem_par_mem {s : SideItem} {J : Set Node} (h : ∀ i ∈ s.d, s.par i ∈ J)
    (hne : s.d.Nonempty) (i : ℕ) : (normItem s).par i ∈ J := by
  simp only [normItem]
  split_ifs with h1
  · exact h i h1
  · exact h _ (Finset.min'_mem _ hne)

theorem normItem_par_subset (s : SideItem) (i : ℕ) : ∃ j, (normItem s).par i = s.par j := by
  simp only [normItem]
  split_ifs
  · exact ⟨i, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨i, rfl⟩

end Sec5

end

end OCA
