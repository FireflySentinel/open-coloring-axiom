import OCA.Construction.API
import OCA.Construction.Unfold
import OCA.Construction.Order

/-!
# Lemma 1 (PROOF.md §3): complete suborders and the product decomposition (7)

For a downward closed set `J` of nodes:

* restriction of a legal word to `J` is legal (`lemma1_restrict`);
* `s|J` is a reduction of `s`: a legal strengthening of `s|J` supported by `J` merges with `s` into a
  common strengthening (`lemma1_reduction`);
* hence `C_α * S[J]` is a complete suborder of `C_α * S_β` (`lemma1_completeEmb`);
* the decomposition (7): for `L ⊆ D(β)`, a word supported by `J ∪ L` is legal iff its restriction
  to `J` is legal and `(w|J)|<β` forces that the finite sets listed by `w|L` at the layer `β` are
  cliques (`lemma1_decomp`, `lemma1_decomp_R`; at a layer that is not an `R` layer, e.g. the Cohen
  layer, `w|L` lists no finite sets and there is no further condition, `lemma1_decomp_notR`), and
  the order isomorphism between `C_α * S[J ∪ L]` and the concrete pairs `(p, b, a)` of
  `C_α * (B * K)` (`bkIso`), with `C_α * B` completely embedded by `(p, b) ↦ (p, b, ∅)`
  (`bk_completeEmb`).

The proof is by induction on the layers.  The key point for restriction is that the clique
statement of a word supported by `J` is decided by the `J`-part of the pair (`Det`, `det_cliqueRO`):
its atoms only read the condition and words of slot codes, which are supported by `I_{t(r)} ⊆ J`.
-/

namespace OCA

open Classical

noncomputable section

namespace L1

/-! ## Words -/

theorem word_ext {w v : Word} (h1 : ∀ i, w.str i = v.str i) (h2 : ∀ r n, w.fin r n = v.fin r n) :
    w = v := by
  obtain ⟨ws, wf⟩ := w
  obtain ⟨vs, vf⟩ := v
  have e1 : ws = vs := funext h1
  have e2 : wf = vf := funext fun r => funext fun n => h2 r n
  subst e1 e2
  rfl

theorem restrict_str (w : Word) (J : Set Node) (i : Dl) :
    (w.restrict J).str i = if Node.cohen i ∈ J then w.str i else [] := rfl

theorem restrict_fin (w : Word) (J : Set Node) (r : Node) (n : ℕ) :
    (w.restrict J).fin r n = if r ∈ J then w.fin r n else ∅ := rfl

theorem merge_str (v w : Word) (i : Dl) :
    (v.merge w).str i = if w.str i <+: v.str i then v.str i else w.str i := rfl

theorem merge_fin (v w : Word) (r : Node) (n : ℕ) : (v.merge w).fin r n = v.fin r n ∪ w.fin r n :=
  rfl

theorem empty_str (i : Dl) : Word.empty.str i = [] := rfl

theorem empty_fin (r : Node) (n : ℕ) : Word.empty.fin r n = ∅ := rfl

theorem mem_supp_of_str {w : Word} {i : Dl} (h : w.str i ≠ []) : Node.cohen i ∈ w.supp :=
  Or.inl ⟨i, rfl, h⟩

theorem mem_supp_of_fin {w : Word} {r : Node} {n : ℕ} (h : w.fin r n ≠ ∅) : r ∈ w.supp :=
  Or.inr ⟨n, h⟩

theorem str_nil_of_not_mem {w : Word} {i : Dl} (h : Node.cohen i ∉ w.supp) : w.str i = [] := by
  by_contra hne
  exact h (mem_supp_of_str hne)

theorem fin_empty_of_not_mem {w : Word} {r : Node} {n : ℕ} (h : r ∉ w.supp) : w.fin r n = ∅ := by
  by_contra hne
  exact h (mem_supp_of_fin hne)

theorem supp_restrict (w : Word) (J : Set Node) : (w.restrict J).supp ⊆ w.supp ∩ J := by
  rintro n (⟨i, rfl, hi⟩ | ⟨m, hm⟩)
  · rw [restrict_str] at hi
    split_ifs at hi with h
    · exact ⟨mem_supp_of_str hi, h⟩
    · exact absurd rfl hi
  · rw [restrict_fin] at hm
    split_ifs at hm with h
    · exact ⟨mem_supp_of_fin hm, h⟩
    · exact absurd rfl hm

theorem supp_restrict_subset (w : Word) (J : Set Node) : (w.restrict J).supp ⊆ J :=
  (supp_restrict w J).trans Set.inter_subset_right

theorem fin_ne_of_restrict {w : Word} {J : Set Node} {r : Node} {n : ℕ}
    (h : (w.restrict J).fin r n ≠ ∅) : w.fin r n ≠ ∅ := by
  rw [restrict_fin] at h
  split_ifs at h
  · exact h
  · exact absurd rfl h

theorem mem_supp_restrict {w : Word} {J : Set Node} {n : Node} (hn : n ∈ w.supp) (hnJ : n ∈ J) :
    n ∈ (w.restrict J).supp := by
  rcases hn with ⟨i, rfl, hi⟩ | ⟨m, hm⟩
  · exact mem_supp_of_str (by rw [restrict_str, if_pos hnJ]; exact hi)
  · exact mem_supp_of_fin (n := m) (by rw [restrict_fin, if_pos hnJ]; exact hm)

theorem ne_empty_of_mem_supp {w : Word} {n : Node} (h : n ∈ w.supp) : w ≠ Word.empty := by
  rintro rfl
  rcases h with ⟨i, -, hi⟩ | ⟨m, hm⟩
  · exact hi rfl
  · exact hm rfl

theorem exists_mem_supp {w : Word} (h : w ≠ Word.empty) : ∃ n, n ∈ w.supp := by
  by_contra hc
  apply h
  apply word_ext
  · intro i
    by_contra hi
    exact hc ⟨_, mem_supp_of_str hi⟩
  · intro r n
    by_contra hr
    exact hc ⟨_, mem_supp_of_fin hr⟩

/-- Restrictions to sets that agree on the support coincide. -/
theorem restrict_congr {w : Word} {K K' : Set Node} (h : ∀ n ∈ w.supp, (n ∈ K ↔ n ∈ K')) :
    w.restrict K = w.restrict K' := by
  apply word_ext
  · intro i
    rw [restrict_str, restrict_str]
    by_cases hs : Node.cohen i ∈ w.supp
    · by_cases hK : Node.cohen i ∈ K
      · rw [if_pos hK, if_pos ((h _ hs).1 hK)]
      · rw [if_neg hK, if_neg (fun h' => hK ((h _ hs).2 h'))]
    · rw [str_nil_of_not_mem hs]
      simp
  · intro r n
    rw [restrict_fin, restrict_fin]
    by_cases hs : r ∈ w.supp
    · by_cases hK : r ∈ K
      · rw [if_pos hK, if_pos ((h _ hs).1 hK)]
      · rw [if_neg hK, if_neg (fun h' => hK ((h _ hs).2 h'))]
    · rw [fin_empty_of_not_mem hs]
      simp

theorem restrict_eq_self {w : Word} {J : Set Node} (h : w.supp ⊆ J) : w.restrict J = w := by
  apply word_ext
  · intro i
    rw [restrict_str]
    split_ifs with hi
    · rfl
    · exact (str_nil_of_not_mem fun h' => hi (h h')).symm
  · intro r n
    rw [restrict_fin]
    split_ifs with hr
    · rfl
    · exact (fin_empty_of_not_mem fun h' => hr (h h')).symm

theorem restrict_eq_empty {w : Word} {J : Set Node} (h : ∀ n ∈ w.supp, n ∉ J) :
    w.restrict J = Word.empty := by
  apply word_ext
  · intro i
    rw [restrict_str, empty_str]
    split_ifs with hi
    · exact str_nil_of_not_mem fun h' => h _ h' hi
    · rfl
  · intro r n
    rw [restrict_fin, empty_fin]
    split_ifs with hr
    · exact fin_empty_of_not_mem fun h' => h _ h' hr
    · rfl

theorem restrict_restrict (w : Word) (J K : Set Node) :
    (w.restrict J).restrict K = w.restrict (J ∩ K) := by
  apply word_ext
  · intro i
    by_cases h1 : Node.cohen i ∈ J <;> by_cases h2 : Node.cohen i ∈ K <;>
      simp [restrict_str, h1, h2]
  · intro r n
    by_cases h1 : r ∈ J <;> by_cases h2 : r ∈ K <;> simp [restrict_fin, h1, h2]

theorem restrict_comm (w : Word) (J K : Set Node) :
    (w.restrict J).restrict K = (w.restrict K).restrict J := by
  rw [restrict_restrict, restrict_restrict, Set.inter_comm]

theorem empty_restrict (J : Set Node) : Word.empty.restrict J = Word.empty := by
  apply word_ext
  · intro i
    rw [restrict_str, empty_str]
    split_ifs <;> rfl
  · intro r n
    rw [restrict_fin, empty_fin]
    split_ifs <;> rfl

theorem merge_restrict (v w : Word) (J : Set Node) :
    (v.merge w).restrict J = (v.restrict J).merge (w.restrict J) := by
  apply word_ext
  · intro i
    by_cases h : Node.cohen i ∈ J <;> simp [restrict_str, merge_str, h]
  · intro r n
    by_cases h : r ∈ J <;> simp [restrict_fin, merge_fin, h]

theorem merge_empty_right (b : Word) : b.merge Word.empty = b := by
  apply word_ext
  · intro i
    simp [merge_str, empty_str]
  · intro r n
    simp [merge_fin, empty_fin]

theorem merge_empty_left (a : Word) : Word.empty.merge a = a := by
  apply word_ext
  · intro i
    rw [merge_str, empty_str]
    split_ifs with h
    · exact (List.prefix_nil.1 h).symm
    · rfl
  · intro r n
    simp [merge_fin, empty_fin]

/-! ### Order -/

theorem le_restrict (w : Word) (J : Set Node) : w ≤ w.restrict J := by
  refine ⟨fun i => ?_, fun r n => ?_⟩
  · rw [restrict_str]
    split_ifs
    · exact List.prefix_refl _
    · exact List.nil_prefix
  · rw [restrict_fin]
    split_ifs
    · exact subset_rfl
    · exact Finset.empty_subset _

theorem restrict_mono {w v : Word} {J : Set Node} (h : w ≤ v) : w.restrict J ≤ v.restrict J := by
  refine ⟨fun i => ?_, fun r n => ?_⟩
  · rw [restrict_str, restrict_str]
    split_ifs
    · exact h.1 i
    · exact List.nil_prefix
  · rw [restrict_fin, restrict_fin]
    split_ifs
    · exact h.2 r n
    · exact subset_rfl

theorem restrict_le_of_supp {w v : Word} {J : Set Node} (h : w ≤ v) (hv : v.supp ⊆ J) :
    w.restrict J ≤ v := by
  refine ⟨fun i => ?_, fun r n => ?_⟩
  · rw [restrict_str]
    split_ifs with hi
    · exact h.1 i
    · rw [str_nil_of_not_mem fun h' => hi (hv h')]
  · rw [restrict_fin]
    split_ifs with hr
    · exact h.2 r n
    · rw [fin_empty_of_not_mem fun h' => hr (hv h')]

theorem merge_le_right (v w : Word) : v.merge w ≤ w := by
  refine ⟨fun i => ?_, fun r n => ?_⟩
  · rw [merge_str]
    split_ifs with h
    · exact h
    · exact List.prefix_refl _
  · rw [merge_fin]
    exact Finset.subset_union_right

theorem merge_le_left {v w : Word} {J : Set Node} (hvJ : v.supp ⊆ J) (hvw : v ≤ w.restrict J) :
    v.merge w ≤ v := by
  refine ⟨fun i => ?_, fun r n => ?_⟩
  · rw [merge_str]
    split_ifs with h
    · exact List.prefix_refl _
    · by_cases hi : Node.cohen i ∈ J
      · have := hvw.1 i
        rw [restrict_str, if_pos hi] at this
        exact absurd this h
      · rw [str_nil_of_not_mem fun h' => hi (hvJ h')]
        exact List.nil_prefix
  · rw [merge_fin]
    exact Finset.subset_union_left

/-- A word supported by `J ∪ L` is determined in the order by its restrictions to `J` and `L`. -/
theorem le_of_restrict {w' w : Word} {J L : Set Node} (hw : w.supp ⊆ J ∪ L)
    (h1 : w'.restrict J ≤ w.restrict J) (h2 : w'.restrict L ≤ w.restrict L) : w' ≤ w := by
  refine ⟨fun i => ?_, fun r n => ?_⟩
  · by_cases hs : Node.cohen i ∈ w.supp
    · rcases hw hs with hJ | hL
      · have := h1.1 i
        rwa [restrict_str, restrict_str, if_pos hJ, if_pos hJ] at this
      · have := h2.1 i
        rwa [restrict_str, restrict_str, if_pos hL, if_pos hL] at this
    · rw [str_nil_of_not_mem hs]
      exact List.nil_prefix
  · by_cases hs : r ∈ w.supp
    · rcases hw hs with hJ | hL
      · have := h1.2 r n
        rwa [restrict_fin, restrict_fin, if_pos hJ, if_pos hJ] at this
      · have := h2.2 r n
        rwa [restrict_fin, restrict_fin, if_pos hL, if_pos hL] at this
    · rw [fin_empty_of_not_mem hs]
      exact Finset.empty_subset _

/-! ### Finiteness and support -/

theorem fin_restrict {w : Word} (h : w.Fin) (J : Set Node) : (w.restrict J).Fin := by
  refine ⟨h.1.subset fun i hi => ?_, h.2.subset fun rn hrn => ?_⟩
  · simp only [Set.mem_setOf_eq, restrict_str] at hi ⊢
    split_ifs at hi
    · exact hi
    · exact absurd rfl hi
  · simp only [Set.mem_setOf_eq, restrict_fin] at hrn ⊢
    split_ifs at hrn
    · exact hrn
    · exact absurd rfl hrn

theorem fin_merge {v w : Word} (hv : v.Fin) (hw : w.Fin) : (v.merge w).Fin := by
  refine ⟨(hv.1.union hw.1).subset fun i hi => ?_, (hv.2.union hw.2).subset fun rn hrn => ?_⟩
  · simp only [Set.mem_setOf_eq, merge_str] at hi
    split_ifs at hi
    · exact Or.inl hi
    · exact Or.inr hi
  · simp only [Set.mem_setOf_eq, merge_fin] at hrn
    by_cases h : v.fin rn.1 rn.2 = ∅
    · rw [h, Finset.empty_union] at hrn
      exact Or.inr hrn
    · exact Or.inl h

theorem supp_merge (v w : Word) : (v.merge w).supp ⊆ v.supp ∪ w.supp := by
  rintro n (⟨i, rfl, hi⟩ | ⟨m, hm⟩)
  · rw [merge_str] at hi
    split_ifs at hi
    · exact Or.inl (mem_supp_of_str hi)
    · exact Or.inr (mem_supp_of_str hi)
  · rw [merge_fin] at hm
    by_cases h : v.fin n m = ∅
    · rw [h, Finset.empty_union] at hm
      exact Or.inr (mem_supp_of_fin hm)
    · exact Or.inl (mem_supp_of_fin h)

/-! ### Merging words on disjoint supports -/

section Disjoint

variable {J L : Set Node}

theorem merge_restrict_left {b a : Word} (hb : b.supp ⊆ J) (ha : a.supp ⊆ L)
    (hJL : Disjoint J L) : (b.merge a).restrict J = b := by
  rw [merge_restrict, restrict_eq_self hb,
    restrict_eq_empty fun n hn hnJ => Set.disjoint_left.1 hJL hnJ (ha hn), merge_empty_right]

theorem merge_restrict_right {b a : Word} (hb : b.supp ⊆ J) (ha : a.supp ⊆ L)
    (hJL : Disjoint J L) : (b.merge a).restrict L = a := by
  rw [merge_restrict, restrict_eq_self ha,
    restrict_eq_empty fun n hn hnL => Set.disjoint_left.1 hJL (hb hn) hnL, merge_empty_left]

theorem restrict_merge_self {w : Word} (hw : w.supp ⊆ J ∪ L) (hJL : Disjoint J L) :
    (w.restrict J).merge (w.restrict L) = w := by
  apply word_ext
  · intro i
    rw [merge_str, restrict_str, restrict_str]
    by_cases hs : Node.cohen i ∈ w.supp
    · rcases hw hs with hJ | hL
      · rw [if_pos hJ, if_neg (Set.disjoint_left.1 hJL hJ), if_pos List.nil_prefix]
      · rw [if_neg (Set.disjoint_right.1 hJL hL), if_pos hL]
        split_ifs with h
        · exact (List.prefix_nil.1 h).symm
        · rfl
    · rw [str_nil_of_not_mem hs]
      simp
  · intro r n
    rw [merge_fin, restrict_fin, restrict_fin]
    by_cases hs : r ∈ w.supp
    · rcases hw hs with hJ | hL
      · rw [if_pos hJ, if_neg (Set.disjoint_left.1 hJL hJ), Finset.union_empty]
      · rw [if_neg (Set.disjoint_right.1 hJL hL), if_pos hL, Finset.empty_union]
    · rw [fin_empty_of_not_mem hs]
      simp

end Disjoint

/-! ### Layers -/

theorem below_def (w : Word) (ρ : Th) : w.below ρ = w.restrict {n | n.layer < ρ} := rfl

theorem atLayer_def (w : Word) (ρ : Th) : w.atLayer ρ = w.restrict {n | n.layer = ρ} := rfl

theorem below_restrict (w : Word) (J : Set Node) (ρ : Th) :
    (w.below ρ).restrict J = (w.restrict J).below ρ := restrict_comm _ _ _

theorem atLayer_restrict (w : Word) (J : Set Node) (ρ : Th) :
    (w.atLayer ρ).restrict J = (w.restrict J).atLayer ρ := restrict_comm _ _ _

theorem below_below (w : Word) {ρ' ρ : Th} (h : ρ' ≤ ρ) : (w.below ρ).below ρ' = w.below ρ' := by
  rw [below_def, below_def, below_def, restrict_restrict]
  congr 1
  ext n
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  exact ⟨fun h' => h'.2, fun h' => ⟨lt_of_lt_of_le h' h, h'⟩⟩

theorem atLayer_below (w : Word) {ρ' ρ : Th} (h : ρ' < ρ) : (w.below ρ).atLayer ρ' = w.atLayer ρ' := by
  rw [below_def, atLayer_def, atLayer_def, restrict_restrict]
  congr 1
  ext n
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  exact ⟨fun h' => h'.2, fun h' => ⟨h' ▸ h, h'⟩⟩

theorem below_merge (v w : Word) (ρ : Th) : (v.merge w).below ρ = (v.below ρ).merge (w.below ρ) :=
  merge_restrict _ _ _

theorem atLayer_merge (v w : Word) (ρ : Th) :
    (v.merge w).atLayer ρ = (v.atLayer ρ).merge (w.atLayer ρ) :=
  merge_restrict _ _ _

theorem fin_of_atLayer_eq_empty {w : Word} {ρ : Th} (h : w.atLayer ρ = Word.empty) {r : Node}
    (hr : r.layer = ρ) (n : ℕ) : w.fin r n = ∅ := by
  have := congrArg (fun u => u.fin r n) h
  simp only [atLayer_def, restrict_fin, Set.mem_setOf_eq, hr, if_true, empty_fin] at this
  exact this

theorem atLayer_ne_of_fin {w : Word} {ρ : Th} {r : Node} {n : ℕ} (hr : r.layer = ρ)
    (h : w.fin r n ≠ ∅) : w.atLayer ρ ≠ Word.empty := fun he =>
  h (fin_of_atLayer_eq_empty he hr n)

theorem fin_atLayer {w : Word} {ρ : Th} {r : Node} (hr : r.layer = ρ) (n : ℕ) :
    (w.atLayer ρ).fin r n = w.fin r n := by
  rw [atLayer_def, restrict_fin, if_pos (show r ∈ {n : Node | n.layer = ρ} from hr)]

/-! ## Unfolding `spec` and `cliqueVal` -/

/-- The nodes of `D(η)` lie at the layer `η`. -/
theorem layer_of_mem {η : Th} {n : Node} (h : n ∈ (spec η).nodes) : n.layer = η :=
  layer_of_mem_spec_nodes h

/-- The point codes filled in the stems of a legal datum are supported by `I_t`. -/
theorem stem_nodes {ξ : Th} {r : Cond} {x : LDatum} (h : r ∈ (spec ξ).legal x) {t : Node}
    {ζ : Om1} {y : PCode} (hy : x.t.stem t ζ = some y) : y.nodes ⊆ imageOf t := by
  rw [spec_legal] at h
  split_ifs at h
  · exact (h.2.2.2.2.1 t ζ y hy).1
  · rw [h.2.1] at hy
    simp [TData.empty] at hy
  · rw [h.2] at hy
    simp [LDatum.empty, TData.empty] at hy

theorem imageOf_par_subset (r : Node) : imageOf r.par ⊆ r.pred := by
  cases r with
  | cohen i =>
    intro n hn
    have : imageOf (Node.cohen i) = ∅ := rfl
    have hn' : n ∈ imageOf (Node.cohen i) := hn
    rw [this] at hn'
    exact hn'.elim
  | parent γ j i =>
    have : imageOf (Node.parent γ j i) = typeImage j := by
      unfold imageOf typeOf typeImage
      rfl
    show imageOf (Node.parent γ j i) ⊆ typeImage j
    rw [this]
  | rnode γ j i k =>
    have : imageOf (Node.parent γ j i) = typeImage j := by
      unfold imageOf typeOf typeImage
      rfl
    show imageOf (Node.parent γ j i) ⊆ insert (Node.parent γ j i) (typeImage j)
    rw [this]
    exact Set.subset_insert _ _

/-! ## The clique statement -/

section Clique

variable {H : Th → LayerSpec} {cv : Th → Word → Set (Cond × Word)}

/-- The conjunct of the clique statement for one factor `(r, n)` listing `S`. -/
def CliqueAt (ρ : Th) (x : PT H cv (ρ.succ : WithTop Th) (ρ : WithTop Th)) (r : Node)
    (S : Finset Om1) : Prop :=
  (∀ ξ ∈ S, x ⊩ (BForm.meets (inAAtom ρ r ξ)).val ∧
    x ⊩ (BForm.meets (filledAtom ρ.pred r.par ξ)).val) ∧
  ∀ ξ ∈ S, ∀ ξ' ∈ S, ξ ≠ ξ' → x ⊩ (adjF (slotBits ρ.pred r.par ξ) (slotBits ρ.pred r.par ξ')).val

theorem forces_cliqueRO {ρ : Th} {w : Word} {x : PT H cv (ρ.succ : WithTop Th) (ρ : WithTop Th)} :
    x ⊩ cliqueRO H cv ρ w ↔ ∀ r n, r.layer = ρ → CliqueAt ρ x r (w.fin r n) := by
  simp only [cliqueRO, forces_iInf, forces_inf, CliqueAt]

theorem CliqueAt.mono {ρ : Th} {x x' : PT H cv (ρ.succ : WithTop Th) (ρ : WithTop Th)} {r : Node}
    {S : Finset Om1} (h : CliqueAt ρ x r S) (hle : x' ≤ x) : CliqueAt ρ x' r S :=
  ⟨fun ξ hξ => ⟨(h.1 ξ hξ).1.mono hle, (h.1 ξ hξ).2.mono hle⟩,
    fun ξ hξ ξ' hξ' hne => (h.2 ξ hξ ξ' hξ' hne).mono hle⟩

theorem CliqueAt.subset {ρ : Th} {x : PT H cv (ρ.succ : WithTop Th) (ρ : WithTop Th)} {r : Node}
    {S S' : Finset Om1} (h : CliqueAt ρ x r S) (hS : S' ⊆ S) : CliqueAt ρ x r S' :=
  ⟨fun ξ hξ => h.1 ξ (hS hξ), fun ξ hξ ξ' hξ' hne => h.2 ξ (hS hξ) ξ' (hS hξ') hne⟩

theorem CliqueAt.empty {ρ : Th} {x : PT H cv (ρ.succ : WithTop Th) (ρ : WithTop Th)} {r : Node} :
    CliqueAt ρ x r ∅ :=
  ⟨by simp, by simp⟩

/-- The clique statement only depends on the part of the word at the layer `ρ`. -/
theorem cliqueRO_congr {ρ : Th} {w w' : Word} (h : w.atLayer ρ = w'.atLayer ρ) :
    cliqueRO H cv ρ w = cliqueRO H cv ρ w' := by
  have e : ∀ r n, r.layer = ρ → w.fin r n = w'.fin r n := fun r n hr => by
    have := congrArg (fun u => u.fin r n) h
    simpa only [fin_atLayer hr] using this
  unfold cliqueRO
  exact iInf_congr fun r => iInf_congr fun n => iInf_congr fun hr => by rw [e r n hr]

theorem cliqueVal_congr_w (H : Th → LayerSpec) {ρ : Th} {w w' : Word}
    (h : w.atLayer ρ = w'.atLayer ρ) : cliqueVal H ρ w = cliqueVal H ρ w' := by
  rw [cliqueVal_eq, cliqueVal_eq, cliqueRO_congr h]

end Clique

/-- `C_{ρ+1} * S_ρ` (the type of the clique statement at `ρ`). -/
abbrev PR (ρ : Th) : Type := PT spec (cliqueVal spec) (ρ.succ : WithTop Th) (ρ : WithTop Th)

theorem mem_PSet_R {ρ : Th} {p : Cond} {s : Word} :
    (p, s) ∈ PSet spec (cliqueVal spec) (ρ.succ : WithTop Th) (ρ : WithTop Th) ↔
      p ∈ Cs (ρ.succ : WithTop Th) ∧ p ∈ Sok (ρ : WithTop Th) s := Iff.rfl

theorem exists_of_mem_cliqueVal {ρ : Th} (hρ : ρ.IsR) {w : Word} {p : Cond} {s : Word}
    (h : (p, s) ∈ cliqueVal spec ρ w) :
    ∃ hm : (p, s) ∈ PSet spec (cliqueVal spec) (ρ.succ : WithTop Th) (ρ : WithTop Th),
      (⟨(p, s), hm⟩ : PR ρ) ⊩ cliqueRO spec (cliqueVal spec) ρ w := by
  rw [cliqueVal_spec, if_pos hρ] at h
  obtain ⟨⟨v, hm⟩, hx, hv⟩ := h
  dsimp only at hv
  subst hv
  exact ⟨hm, hx⟩

theorem mem_cliqueVal_of {ρ : Th} (hρ : ρ.IsR) {w : Word} {p : Cond} {s : Word}
    (hm : (p, s) ∈ PSet spec (cliqueVal spec) (ρ.succ : WithTop Th) (ρ : WithTop Th))
    (h : (⟨(p, s), hm⟩ : PR ρ) ⊩ cliqueRO spec (cliqueVal spec) ρ w) :
    (p, s) ∈ cliqueVal spec ρ w := by
  rw [cliqueVal_spec, if_pos hρ]
  exact ⟨_, h, rfl⟩

theorem sok_get {β : WithTop Th} {p : Cond} {w : Word} (hw : p ∈ Sok β w) {ρ : Th}
    (hρR : ρ.IsR) (hρβ : (ρ : WithTop Th) < β) (hne : w.atLayer ρ ≠ Word.empty) :
    ∃ hm : (p.restrict ρ.succ, w.below ρ) ∈ PSet spec (cliqueVal spec) (ρ.succ : WithTop Th)
      (ρ : WithTop Th), (⟨_, hm⟩ : PR ρ) ⊩ cliqueRO spec (cliqueVal spec) ρ w :=
  exists_of_mem_cliqueVal hρR (hw.2.2.2 ρ hρR hρβ hne)

/-- A legal word, cut below an earlier layer, is legal there (under the corresponding prefix). -/
theorem sok_below {β : WithTop Th} {p : Cond} {w : Word} (hw : p ∈ Sok β w) {ρ η : Th}
    (hρ : (ρ : WithTop Th) < β) (hη : ρ ≤ η) : p.restrict η ∈ Sok (ρ : WithTop Th) (w.below ρ) := by
  refine ⟨fin_restrict hw.1 _, ?_, fun r n h => hw.2.2.1 r n (fin_ne_of_restrict h),
    fun ρ' hρ'R hρ'ρ hne => ?_⟩
  · intro n hn
    obtain ⟨hnw, hnl⟩ := supp_restrict _ _ hn
    obtain ⟨η', -, hn'⟩ := hw.2.1 hnw
    refine ⟨η', ?_, hn'⟩
    rw [← layer_of_mem hn']
    exact WithTop.coe_lt_coe.2 hnl
  · have h' := WithTop.coe_lt_coe.1 hρ'ρ
    have e1 : (w.below ρ).atLayer ρ' = w.atLayer ρ' := atLayer_below w h'
    rw [below_below w h'.le, Cond.restrict_restrict_of_le _ ((Th.succ_le_of_lt h').trans hη), cliqueVal_congr_w spec e1]
    exact hw.2.2.2 ρ' hρ'R (lt_trans hρ'ρ hρ) (e1 ▸ hne)

/-! ## Induction on the layers -/

theorem withTop_induction {Q : WithTop Th → Prop}
    (h : ∀ β, (∀ ρ : Th, (ρ : WithTop Th) < β → Q ρ) → Q β) (β : WithTop Th) : Q β := by
  have hTh : ∀ ξ : Th, Q ξ := fun ξ =>
    (wellFounded_lt (α := Th)).induction ξ fun ξ ih =>
      h ξ fun ρ hρ => ih ρ (WithTop.coe_lt_coe.1 hρ)
  exact h β fun ρ _ => hTh ρ

/-! ### Projections and decided statements -/

section Proj

variable {P : Type} [Preorder P]

/-- An abstract restriction map: weaker, monotone, idempotent, and a reduction. -/
structure IsProj (π : P → P) : Prop where
  le_proj : ∀ x, x ≤ π x
  mono : ∀ ⦃x y : P⦄, x ≤ y → π x ≤ π y
  idem : ∀ x, π (π x) = π x
  red : ∀ ⦃x y : P⦄, y ≤ π x → ∃ z, z ≤ π y ∧ z ≤ x

/-- `φ` is decided by the projection. -/
def Det (π : P → P) (φ : RO P) : Prop := ∀ x, x ⊩ φ → π x ⊩ φ

variable {π : P → P}

theorem Det.iInf {ι : Sort*} {φ : ι → RO P} (h : ∀ i, Det π (φ i)) : Det π (⨅ i, φ i) :=
  fun x hx => forces_iInf.2 fun i => h i x (forces_iInf.1 hx i)

theorem Det.inf {φ ψ : RO P} (h1 : Det π φ) (h2 : Det π ψ) : Det π (φ ⊓ ψ) :=
  fun x hx => forces_inf.2 ⟨h1 x (forces_inf.1 hx).1, h2 x (forces_inf.1 hx).2⟩

theorem Det.compl (hπ : IsProj π) {φ : RO P} (h : Det π φ) : Det π φᶜ := by
  intro x hx
  rw [forces_compl] at hx ⊢
  intro y hy hyφ
  obtain ⟨z, hz1, hz2⟩ := hπ.red hy
  exact hx z hz2 (Forces.mono (h y hyφ) hz1)

theorem Det.iSup (hπ : IsProj π) {ι : Sort*} {φ : ι → RO P} (h : ∀ i, Det π (φ i)) :
    Det π (⨆ i, φ i) := by
  have e : (⨆ i, φ i) = (⨅ i, (φ i)ᶜ)ᶜ := by
    rw [compl_iInf]
    simp only [compl_compl]
  rw [e]
  exact Det.compl hπ (Det.iInf fun i => Det.compl hπ (h i))

theorem Det.meets (hπ : IsProj π) {A : Set P} (hA : ∀ a ∈ A, π a ∈ A) :
    Det π (BForm.meets A).val := by
  intro x hx
  rw [BForm.val_meets] at hx ⊢
  have hx : ∀ q ≤ x, ∃ r ≤ q, ∃ a ∈ A, r ≤ a := forces_biSup_ι.1 hx
  refine forces_biSup_ι.2 fun y hy => ?_
  obtain ⟨z, hz1, hz2⟩ := hπ.red hy
  obtain ⟨z', hz'z, a, ha, hz'a⟩ := hx z hz2
  have h1 : π z' ≤ π y := by
    have := hπ.mono (hz'z.trans hz1)
    rwa [hπ.idem] at this
  obtain ⟨u, hu1, hu2⟩ := hπ.red h1
  refine ⟨u, hu2, π a, hA a ha, ?_⟩
  rw [hπ.idem] at hu1
  exact hu1.trans (hπ.mono hz'a)

/-- All atoms of a formula satisfy `Q`. -/
def AllAtoms (Q : Set P → Prop) : BForm P → Prop
  | .meets A => Q A
  | .not φ => AllAtoms Q φ
  | .iInf φ => ∀ n, AllAtoms Q (φ n)
  | .iSup φ => ∀ n, AllAtoms Q (φ n)

section Atoms

variable {Q : Set P → Prop}

theorem allAtoms_meets {A : Set P} : AllAtoms Q (.meets A) ↔ Q A := Iff.rfl

theorem allAtoms_not {φ : BForm P} : AllAtoms Q (.not φ) ↔ AllAtoms Q φ := Iff.rfl

theorem allAtoms_iInf {φ : ℕ → BForm P} : AllAtoms Q (.iInf φ) ↔ ∀ n, AllAtoms Q (φ n) := Iff.rfl

theorem allAtoms_iSup {φ : ℕ → BForm P} : AllAtoms Q (.iSup φ) ↔ ∀ n, AllAtoms Q (φ n) := Iff.rfl

theorem allAtoms_and {φ ψ : BForm P} (h1 : AllAtoms Q φ) (h2 : AllAtoms Q ψ) :
    AllAtoms Q (BF.and φ ψ) := by
  unfold BF.and
  rw [allAtoms_iInf]
  intro n
  split
  · exact h1
  · exact h2

theorem allAtoms_or {φ ψ : BForm P} (h1 : AllAtoms Q φ) (h2 : AllAtoms Q ψ) :
    AllAtoms Q (BF.or φ ψ) := by
  unfold BF.or
  rw [allAtoms_iSup]
  intro n
  split
  · exact h1
  · exact h2

theorem allAtoms_bitF {x : Bits P} (hx : ∀ n b, Q (x n b)) (n : ℕ) (v : Fin 3) :
    AllAtoms Q (bitF x n v) := by
  unfold bitF
  split_ifs
  · exact hx n false
  · exact allAtoms_and (allAtoms_not.2 (hx n false)) (hx n true)
  · exact allAtoms_and (allAtoms_not.2 (hx n false)) (allAtoms_not.2 (hx n true))

theorem allAtoms_adjF {x x' : Bits P} (hx : ∀ n b, Q (x n b)) (hx' : ∀ n b, Q (x' n b)) :
    AllAtoms Q (adjF x x') := by
  unfold adjF
  rw [allAtoms_iSup]
  intro n
  exact allAtoms_or (allAtoms_and (allAtoms_bitF hx n 0) (allAtoms_bitF hx' n 1))
    (allAtoms_and (allAtoms_bitF hx n 1) (allAtoms_bitF hx' n 0))

end Atoms

theorem Det.bform (hπ : IsProj π) (φ : BForm P) (h : AllAtoms (fun A => ∀ a ∈ A, π a ∈ A) φ) :
    Det π φ.val := by
  induction φ with
  | meets A => exact Det.meets hπ h
  | not φ ih =>
    rw [BForm.val_not]
    exact Det.compl hπ (ih h)
  | iInf φ ih =>
    rw [BForm.val_iInf]
    exact Det.iInf fun n => ih n (h n)
  | iSup φ ih =>
    rw [BForm.val_iSup]
    exact Det.iSup hπ fun n => ih n (h n)

end Proj

/-! ### The restriction map of a two-step preorder -/

section PTProj

variable {H : Th → LayerSpec} {cv : Th → Word → Set (Cond × Word)} {α β : WithTop Th}

theorem PT.ext' {x y : PT H cv α β} (h : x.val = y.val) : x = y := by
  obtain ⟨xv, xm⟩ := x
  obtain ⟨yv, ym⟩ := y
  dsimp only at h
  subst h
  rfl

/-- `(p, s) ↦ (p, s|J)`. -/
def projJ (J : Set Node)
    (hR : ∀ p s, p ∈ inSWith H cv β s → p ∈ inSWith H cv β (s.restrict J))
    (x : PT H cv α β) : PT H cv α β :=
  ⟨(x.val.1, x.val.2.restrict J), x.mem.1, hR _ _ x.mem.2⟩

theorem projJ_isProj (J : Set Node)
    (hR : ∀ p s, p ∈ inSWith H cv β s → p ∈ inSWith H cv β (s.restrict J))
    (hRed : ∀ p ∈ Cset H α, ∀ s v, p ∈ inSWith H cv β s → p ∈ inSWith H cv β v → v.supp ⊆ J →
      v ≤ s.restrict J → p ∈ inSWith H cv β (v.merge s))
    (hMono : ∀ (q p : CT H α) s, q ≤ p → p.val ∈ inSWith H cv β s → q.val ∈ inSWith H cv β s) :
    IsProj (projJ (α := α) J hR) where
  le_proj x := ⟨le_rfl, le_restrict _ _⟩
  mono x y h := ⟨h.1, restrict_mono h.2⟩
  idem x := PT.ext' (by simp only [projJ, restrict_restrict, Set.inter_self])
  red := by
    intro x y h
    have hsupp : (y.val.2.restrict J).supp ⊆ J := supp_restrict_subset _ _
    have hle : y.val.2.restrict J ≤ x.val.2.restrict J := by
      have := restrict_mono (J := J) h.2
      rwa [projJ, restrict_restrict, Set.inter_self] at this
    refine ⟨⟨(y.val.1, (y.val.2.restrict J).merge x.val.2), y.mem.1,
      hRed _ y.mem.1 _ _ (hMono ⟨y.val.1, y.mem.1⟩ ⟨x.val.1, x.mem.1⟩ _ h.1 x.mem.2)
        (hR _ _ y.mem.2) hsupp hle⟩, ⟨le_rfl, merge_le_left hsupp hle⟩, ⟨h.1, merge_le_right _ _⟩⟩

theorem projJ_eq_self {J : Set Node} {hR} {x : PT H cv α β} (hx : x.val.2.supp ⊆ J) :
    projJ (α := α) J hR x = x :=
  PT.ext' (by simp only [projJ, restrict_eq_self hx])

/-- Slot atoms of parents of nodes of `J` are decided by `J`. -/
theorem slot_closed {ρ : Th} {J : Set Node} {hR}
    (hstem : ∀ (x : PT H cv (ρ.succ : WithTop Th) (ρ : WithTop Th)) (r : Node), r ∈ J →
      ∀ ξ y, (x.val.1 ρ.pred).t.stem r.par ξ = some y → y.nodes ⊆ J)
    {r : Node} (hr : r ∈ J) (ξ : Om1) (n : ℕ) (b : Bool) :
    ∀ a ∈ (slotBits ρ.pred r.par ξ : Bits (PT H cv (ρ.succ : WithTop Th) (ρ : WithTop Th))) n b,
      projJ J hR a ∈ (slotBits ρ.pred r.par ξ : Bits (PT H cv (ρ.succ : WithTop Th) (ρ : WithTop Th))) n b := by
  rintro a ⟨y, hy, w', hw', hle⟩
  exact ⟨y, hy, w', hw', restrict_le_of_supp hle fun m hm =>
    hstem a r hr ξ y hy (Set.mem_biUnion (x := w') ⟨n, b, hw'⟩ hm)⟩

/-- The clique statement of a word supported by `J` is decided by the `J`-part. -/
theorem det_cliqueRO {ρ : Th} {J : Set Node} {hR}
    (hπ : IsProj (projJ (α := (ρ.succ : WithTop Th)) (H := H) (cv := cv) (β := (ρ : WithTop Th)) J hR))
    (hstem : ∀ (x : PT H cv (ρ.succ : WithTop Th) (ρ : WithTop Th)) (r : Node), r ∈ J →
      ∀ ξ y, (x.val.1 ρ.pred).t.stem r.par ξ = some y → y.nodes ⊆ J)
    {w : Word} (hw : w.supp ⊆ J) : Det (projJ J hR) (cliqueRO H cv ρ w) := by
  unfold cliqueRO
  refine Det.iInf fun r => Det.iInf fun n => Det.iInf fun _ => Det.inf
    (Det.iInf fun ξ => Det.iInf fun _ =>
      Det.inf (Det.meets hπ fun a ha => ha) (Det.meets hπ fun a ha => ha))
    (Det.iInf fun ξ => Det.iInf fun hξ => Det.iInf fun ξ' => Det.iInf fun _ => Det.iInf fun _ =>
      Det.bform hπ _ ?_)
  have hr : r ∈ J := hw (mem_supp_of_fin (Finset.ne_empty_of_mem hξ))
  exact allAtoms_adjF (slot_closed hstem hr ξ) (slot_closed hstem hr ξ')

end PTProj

/-- At an `R` layer the stems of parents of nodes of a downward closed set use only nodes of it. -/
theorem stem_sub {cv : Th → Word → Set (Cond × Word)} {ρ : Th} (hρ : ρ.IsR) {J : Set Node}
    (hJd : DownClosed J) (x : PT spec cv (ρ.succ : WithTop Th) (ρ : WithTop Th)) (r : Node)
    (hr : r ∈ J) (ξ : Om1) (y : PCode) (hy : (x.val.1 ρ.pred).t.stem r.par ξ = some y) :
    y.nodes ⊆ J := by
  have hlt : ((Th.pred ρ : Th) : WithTop Th) < (ρ.succ : WithTop Th) :=
    WithTop.coe_lt_coe.2 ((Th.pred_lt hρ).trans (Th.lt_succ ρ))
  exact (stem_nodes (x.mem.1.2.2 _ hlt) hy).trans ((imageOf_par_subset r).trans (hJd r hr))

/-! ### Restriction and reduction -/

/-- Restriction to `J` preserves legality in `S_β`. -/
def RestrAt (J : Set Node) (β : WithTop Th) : Prop :=
  ∀ p w, p ∈ Sok β w → p ∈ Sok β (w.restrict J)

/-- A legal strengthening of `w|J` supported by `J` merges with `w`. -/
def RedAt (J : Set Node) (β : WithTop Th) : Prop :=
  ∀ p w v, p ∈ Sok β w → p ∈ Sok β v → v.supp ⊆ J → v ≤ w.restrict J → p ∈ Sok β (v.merge w)

theorem red_step {J : Set Node} {β : WithTop Th}
    (IH : ∀ ρ : Th, (ρ : WithTop Th) < β → RedAt J ρ) : RedAt J β := by
  intro p w v hw hv hvJ hvw
  refine ⟨fin_merge hv.1 hw.1, (supp_merge v w).trans (Set.union_subset hv.2.1 hw.2.1),
    fun r n h => ?_, fun ρ hρR hρβ hne => ?_⟩
  · rw [merge_fin] at h
    by_cases hv0 : v.fin r n = ∅
    · rw [hv0, Finset.empty_union] at h
      exact hw.2.2.1 r n h
    · exact hv.2.2.1 r n hv0
  have hdw := sok_below hw hρβ (Th.lt_succ ρ).le
  have hdv := sok_below hv hρβ (Th.lt_succ ρ).le
  have hdm : p.restrict ρ.succ ∈ Sok (ρ : WithTop Th) ((v.merge w).below ρ) := by
    rw [below_merge]
    refine IH ρ hρβ _ _ _ hdw hdv ((supp_restrict _ _).trans (Set.inter_subset_left.trans hvJ)) ?_
    rw [below_restrict]
    exact restrict_mono hvw
  have hC : p.restrict ρ.succ ∈ Cs (ρ.succ : WithTop Th) := by
    by_cases hvne : v.atLayer ρ = Word.empty
    · have hwne : w.atLayer ρ ≠ Word.empty := by
        intro hwe
        apply hne
        rw [atLayer_merge, hvne, hwe, merge_empty_left]
      exact (mem_PSet_R.1 (sok_get hw hρR hρβ hwne).1).1
    · exact (mem_PSet_R.1 (sok_get hv hρR hρβ hvne).1).1
  have hm : (p.restrict ρ.succ, (v.merge w).below ρ) ∈
      PSet spec (cliqueVal spec) (ρ.succ : WithTop Th) (ρ : WithTop Th) := mem_PSet_R.2 ⟨hC, hdm⟩
  refine mem_cliqueVal_of hρR hm (forces_cliqueRO.2 fun r n hr => ?_)
  by_cases hrJ : r ∈ J
  · have heq : (v.merge w).fin r n = v.fin r n := by
      rw [merge_fin]
      have := hvw.2 r n
      rw [restrict_fin, if_pos hrJ] at this
      exact Finset.union_eq_left.2 this
    rw [heq]
    by_cases hS : v.fin r n = ∅
    · rw [hS]
      exact CliqueAt.empty
    · obtain ⟨_, hxv⟩ := sok_get hv hρR hρβ (atLayer_ne_of_fin hr hS)
      exact (forces_cliqueRO.1 hxv r n hr).mono ⟨le_rfl, restrict_mono (merge_le_left hvJ hvw)⟩
  · have heq : (v.merge w).fin r n = w.fin r n := by
      rw [merge_fin, fin_empty_of_not_mem fun h => hrJ (hvJ h), Finset.empty_union]
    rw [heq]
    by_cases hS : w.fin r n = ∅
    · rw [hS]
      exact CliqueAt.empty
    · obtain ⟨_, hxw⟩ := sok_get hw hρR hρβ (atLayer_ne_of_fin hr hS)
      exact (forces_cliqueRO.1 hxw r n hr).mono ⟨le_rfl, restrict_mono (merge_le_right v w)⟩

theorem restr_step {J : Set Node} (hJd : DownClosed J) {β : WithTop Th}
    (IHr : ∀ ρ : Th, (ρ : WithTop Th) < β → RestrAt J ρ)
    (IHd : ∀ ρ : Th, (ρ : WithTop Th) < β → RedAt J ρ) : RestrAt J β := by
  intro p w hw
  refine ⟨fin_restrict hw.1 J, (supp_restrict _ _).trans (Set.inter_subset_left.trans hw.2.1),
    fun r n h => hw.2.2.1 r n (fin_ne_of_restrict h), fun ρ hρR hρβ hne => ?_⟩
  have hne' : w.atLayer ρ ≠ Word.empty := by
    intro he
    apply hne
    rw [← atLayer_restrict, he, empty_restrict]
  obtain ⟨hm, hx⟩ := sok_get hw hρR hρβ hne'
  have hR : ∀ p s, p ∈ inSWith spec (cliqueVal spec) (ρ : WithTop Th) s →
      p ∈ inSWith spec (cliqueVal spec) (ρ : WithTop Th) (s.restrict J) :=
    fun p s h => IHr ρ hρβ p s h
  have hπ : IsProj (projJ (α := (ρ.succ : WithTop Th)) J hR) :=
    projJ_isProj J hR (fun p _ s v h1 h2 h3 h4 => IHd ρ hρβ p s v h1 h2 h3 h4)
      (fun q p s hqp h =>
        inS_mono (WithTop.coe_le_coe.2 (Th.lt_succ ρ).le) ⟨q.mem, p.mem, hqp⟩ h)
  have hdet := det_cliqueRO hπ (stem_sub hρR hJd) (supp_restrict_subset w J)
  have hxJ : (⟨_, hm⟩ : PR ρ) ⊩ cliqueRO spec (cliqueVal spec) ρ (w.restrict J) := by
    refine forces_cliqueRO.2 fun r n hr => (forces_cliqueRO.1 hx r n hr).subset ?_
    rw [restrict_fin]
    split_ifs
    · exact subset_rfl
    · exact Finset.empty_subset _
  have h2 := hdet _ hxJ
  rw [← below_restrict]
  exact mem_cliqueVal_of hρR (projJ J hR ⟨_, hm⟩).mem h2

theorem restr_red_all {J : Set Node} (hJd : DownClosed J) :
    ∀ β : WithTop Th, RestrAt J β ∧ RedAt J β :=
  withTop_induction fun _ IH =>
    ⟨restr_step hJd (fun ρ h => (IH ρ h).1) (fun ρ h => (IH ρ h).2), red_step fun ρ h => (IH ρ h).2⟩

/-- The restriction map of `C_α * S_β` to `J`. -/
def projP {α β : WithTop Th} {J : Set Node} (hJd : DownClosed J) : Pt α β → Pt α β :=
  projJ (H := spec) (cv := cliqueVal spec) J fun p s h => (restr_red_all hJd β).1 p s h

theorem projP_isProj {α β : WithTop Th} (hβα : β ≤ α) {J : Set Node} (hJd : DownClosed J) :
    IsProj (projP (α := α) (β := β) hJd) :=
  projJ_isProj J _ (fun p _ s v h1 h2 h3 h4 => (restr_red_all hJd β).2 p s v h1 h2 h3 h4)
    (fun q p s hqp h => inS_mono hβα ⟨q.mem, p.mem, hqp⟩ h)

end L1

open L1

/-- Lemma 1, first part: restriction of a legal word to a downward closed set is legal. -/
theorem lemma1_restrict {α : WithTop Th} {J : Set Node} (hJ : J ⊆ Dlt α) (hJd : DownClosed J)
    {p : Cond} (hp : p ∈ Cs α) {w : Word} (hw : p ∈ Sok α w) : p ∈ Sok α (w.restrict J) :=
  (restr_red_all hJd α).1 p w hw

/-- Lemma 1: `s|J` is a reduction of `s`: every legal strengthening of `s|J` supported by `J`
merges with `s` into a common legal strengthening. -/
theorem lemma1_reduction {α : WithTop Th} {J : Set Node} (hJ : J ⊆ Dlt α) (hJd : DownClosed J)
    {p : Cond} (hp : p ∈ Cs α) {w v : Word} (hw : p ∈ Sok α w) (hv : p ∈ Sok α v)
    (hvJ : v.supp ⊆ J) (hvw : v ≤ w.restrict J) :
    p ∈ Sok α (v.merge w) ∧ v.merge w ≤ v ∧ v.merge w ≤ w :=
  ⟨(restr_red_all hJd α).2 p w v hw hv hvJ hvw, merge_le_left hvJ hvw, merge_le_right v w⟩

/-! ## `S[J]` is a complete suborder -/

/-- `C_α * S[J]`: the pairs of `C_α * S_β` whose word is supported by `J`. -/
abbrev PJ (α β : WithTop Th) (J : Set Node) : Type := {x : Pt α β // x.val.2.supp ⊆ J}

/-- Lemma 1: `C_α * S[J]` is a complete suborder of `C_α * S_β`. -/
theorem lemma1_completeEmb {α β : WithTop Th} (hβα : β ≤ α) {J : Set Node} (hJd : DownClosed J) :
    CompleteEmb (fun x : PJ α β J => (x.val : Pt α β)) where
  mono _ _ h := h
  incompat a b hab hc := by
    apply hab
    obtain ⟨z, hza, hzb⟩ := hc
    have hπ := projP_isProj hβα hJd
    exact ⟨⟨projP hJd z, supp_restrict_subset _ _⟩, (hπ.mono hza).trans_eq (projJ_eq_self a.prop),
      (hπ.mono hzb).trans_eq (projJ_eq_self b.prop)⟩
  reduction y := by
    have hπ := projP_isProj hβα hJd
    refine ⟨⟨projP hJd y, supp_restrict_subset _ _⟩, fun q hq => ?_⟩
    obtain ⟨z, hz1, hz2⟩ := hπ.red (show q.val ≤ projP hJd y from hq)
    exact ⟨z, hz1.trans_eq (projJ_eq_self q.prop), hz2⟩

/-- Lemma 1 for two downward closed sets `J ⊆ J'`: `S[J]` is a complete suborder of `S[J']`. -/
theorem lemma1_completeEmb_incl {α β : WithTop Th} (hβα : β ≤ α) {J J' : Set Node}
    (hJJ' : J ⊆ J') (hJd : DownClosed J) (hJ'd : DownClosed J') :
    CompleteEmb (fun x : PJ α β J => (⟨x.val, x.prop.trans hJJ'⟩ : PJ α β J')) where
  mono _ _ h := h
  incompat a b hab hc := by
    apply hab
    obtain ⟨z, hza, hzb⟩ := hc
    have hπ := projP_isProj hβα hJd
    exact ⟨⟨projP hJd z.val, supp_restrict_subset _ _⟩,
      (hπ.mono hza).trans_eq (projJ_eq_self a.prop), (hπ.mono hzb).trans_eq (projJ_eq_self b.prop)⟩
  reduction y := by
    have hπ := projP_isProj hβα hJd
    have hπ' := projP_isProj hβα hJ'd
    refine ⟨⟨projP hJd y.val, supp_restrict_subset _ _⟩, fun q hq => ?_⟩
    obtain ⟨z, hz1, hz2⟩ := hπ.red (show q.val ≤ projP hJd y.val from hq)
    have hz1' : z ≤ q.val := hz1.trans_eq (projJ_eq_self q.prop)
    exact ⟨⟨projP hJ'd z, supp_restrict_subset _ _⟩,
      (hπ'.mono hz1').trans_eq (projJ_eq_self (q.prop.trans hJJ')),
      (hπ'.mono hz2).trans_eq (projJ_eq_self y.prop)⟩

/-! ## The decomposition (7) -/

namespace L1

/-- Below the layer `β`, a word supported by `J ∪ L` (with `L ⊆ D(β)`) only uses `J`. -/
theorem below_restrict_eq {w : Word} {J L : Set Node} {β : Th} (hL : L ⊆ D β)
    (hw : w.supp ⊆ J ∪ L) : (w.restrict J).below β = w.below β := by
  rw [below_def, below_def, restrict_restrict]
  refine restrict_congr fun n hn => ?_
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rcases hw hn with hJ | hLn
  · exact hJ
  · exact absurd (layer_of_mem (hL hLn)) (ne_of_lt h)

theorem atLayer_restrict_L {w : Word} {L : Set Node} {β : Th} (hL : L ⊆ D β) :
    (w.atLayer β).restrict L = w.restrict L := by
  rw [atLayer_def, restrict_restrict]
  congr 1
  ext n
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  exact ⟨fun h => h.2, fun h => ⟨layer_of_mem (hL h), h⟩⟩

theorem lt_of_restrict_ne {α : WithTop Th} {β : Th} {L : Set Node} (hL : L ⊆ D β) {w : Word}
    (hw : w.supp ⊆ Dlt α) (hne : w.restrict L ≠ Word.empty) : (β : WithTop Th) < α := by
  obtain ⟨n, hn⟩ := exists_mem_supp hne
  obtain ⟨hnw, hnL⟩ := supp_restrict _ _ hn
  obtain ⟨η, hη, hnη⟩ := hw hnw
  rwa [← layer_of_mem hnη, layer_of_mem (hL hnL)] at hη

theorem isRNode_of_mem {β : Th} (hβ : β.IsR) {n : Node} (h : n ∈ D β) : n.IsRNode := by
  have h' : n ∈ (spec β).nodes := h
  rw [spec_nodes_R hβ] at h'
  obtain ⟨γ, j, i, k, rfl, -⟩ := h'
  trivial

theorem not_isRNode_of_mem {β : Th} (hβ : ¬ β.IsR) {n : Node} (h : n ∈ D β) : ¬ n.IsRNode := by
  have h' : n ∈ (spec β).nodes := h
  rw [spec_nodes] at h'
  unfold layerNodes at h'
  split_ifs at h'
  · obtain ⟨i, rfl⟩ := h'
    exact fun h => h
  · obtain ⟨j, i, τ, rfl, -⟩ := h'
    exact fun h => h
  · exact h'.elim

theorem decomp_fwd {α : WithTop Th} {β : Th} {J L : Set Node} (hJd : DownClosed J)
    (hL : L ⊆ D β) {p : Cond} {w : Word} (hw : w.supp ⊆ J ∪ L) (h : p ∈ Sok α w) :
    p ∈ Sok α (w.restrict J) ∧ (∀ r n, (w.restrict L).fin r n ≠ ∅ → r.IsRNode) ∧
      (w.restrict L ≠ Word.empty → (β : WithTop Th) < α ∧
        (p.restrict β.succ, (w.restrict J).below β) ∈ cliqueVal spec β (w.restrict L)) := by
  refine ⟨(restr_red_all hJd α).1 p w h, fun r n hr => h.2.2.1 r n (fin_ne_of_restrict hr),
    fun hne => ?_⟩
  have hβα := lt_of_restrict_ne hL h.2.1 hne
  refine ⟨hβα, ?_⟩
  by_cases hβR : β.IsR
  · have hne' : w.atLayer β ≠ Word.empty := by
      intro he
      apply hne
      rw [← atLayer_restrict_L hL, he, empty_restrict]
    obtain ⟨hm, hx⟩ := sok_get h hβR hβα hne'
    rw [below_restrict_eq hL hw]
    refine mem_cliqueVal_of hβR hm
      (forces_cliqueRO.2 fun r n hr => (forces_cliqueRO.1 hx r n hr).subset ?_)
    rw [restrict_fin]
    split_ifs
    · exact subset_rfl
    · exact Finset.empty_subset _
  · rw [cliqueVal_spec, if_neg hβR]
    exact Set.mem_univ _

theorem decomp_back {β : Th} {J L : Set Node} (hL : L ⊆ D β) :
    ∀ α : WithTop Th, ∀ (p : Cond) (w : Word),
    (∀ ρ : Th, ρ.IsR → (ρ : WithTop Th) < α → p.restrict ρ.succ ∈ Cs (ρ.succ : WithTop Th)) →
    w.Fin → w.supp ⊆ J ∪ L → p ∈ Sok α (w.restrict J) →
    (∀ r n, (w.restrict L).fin r n ≠ ∅ → r.IsRNode) →
    (w.restrict L ≠ Word.empty → (β : WithTop Th) < α ∧
      (p.restrict β.succ, (w.restrict J).below β) ∈ cliqueVal spec β (w.restrict L)) →
    p ∈ Sok α w := by
  refine withTop_induction fun α IH => ?_
  intro p w hp hwF hw hJ hLR hLc
  refine ⟨hwF, fun n hn => ?_, fun r n h => ?_, fun ρ hρR hρα hne => ?_⟩
  · rcases hw hn with hnJ | hnL
    · exact hJ.2.1 (mem_supp_restrict hn hnJ)
    · exact ⟨β, (hLc (ne_empty_of_mem_supp (mem_supp_restrict hn hnL))).1, hL hnL⟩
  · rcases hw (mem_supp_of_fin h) with hrJ | hrL
    · exact hJ.2.2.1 r n (by rw [restrict_fin, if_pos hrJ]; exact h)
    · exact hLR r n (by rw [restrict_fin, if_pos hrL]; exact h)
  · have hC := hp ρ hρR hρα
    have hS : p.restrict ρ.succ ∈ Sok (ρ : WithTop Th) (w.below ρ) := by
      refine IH ρ hρα (p.restrict ρ.succ) (w.below ρ) (fun ρ' hρ'R hρ'ρ => ?_) (fin_restrict hwF _)
        ((supp_restrict _ _).trans (Set.inter_subset_left.trans hw)) ?_
        (fun r n h => hLR r n (fin_ne_of_restrict (by rwa [below_restrict] at h))) (fun hne' => ?_)
      · rw [Cond.restrict_restrict_of_le _ (Th.succ_le_succ_iff.2 (WithTop.coe_lt_coe.1 hρ'ρ).le)]
        exact hp ρ' hρ'R (hρ'ρ.trans hρα)
      · rw [below_restrict]
        exact sok_below hJ hρα (Th.lt_succ ρ).le
      · obtain ⟨n, hn⟩ := exists_mem_supp hne'
        obtain ⟨hnw, hnL⟩ := supp_restrict _ _ hn
        obtain ⟨hnw', hnρ⟩ := supp_restrict _ _ hnw
        have hβρ : β < ρ := by
          rw [← layer_of_mem (hL hnL)]
          exact hnρ
        have hwL : w.restrict L ≠ Word.empty := ne_empty_of_mem_supp (mem_supp_restrict hnw' hnL)
        obtain ⟨-, hcl⟩ := hLc hwL
        have e1 : (w.below ρ).restrict L = w.restrict L := by
          rw [below_def, restrict_restrict]
          congr 1
          ext m
          simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
          exact ⟨fun h => h.2, fun h => ⟨by rw [layer_of_mem (hL h)]; exact hβρ, h⟩⟩
        have e2 : ((w.below ρ).restrict J).below β = (w.restrict J).below β := by
          rw [below_restrict, below_below _ hβρ.le]
        have e3 : (p.restrict ρ.succ).restrict β.succ = p.restrict β.succ :=
          Cond.restrict_restrict_of_le _ (Th.succ_le_succ_iff.2 hβρ.le)
        refine ⟨WithTop.coe_lt_coe.2 hβρ, ?_⟩
        rw [e1, e2, e3]
        exact hcl
    have hm : (p.restrict ρ.succ, w.below ρ) ∈
        PSet spec (cliqueVal spec) (ρ.succ : WithTop Th) (ρ : WithTop Th) := mem_PSet_R.2 ⟨hC, hS⟩
    refine mem_cliqueVal_of hρR hm (forces_cliqueRO.2 fun r n hr => ?_)
    by_cases hS0 : w.fin r n = ∅
    · rw [hS0]
      exact CliqueAt.empty
    · have hle : w.below ρ ≤ (w.restrict J).below ρ := by
        rw [← below_restrict]
        exact le_restrict _ _
      rcases hw (mem_supp_of_fin hS0) with hrJ | hrL
      · have hfin : (w.restrict J).fin r n = w.fin r n := by rw [restrict_fin, if_pos hrJ]
        obtain ⟨_, hxJ⟩ := sok_get hJ hρR hρα (atLayer_ne_of_fin hr (by rw [hfin]; exact hS0))
        have := (forces_cliqueRO.1 hxJ r n hr).mono (x' := ⟨_, hm⟩) ⟨le_rfl, hle⟩
        rwa [hfin] at this
      · have hρβ : ρ = β := hr.symm.trans (layer_of_mem (hL hrL))
        subst hρβ
        have hfin : (w.restrict L).fin r n = w.fin r n := by rw [restrict_fin, if_pos hrL]
        have hwL : w.restrict L ≠ Word.empty :=
          ne_empty_of_mem_supp (mem_supp_of_fin (n := n) (by rw [hfin]; exact hS0))
        obtain ⟨-, hcl⟩ := hLc hwL
        obtain ⟨_, hxL⟩ := exists_of_mem_cliqueVal hρR hcl
        have := (forces_cliqueRO.1 hxL r n hr).mono (x' := ⟨_, hm⟩) ⟨le_rfl, hle⟩
        rwa [hfin] at this

/-- An order isomorphism is a complete embedding. -/
theorem completeEmb_of_orderIso {P Q : Type} [Preorder P] [Preorder Q] (e : P ≃o Q) :
    CompleteEmb e where
  mono _ _ h := e.monotone h
  incompat a b hab hc := hab (by
    obtain ⟨z, h1, h2⟩ := hc
    exact ⟨e.symm z, by simpa using e.symm.monotone h1, by simpa using e.symm.monotone h2⟩)
  reduction p := ⟨e.symm p, fun q hq => ⟨e q, le_rfl, by simpa using e.monotone hq⟩⟩

end L1

open L1

/-- Lemma 1, decomposition (7), legality form.  Let `L ⊆ D(β)` and let `J` be downward closed.  A
word `w` supported by `J ∪ L` is legal iff `w|J` is legal and, if `w|L` is not empty, `β < α` and
`(w|J)|<β` (together with the prefix `p|β+1`) forces that the finite sets listed by `w|L` at the layer
`β` are cliques.  (At a layer that is not an `R` layer the last condition is empty, see
`lemma1_decomp_notR`.) -/
theorem lemma1_decomp {α : WithTop Th} {β : Th} {J L : Set Node} (hJd : DownClosed J)
    (hL : L ⊆ D β) {p : Cond} (hp : p ∈ Cs α) {w : Word} (hwF : w.Fin) (hw : w.supp ⊆ J ∪ L) :
    p ∈ Sok α w ↔ p ∈ Sok α (w.restrict J) ∧ (∀ r n, (w.restrict L).fin r n ≠ ∅ → r.IsRNode) ∧
      (w.restrict L ≠ Word.empty → (β : WithTop Th) < α ∧
        (p.restrict β.succ, (w.restrict J).below β) ∈ cliqueVal spec β (w.restrict L)) :=
  ⟨decomp_fwd hJd hL hw, fun h => decomp_back hL α p w
    (fun _ _ hρ => restrict_mem_Cset hp (Th.succ_le_of_coe_lt hρ)) hwF hw h.1 h.2.1 h.2.2⟩

/-- Lemma 1, decomposition (7) at an `R` layer `β`: `w` (supported by `J ∪ L`, `L ⊆ D(β)`) is
legal iff `w|J` is legal and, when `w|L` is not empty, `β < α` and `(w|J)|<β` forces that the
finite sets listed by `w|L` are cliques. -/
theorem lemma1_decomp_R {α : WithTop Th} {β : Th} (hβR : β.IsR) {J L : Set Node}
    (hJd : DownClosed J) (hL : L ⊆ D β) {p : Cond} (hp : p ∈ Cs α) {w : Word} (hwF : w.Fin)
    (hw : w.supp ⊆ J ∪ L) :
    p ∈ Sok α w ↔ p ∈ Sok α (w.restrict J) ∧ (w.restrict L ≠ Word.empty →
      (β : WithTop Th) < α ∧
        (p.restrict β.succ, (w.restrict J).below β) ∈ cliqueVal spec β (w.restrict L)) := by
  have hR : ∀ r n, (w.restrict L).fin r n ≠ ∅ → r.IsRNode := fun r n h =>
    isRNode_of_mem hβR (hL (supp_restrict_subset w L (mem_supp_of_fin h)))
  rw [lemma1_decomp hJd hL hp hwF hw]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hR, h.2⟩⟩

/-- Lemma 1, decomposition (7) at a layer that is not an `R` layer (e.g. the Cohen layer, where
the second factor is the Cohen product on `L`): `w` is legal iff `w|J` is legal. -/
theorem lemma1_decomp_notR {α : WithTop Th} {β : Th} (hβR : ¬ β.IsR) {J L : Set Node}
    (hJd : DownClosed J) (hL : L ⊆ D β) {p : Cond} (hp : p ∈ Cs α) {w : Word} (hwF : w.Fin)
    (hw : w.supp ⊆ J ∪ L) :
    p ∈ Sok α w ↔ p ∈ Sok α (w.restrict J) ∧ (∀ r n, (w.restrict L).fin r n = ∅) ∧
      (w.restrict L ≠ Word.empty → (β : WithTop Th) < α) := by
  rw [lemma1_decomp hJd hL hp hwF hw, cliqueVal_spec, if_neg hβR]
  have : (∀ r n, (w.restrict L).fin r n ≠ ∅ → r.IsRNode) ↔ ∀ r n, (w.restrict L).fin r n = ∅ := by
    constructor
    · intro h r n
      by_contra hne
      exact not_isRNode_of_mem hβR (hL (supp_restrict_subset w L (mem_supp_of_fin hne))) (h r n hne)
    · intro h r n hne
      exact absurd (h r n) hne
  simp only [this, Set.mem_univ, and_true]

/-- The concrete pairs `(b, a)` of `B * K` in (7), over `C_α`: `b ∈ S[J]` is legal, `a` is a finite
word supported by `L` (finite sets at the factors `(r, n)`, `r ∈ L`; Cohen strings at the Cohen
layer), and `b|<β` forces that the sets listed by `a` are cliques. -/
def BKSet (α : WithTop Th) (β : Th) (J L : Set Node) : Set (Cond × Word × Word) :=
  {x | x.1 ∈ Cs α ∧ x.1 ∈ Sok α x.2.1 ∧ x.2.1.supp ⊆ J ∧ x.2.2.Fin ∧ x.2.2.supp ⊆ L ∧
    (∀ r n, x.2.2.fin r n ≠ ∅ → r.IsRNode) ∧
    (x.2.2 ≠ Word.empty → (x.1.restrict β.succ, x.2.1.below β) ∈ cliqueVal spec β x.2.2)}

/-- `C_α * (B * K)` in (7), as concrete triples `(p, b, a)`. -/
structure BK (α : WithTop Th) (β : Th) (J L : Set Node) : Type where
  val : Cond × Word × Word
  mem : val ∈ BKSet α β J L

instance (α : WithTop Th) (β : Th) (J L : Set Node) : Preorder (BK α β J L) where
  le x y := (⟨x.val.1, x.mem.1⟩ : C α) ≤ ⟨y.val.1, y.mem.1⟩ ∧ x.val.2.1 ≤ y.val.2.1 ∧
    x.val.2.2 ≤ y.val.2.2
  le_refl _ := ⟨le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

theorem BK.ext {α : WithTop Th} {β : Th} {J L : Set Node} {x y : BK α β J L}
    (h : x.val = y.val) : x = y := by
  obtain ⟨xv, xm⟩ := x
  obtain ⟨yv, ym⟩ := y
  dsimp only at h
  subst h
  rfl

section BKIso

variable {α : WithTop Th} {β : Th} {J L : Set Node}

theorem bk_merge_mem (hβ : (β : WithTop Th) < α) (hJd : DownClosed J) (hL : L ⊆ D β)
    (hJL : Disjoint J L) (x : BK α β J L) :
    (x.val.1, x.val.2.1.merge x.val.2.2) ∈ PSet spec (cliqueVal spec) α α ∧
      (x.val.2.1.merge x.val.2.2).supp ⊆ J ∪ L := by
  obtain ⟨⟨p, b, a⟩, hp, hb, hbJ, haF, haL, haR, hcl⟩ := x
  dsimp only at *
  have hs : (b.merge a).supp ⊆ J ∪ L := (supp_merge b a).trans (Set.union_subset_union hbJ haL)
  have e1 := merge_restrict_left hbJ haL hJL
  have e2 := merge_restrict_right hbJ haL hJL
  refine ⟨⟨hp, (lemma1_decomp hJd hL hp (fin_merge hb.1 haF) hs).2
    ⟨by rw [e1]; exact hb, by rw [e2]; exact haR, fun hne => ⟨hβ, ?_⟩⟩⟩, hs⟩
  rw [e2] at hne
  rw [e1, e2]
  exact hcl hne

/-- `(p, b, a) ↦ (p, b ∪ a)`. -/
def bkTo (hβ : (β : WithTop Th) < α) (hJd : DownClosed J) (hL : L ⊆ D β) (hJL : Disjoint J L)
    (x : BK α β J L) : PJ α α (J ∪ L) :=
  ⟨⟨(x.val.1, x.val.2.1.merge x.val.2.2), (bk_merge_mem hβ hJd hL hJL x).1⟩,
    (bk_merge_mem hβ hJd hL hJL x).2⟩

theorem bk_restrict_mem (hJd : DownClosed J) (hL : L ⊆ D β) (y : PJ α α (J ∪ L)) :
    (y.val.val.1, y.val.val.2.restrict J, y.val.val.2.restrict L) ∈ BKSet α β J L := by
  obtain ⟨⟨⟨p, w⟩, hp, hw⟩, hs⟩ := y
  dsimp only at *
  have h := decomp_fwd (β := β) hJd hL hs hw
  exact ⟨hp, h.1, supp_restrict_subset _ _, fin_restrict hw.1 _, supp_restrict_subset _ _, h.2.1,
    fun hne => (h.2.2 hne).2⟩

/-- `(p, w) ↦ (p, w|J, w|L)`. -/
def bkOf (hJd : DownClosed J) (hL : L ⊆ D β) (y : PJ α α (J ∪ L)) : BK α β J L :=
  ⟨(y.val.val.1, y.val.val.2.restrict J, y.val.val.2.restrict L), bk_restrict_mem hJd hL y⟩

theorem bkTo_le_iff (hβ : (β : WithTop Th) < α) (hJd : DownClosed J) (hL : L ⊆ D β)
    (hJL : Disjoint J L) (x y : BK α β J L) :
    bkTo hβ hJd hL hJL x ≤ bkTo hβ hJd hL hJL y ↔ x ≤ y := by
  obtain ⟨⟨p, b, a⟩, hx⟩ := x
  obtain ⟨⟨p', b', a'⟩, hy⟩ := y
  have hbJ : b.supp ⊆ J := hx.2.2.1
  have haL : a.supp ⊆ L := hx.2.2.2.2.1
  have hbJ' : b'.supp ⊆ J := hy.2.2.1
  have haL' : a'.supp ⊆ L := hy.2.2.2.2.1
  constructor
  · rintro ⟨h1, h2⟩
    change b.merge a ≤ b'.merge a' at h2
    refine ⟨h1, ?_, ?_⟩
    · have := restrict_mono (J := J) h2
      rwa [merge_restrict_left hbJ haL hJL, merge_restrict_left hbJ' haL' hJL] at this
    · have := restrict_mono (J := L) h2
      rwa [merge_restrict_right hbJ haL hJL, merge_restrict_right hbJ' haL' hJL] at this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_⟩
    change b.merge a ≤ b'.merge a'
    refine le_of_restrict ((supp_merge b' a').trans (Set.union_subset_union hbJ' haL')) ?_ ?_
    · rw [merge_restrict_left hbJ haL hJL, merge_restrict_left hbJ' haL' hJL]
      exact h2
    · rw [merge_restrict_right hbJ haL hJL, merge_restrict_right hbJ' haL' hJL]
      exact h3

/-- Lemma 1, (7): `C_α * S[J ∪ L] ≃ C_α * (B * K)` with `B = S[J]`, `K` the product of the
factors of `L` (the clique forcings at an `R` layer, the Cohen product at the Cohen layer), the
pairs of `B * K` being the concrete pairs `(b, a)` with `b` forcing `a ∈ K`. -/
def bkIso (hβ : (β : WithTop Th) < α) (hJd : DownClosed J) (hL : L ⊆ D β) (hJL : Disjoint J L) :
    BK α β J L ≃o PJ α α (J ∪ L) where
  toFun := bkTo hβ hJd hL hJL
  invFun := bkOf hJd hL
  left_inv x := by
    apply BK.ext
    obtain ⟨⟨p, b, a⟩, hx⟩ := x
    have hbJ : b.supp ⊆ J := hx.2.2.1
    have haL : a.supp ⊆ L := hx.2.2.2.2.1
    change (p, (b.merge a).restrict J, (b.merge a).restrict L) = (p, b, a)
    rw [merge_restrict_left hbJ haL hJL, merge_restrict_right hbJ haL hJL]
  right_inv y := by
    apply Subtype.ext
    apply PT.ext'
    obtain ⟨⟨⟨p, w⟩, hm⟩, hs⟩ := y
    change (p, (w.restrict J).merge (w.restrict L)) = (p, w)
    rw [restrict_merge_self hs hJL]
  map_rel_iff' {x y} := bkTo_le_iff hβ hJd hL hJL x y

theorem bkIso_apply (hβ : (β : WithTop Th) < α) (hJd : DownClosed J) (hL : L ⊆ D β)
    (hJL : Disjoint J L) (x : BK α β J L) :
    ((bkIso hβ hJd hL hJL x).val.val) = (x.val.1, x.val.2.1.merge x.val.2.2) := rfl

theorem bkIso_symm_apply (hβ : (β : WithTop Th) < α) (hJd : DownClosed J) (hL : L ⊆ D β)
    (hJL : Disjoint J L) (y : PJ α α (J ∪ L)) :
    ((bkIso hβ hJd hL hJL).symm y).val =
      (y.val.val.1, y.val.val.2.restrict J, y.val.val.2.restrict L) := rfl

/-- `C_α * B` is a complete suborder of `C_α * (B * K)` via `(p, b) ↦ (p, b, ∅)`. -/
theorem bk_completeEmb (hβ : (β : WithTop Th) < α) (hJd : DownClosed J) (hL : L ⊆ D β)
    (hJL : Disjoint J L) (hJLd : DownClosed (J ∪ L)) :
    CompleteEmb (fun x : PJ α α J =>
      (bkIso hβ hJd hL hJL).symm ⟨x.val, x.prop.trans Set.subset_union_left⟩) :=
  (completeEmb_of_orderIso (bkIso hβ hJd hL hJL).symm).comp
    (lemma1_completeEmb_incl le_rfl Set.subset_union_left hJd hJLd)

/-- The image of `(p, b)` in `C_α * (B * K)` is `(p, b, ∅)`. -/
theorem bk_completeEmb_apply (hβ : (β : WithTop Th) < α) (hJd : DownClosed J) (hL : L ⊆ D β)
    (hJL : Disjoint J L) (x : PJ α α J) :
    ((bkIso hβ hJd hL hJL).symm ⟨x.val, x.prop.trans Set.subset_union_left⟩).val =
      (x.val.val.1, x.val.val.2, Word.empty) := by
  rw [bkIso_symm_apply]
  dsimp only
  rw [restrict_eq_self x.prop,
    restrict_eq_empty fun n hn hnL => Set.disjoint_left.1 hJL (x.prop hn) hnL]

end BKIso

end

end OCA
