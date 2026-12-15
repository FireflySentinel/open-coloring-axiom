import OCA.Construction.API
import OCA.Construction.Unfold
import OCA.Codes.Eval
import OCA.Codes.Proj

/-!
# Lemma 4.1: suborders of `S_α` and the factorization (6)

In `V[H_α]`:

* (i) At `γ ≤ α` the order `S_γ` and the forcing tests in (2) agree with those computed in
  `V[H_γ]`.  Legality of a word in `S_β` (`β ≤ γ`) only reads the prefix below `γ`
  (`sok_restrict_iff`); the restriction `(p, s) ↦ (p|γ, s)` is a projection of `C_α * S_β` onto
  `C_γ * S_β` (`resP`, `resP_isProj`), and every statement about codes read in the `S` generic
  (membership in a color, equality and adjacency of points) has in `C_α * S_β` the value pulled back
  from `C_γ * S_β` (`forces_memF_resP`, `forces_adjF_resP`, `forces_eqF_resP`); in particular the
  test of (2) computed in `V[H_γ]` is the test computed in `V[H_α]` (`forcedOne_memF_restrict_iff`).
* (ii) For downward closed `J` the order `S[J]` is complete in `S_α` and `s|J` is a reduction of
  `s` (`factor_restrict`, `factor_reduction`, `factor_completeEmb`, `factor_completeEmb_incl`).
* (iii) The factorization (6): if `J` is downward closed and `L ⊆ D(β) \ J`, a word on `J ∪ L` is
  legal iff its restriction to `J` is legal and, when it writes on `L`, `β < α` and the part below
  `β` forces that the finite sets written on `L` lie in the factors `K_t` (`factor_decomp`); at
  `β = 0` the part on `L` is a Cohen word (`factor_decomp_zero`); and the order isomorphism
  `bkIso : B * K ≃o C_α * S[J ∪ L]` with the concrete pairs `(b, a)`, `b ∈ B = S[J]` forcing
  `a ∈ K` (`BK`), with `C_α * B` completely embedded by `(p, b) ↦ (p, b, ∅)` (`bk_completeEmb`).

The proof is by induction on the stages.  The key point for restriction is that the clique
statement of a word supported by `J` is decided by the `J`-part of the pair (`Det`,
`det_cliqueRO`): its atoms only read the condition and the words of the codes written at the
nodes of `J`, which are supported by their predecessors.
-/

namespace OCA

open Classical

noncomputable section

namespace Fac

/-! ## Words -/

theorem word_ext {w v : Word} (h1 : ∀ i, w.str i = v.str i) (h2 : ∀ r, w.fin r = v.fin r) :
    w = v := by
  obtain ⟨ws, wf⟩ := w
  obtain ⟨vs, vf⟩ := v
  have e1 : ws = vs := funext h1
  have e2 : wf = vf := funext h2
  subst e1 e2
  rfl

theorem restrict_str (w : Word) (J : Set Node) (i : Dl) :
    (w.restrict J).str i = if Node.cohen i ∈ J then w.str i else [] := rfl

theorem restrict_fin (w : Word) (J : Set Node) (r : Node) :
    (w.restrict J).fin r = if r ∈ J then w.fin r else ∅ := rfl

theorem merge_str (v w : Word) (i : Dl) :
    (v.merge w).str i = if w.str i <+: v.str i then v.str i else w.str i := rfl

theorem merge_fin (v w : Word) (r : Node) : (v.merge w).fin r = v.fin r ∪ w.fin r := rfl

theorem empty_str (i : Dl) : Word.empty.str i = [] := rfl

theorem empty_fin (r : Node) : Word.empty.fin r = ∅ := rfl

theorem mem_supp_of_str {w : Word} {i : Dl} (h : w.str i ≠ []) : Node.cohen i ∈ w.supp :=
  Or.inl ⟨i, rfl, h⟩

theorem mem_supp_of_fin {w : Word} {r : Node} (h : w.fin r ≠ ∅) : r ∈ w.supp :=
  Or.inr h

theorem str_nil_of_not_mem {w : Word} {i : Dl} (h : Node.cohen i ∉ w.supp) : w.str i = [] := by
  by_contra hne
  exact h (mem_supp_of_str hne)

theorem fin_empty_of_not_mem {w : Word} {r : Node} (h : r ∉ w.supp) : w.fin r = ∅ := by
  by_contra hne
  exact h (mem_supp_of_fin hne)

theorem supp_restrict (w : Word) (J : Set Node) : (w.restrict J).supp ⊆ w.supp ∩ J := by
  rintro n (⟨i, rfl, hi⟩ | hm)
  · rw [restrict_str] at hi
    split_ifs at hi with h
    · exact ⟨mem_supp_of_str hi, h⟩
    · exact absurd rfl hi
  · have hm' : (w.restrict J).fin n ≠ ∅ := hm
    rw [restrict_fin] at hm'
    split_ifs at hm' with h
    · exact ⟨mem_supp_of_fin hm', h⟩
    · exact absurd rfl hm'

theorem supp_restrict_subset (w : Word) (J : Set Node) : (w.restrict J).supp ⊆ J :=
  (supp_restrict w J).trans Set.inter_subset_right

theorem fin_ne_of_restrict {w : Word} {J : Set Node} {r : Node}
    (h : (w.restrict J).fin r ≠ ∅) : w.fin r ≠ ∅ := by
  rw [restrict_fin] at h
  split_ifs at h
  · exact h
  · exact absurd rfl h

theorem mem_supp_restrict {w : Word} {J : Set Node} {n : Node} (hn : n ∈ w.supp) (hnJ : n ∈ J) :
    n ∈ (w.restrict J).supp := by
  rcases hn with ⟨i, rfl, hi⟩ | hm
  · exact mem_supp_of_str (by rw [restrict_str, ite_eq_left hnJ]; exact hi)
  · exact mem_supp_of_fin (by rw [restrict_fin, ite_eq_left hnJ]; exact hm)

theorem ne_empty_of_mem_supp {w : Word} {n : Node} (h : n ∈ w.supp) : w ≠ Word.empty := by
  rintro rfl
  rcases h with ⟨i, -, hi⟩ | hm
  · exact hi rfl
  · exact hm rfl

theorem exists_mem_supp {w : Word} (h : w ≠ Word.empty) : ∃ n, n ∈ w.supp := by
  by_contra hc
  apply h
  apply word_ext
  · intro i
    by_contra hi
    exact hc ⟨_, mem_supp_of_str hi⟩
  · intro r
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
      · rw [ite_eq_left hK, ite_eq_left ((h _ hs).1 hK)]
      · rw [ite_eq_right hK, ite_eq_right (fun h' => hK ((h _ hs).2 h'))]
    · rw [str_nil_of_not_mem hs]
      simp
  · intro r
    rw [restrict_fin, restrict_fin]
    by_cases hs : r ∈ w.supp
    · by_cases hK : r ∈ K
      · rw [ite_eq_left hK, ite_eq_left ((h _ hs).1 hK)]
      · rw [ite_eq_right hK, ite_eq_right (fun h' => hK ((h _ hs).2 h'))]
    · rw [fin_empty_of_not_mem hs]
      simp

theorem restrict_eq_self {w : Word} {J : Set Node} (h : w.supp ⊆ J) : w.restrict J = w := by
  apply word_ext
  · intro i
    rw [restrict_str]
    split_ifs with hi
    · rfl
    · exact (str_nil_of_not_mem fun h' => hi (h h')).symm
  · intro r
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
  · intro r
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
  · intro r
    by_cases h1 : r ∈ J <;> by_cases h2 : r ∈ K <;> simp [restrict_fin, h1, h2]

theorem restrict_comm (w : Word) (J K : Set Node) :
    (w.restrict J).restrict K = (w.restrict K).restrict J := by
  rw [restrict_restrict, restrict_restrict, Set.inter_comm]

theorem empty_restrict (J : Set Node) : Word.empty.restrict J = Word.empty := by
  apply word_ext
  · intro i
    rw [restrict_str, empty_str]
    split_ifs <;> rfl
  · intro r
    rw [restrict_fin, empty_fin]
    split_ifs <;> rfl

theorem merge_restrict (v w : Word) (J : Set Node) :
    (v.merge w).restrict J = (v.restrict J).merge (w.restrict J) := by
  apply word_ext
  · intro i
    by_cases h : Node.cohen i ∈ J <;> simp [restrict_str, merge_str, h]
  · intro r
    by_cases h : r ∈ J <;> simp [restrict_fin, merge_fin, h]

theorem merge_empty_right (b : Word) : b.merge Word.empty = b := by
  apply word_ext
  · intro i
    simp [merge_str, empty_str]
  · intro r
    simp [merge_fin, empty_fin]

theorem merge_empty_left (a : Word) : Word.empty.merge a = a := by
  apply word_ext
  · intro i
    rw [merge_str, empty_str]
    split_ifs with h
    · exact (List.prefix_nil.1 h).symm
    · rfl
  · intro r
    simp [merge_fin, empty_fin]

/-! ### Order -/

theorem le_restrict (w : Word) (J : Set Node) : w ≤ w.restrict J := by
  refine ⟨fun i => ?_, fun r => ?_⟩
  · rw [restrict_str]
    split_ifs
    · exact List.prefix_refl _
    · exact List.nil_prefix
  · rw [restrict_fin]
    split_ifs
    · exact subset_rfl
    · exact Finset.empty_subset _

theorem restrict_mono {w v : Word} {J : Set Node} (h : w ≤ v) : w.restrict J ≤ v.restrict J := by
  refine ⟨fun i => ?_, fun r => ?_⟩
  · rw [restrict_str, restrict_str]
    split_ifs
    · exact h.1 i
    · exact List.nil_prefix
  · rw [restrict_fin, restrict_fin]
    split_ifs
    · exact h.2 r
    · exact subset_rfl

theorem restrict_le_of_supp {w v : Word} {J : Set Node} (h : w ≤ v) (hv : v.supp ⊆ J) :
    w.restrict J ≤ v := by
  refine ⟨fun i => ?_, fun r => ?_⟩
  · rw [restrict_str]
    split_ifs with hi
    · exact h.1 i
    · rw [str_nil_of_not_mem fun h' => hi (hv h')]
  · rw [restrict_fin]
    split_ifs with hr
    · exact h.2 r
    · rw [fin_empty_of_not_mem fun h' => hr (hv h')]

theorem merge_le_right (v w : Word) : v.merge w ≤ w := by
  refine ⟨fun i => ?_, fun r => ?_⟩
  · rw [merge_str]
    split_ifs with h
    · exact h
    · exact List.prefix_refl _
  · rw [merge_fin]
    exact Finset.subset_union_right

theorem merge_le_left {v w : Word} {J : Set Node} (hvJ : v.supp ⊆ J) (hvw : v ≤ w.restrict J) :
    v.merge w ≤ v := by
  refine ⟨fun i => ?_, fun r => ?_⟩
  · rw [merge_str]
    split_ifs with h
    · exact List.prefix_refl _
    · by_cases hi : Node.cohen i ∈ J
      · have := hvw.1 i
        rw [restrict_str, ite_eq_left hi] at this
        exact absurd this h
      · rw [str_nil_of_not_mem fun h' => hi (hvJ h')]
        exact List.nil_prefix
  · rw [merge_fin]
    exact Finset.subset_union_left

/-- A word supported by `J ∪ L` is determined in the order by its restrictions to `J` and `L`. -/
theorem le_of_restrict {w' w : Word} {J L : Set Node} (hw : w.supp ⊆ J ∪ L)
    (h1 : w'.restrict J ≤ w.restrict J) (h2 : w'.restrict L ≤ w.restrict L) : w' ≤ w := by
  refine ⟨fun i => ?_, fun r => ?_⟩
  · by_cases hs : Node.cohen i ∈ w.supp
    · rcases hw hs with hJ | hL
      · have := h1.1 i
        rwa [restrict_str, restrict_str, ite_eq_left hJ, ite_eq_left hJ] at this
      · have := h2.1 i
        rwa [restrict_str, restrict_str, ite_eq_left hL, ite_eq_left hL] at this
    · rw [str_nil_of_not_mem hs]
      exact List.nil_prefix
  · by_cases hs : r ∈ w.supp
    · rcases hw hs with hJ | hL
      · have := h1.2 r
        rwa [restrict_fin, restrict_fin, ite_eq_left hJ, ite_eq_left hJ] at this
      · have := h2.2 r
        rwa [restrict_fin, restrict_fin, ite_eq_left hL, ite_eq_left hL] at this
    · rw [fin_empty_of_not_mem hs]
      exact Finset.empty_subset _

/-! ### Finiteness and support -/

theorem fin_restrict {w : Word} (h : w.Fin) (J : Set Node) : (w.restrict J).Fin := by
  refine ⟨h.1.subset fun i hi => ?_, h.2.subset fun r hr => ?_⟩
  · simp only [Set.mem_ofPred_eq, restrict_str] at hi ⊢
    split_ifs at hi
    · exact hi
    · exact absurd rfl hi
  · simp only [Set.mem_ofPred_eq, restrict_fin] at hr ⊢
    split_ifs at hr
    · exact hr
    · exact absurd rfl hr

theorem fin_merge {v w : Word} (hv : v.Fin) (hw : w.Fin) : (v.merge w).Fin := by
  refine ⟨(hv.1.union hw.1).subset fun i hi => ?_, (hv.2.union hw.2).subset fun r hr => ?_⟩
  · simp only [Set.mem_ofPred_eq, merge_str] at hi
    split_ifs at hi
    · exact Or.inl hi
    · exact Or.inr hi
  · simp only [Set.mem_ofPred_eq, merge_fin] at hr
    by_cases h : v.fin r = ∅
    · rw [h, Finset.empty_union] at hr
      exact Or.inr hr
    · exact Or.inl h

theorem supp_merge (v w : Word) : (v.merge w).supp ⊆ v.supp ∪ w.supp := by
  rintro n (⟨i, rfl, hi⟩ | hm)
  · rw [merge_str] at hi
    split_ifs at hi
    · exact Or.inl (mem_supp_of_str hi)
    · exact Or.inr (mem_supp_of_str hi)
  · have hm' : (v.merge w).fin n ≠ ∅ := hm
    rw [merge_fin] at hm'
    by_cases h : v.fin n = ∅
    · rw [h, Finset.empty_union] at hm'
      exact Or.inr (mem_supp_of_fin hm')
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
      · rw [ite_eq_left hJ, ite_eq_right (Set.disjoint_left.1 hJL hJ), ite_eq_left List.nil_prefix]
      · rw [ite_eq_right (Set.disjoint_right.1 hJL hL), ite_eq_left hL]
        split_ifs with h
        · exact (List.prefix_nil.1 h).symm
        · rfl
    · rw [str_nil_of_not_mem hs]
      simp
  · intro r
    rw [merge_fin, restrict_fin, restrict_fin]
    by_cases hs : r ∈ w.supp
    · rcases hw hs with hJ | hL
      · rw [ite_eq_left hJ, ite_eq_right (Set.disjoint_left.1 hJL hJ), Finset.union_empty]
      · rw [ite_eq_right (Set.disjoint_right.1 hJL hL), ite_eq_left hL, Finset.empty_union]
    · rw [fin_empty_of_not_mem hs]
      simp

end Disjoint

/-! ### Stages -/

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
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact ⟨fun h' => h'.2, fun h' => ⟨lt_of_lt_of_le h' h, h'⟩⟩

theorem atLayer_below (w : Word) {ρ' ρ : Th} (h : ρ' < ρ) :
    (w.below ρ).atLayer ρ' = w.atLayer ρ' := by
  rw [below_def, atLayer_def, atLayer_def, restrict_restrict]
  congr 1
  ext n
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact ⟨fun h' => h'.2, fun h' => ⟨h' ▸ h, h'⟩⟩

theorem below_merge (v w : Word) (ρ : Th) : (v.merge w).below ρ = (v.below ρ).merge (w.below ρ) :=
  merge_restrict _ _ _

theorem atLayer_merge (v w : Word) (ρ : Th) :
    (v.merge w).atLayer ρ = (v.atLayer ρ).merge (w.atLayer ρ) :=
  merge_restrict _ _ _

theorem fin_of_atLayer_eq_empty {w : Word} {ρ : Th} (h : w.atLayer ρ = Word.empty) {r : Node}
    (hr : r.layer = ρ) : w.fin r = ∅ := by
  have := congrArg (fun u => u.fin r) h
  simp only [atLayer_def, restrict_fin, Set.mem_ofPred_eq, hr, ite_true, empty_fin] at this
  exact this

theorem atLayer_ne_of_fin {w : Word} {ρ : Th} {r : Node} (hr : r.layer = ρ)
    (h : w.fin r ≠ ∅) : w.atLayer ρ ≠ Word.empty := fun he =>
  h (fin_of_atLayer_eq_empty he hr)

theorem fin_atLayer {w : Word} {ρ : Th} {r : Node} (hr : r.layer = ρ) :
    (w.atLayer ρ).fin r = w.fin r := by
  rw [atLayer_def, restrict_fin, ite_eq_left (show r ∈ {n : Node | n.layer = ρ} from hr)]

/-! ## Conditions -/

theorem restrict_restrict_of_le (p : Cond) {a b : Th} (h : b ≤ a) :
    (p.restrict a).restrict b = p.restrict b := by
  funext ξ
  unfold Cond.restrict
  by_cases hb : ξ < b
  · rw [ite_eq_left hb, ite_eq_left hb, ite_eq_left (lt_of_lt_of_le hb h)]
  · rw [ite_eq_right hb, ite_eq_right hb]

theorem datum_empty_small : Datum.empty.Small :=
  ⟨Set.countable_empty, Set.countable_empty, fun _ _ h => absurd rfl h,
    fun _ _ _ h => by simp [Datum.empty] at h, fun _ h => absurd h (Set.notMem_empty _)⟩

/-- The prefix of a condition of `C_α` below `β ≤ α` is a condition of `C_β`. -/
theorem restrict_mem_Cset {H : Th → LayerSpec} {α : WithTop Th} {p : Cond} (hp : p ∈ Cset H α)
    {β : Th} (hβ : (β : WithTop Th) ≤ α) : p.restrict β ∈ Cset H β := by
  refine ⟨⟨hp.1.1.mono fun ξ hξ => ?_, fun ξ => ?_⟩, fun η hη => ?_, fun η hη => ?_⟩
  · by_contra hξp
    apply hξ
    show p.restrict β ξ = Datum.empty
    unfold Cond.restrict
    split_ifs
    · by_contra h
      exact hξp h
    · rfl
  · show (p.restrict β ξ).Small
    unfold Cond.restrict
    split_ifs
    · exact hp.1.2 ξ
    · exact datum_empty_small
  · show p.restrict β η = Datum.empty
    unfold Cond.restrict
    rw [ite_eq_right fun h => hη (Th.coe_lt_coe.2 h)]
  · have hηβ := Th.coe_lt_coe.1 hη
    rw [restrict_restrict_of_le p hηβ.le]
    show p.restrict η ∈ (H η).legal (p.restrict β η)
    unfold Cond.restrict
    rw [ite_eq_left hηβ]
    exact hp.2.2 η (lt_of_lt_of_le hη hβ)

/-! ## The clique statement -/

section Clique

variable {H : Th → LayerSpec} {cv : Th → Word → Set (Cond × Word)}

/-- The conjunct of the clique statement (4) at the node `r` writing `S`. -/
def CliqueAt (ρ : Th) (x : PT H cv (ρ.succ : WithTop Th) (ρ : WithTop Th)) (r : Node)
    (S : Finset Om1) : Prop :=
  (∀ ξ ∈ S, x ⊩ (BForm.meets (filledAtom ρ r ξ)).val) ∧
  ∀ ξ ∈ S, ∀ ξ' ∈ S, ξ ≠ ξ' → x ⊩ (adjF (slotBits ρ r ξ) (slotBits ρ r ξ')).val

theorem forces_cliqueRO {ρ : Th} {w : Word} {x : PT H cv (ρ.succ : WithTop Th) (ρ : WithTop Th)} :
    x ⊩ cliqueRO H cv ρ w ↔ ∀ r, r.layer = ρ → CliqueAt ρ x r (w.fin r) := by
  simp only [cliqueRO, forces_iInf, forces_inf, CliqueAt]

theorem CliqueAt.mono {ρ : Th} {x x' : PT H cv (ρ.succ : WithTop Th) (ρ : WithTop Th)} {r : Node}
    {S : Finset Om1} (h : CliqueAt ρ x r S) (hle : x' ≤ x) : CliqueAt ρ x' r S :=
  ⟨fun ξ hξ => (h.1 ξ hξ).mono hle, fun ξ hξ ξ' hξ' hne => (h.2 ξ hξ ξ' hξ' hne).mono hle⟩

theorem CliqueAt.subset {ρ : Th} {x : PT H cv (ρ.succ : WithTop Th) (ρ : WithTop Th)} {r : Node}
    {S S' : Finset Om1} (h : CliqueAt ρ x r S) (hS : S' ⊆ S) : CliqueAt ρ x r S' :=
  ⟨fun ξ hξ => h.1 ξ (hS hξ), fun ξ hξ ξ' hξ' hne => h.2 ξ (hS hξ) ξ' (hS hξ') hne⟩

theorem CliqueAt.empty {ρ : Th} {x : PT H cv (ρ.succ : WithTop Th) (ρ : WithTop Th)} {r : Node} :
    CliqueAt ρ x r ∅ :=
  ⟨by simp, by simp⟩

/-- The clique statement only depends on the part of the word at the stage `ρ`. -/
theorem cliqueRO_congr {ρ : Th} {w w' : Word} (h : ∀ r, r.layer = ρ → w.fin r = w'.fin r) :
    cliqueRO H cv ρ w = cliqueRO H cv ρ w' := by
  unfold cliqueRO
  exact iInf_congr fun r => iInf_congr fun hr => by rw [h r hr]

theorem cliqueRO_congr_atLayer {ρ : Th} {w w' : Word} (h : w.atLayer ρ = w'.atLayer ρ) :
    cliqueRO H cv ρ w = cliqueRO H cv ρ w' :=
  cliqueRO_congr fun r hr => by
    have := congrArg (fun u => u.fin r) h
    simpa only [fin_atLayer hr] using this

end Clique

theorem cliqueVal_congr_w {ρ : Th} {w w' : Word} (h : w.atLayer ρ = w'.atLayer ρ) :
    cliqueVal spec ρ w = cliqueVal spec ρ w' := by
  rw [cliqueVal_spec, cliqueVal_spec, cliqueRO_congr_atLayer h]

/-- `C_{ρ+1} * S_ρ` (the type of the clique statement at `ρ`). -/
abbrev PR (ρ : Th) : Type := PT spec (cliqueVal spec) (ρ.succ : WithTop Th) (ρ : WithTop Th)

theorem mem_PSet_R {ρ : Th} {p : Cond} {s : Word} :
    (p, s) ∈ PSet spec (cliqueVal spec) (ρ.succ : WithTop Th) (ρ : WithTop Th) ↔
      p ∈ Cs (ρ.succ : WithTop Th) ∧ p ∈ Sok (ρ : WithTop Th) s := Iff.rfl

theorem exists_of_mem_cliqueVal {ρ : Th} (hρ : ¬ ρ.IsZero) {w : Word} {p : Cond} {s : Word}
    (h : (p, s) ∈ cliqueVal spec ρ w) :
    ∃ hm : (p, s) ∈ PSet spec (cliqueVal spec) (ρ.succ : WithTop Th) (ρ : WithTop Th),
      (⟨(p, s), hm⟩ : PR ρ) ⊩ cliqueRO spec (cliqueVal spec) ρ w := by
  rw [cliqueVal_spec_pos hρ] at h
  obtain ⟨⟨v, hm⟩, hx, hv⟩ := h
  dsimp only at hv
  subst hv
  exact ⟨hm, hx⟩

theorem mem_cliqueVal_of {ρ : Th} (hρ : ¬ ρ.IsZero) {w : Word} {p : Cond} {s : Word}
    (hm : (p, s) ∈ PSet spec (cliqueVal spec) (ρ.succ : WithTop Th) (ρ : WithTop Th))
    (h : (⟨(p, s), hm⟩ : PR ρ) ⊩ cliqueRO spec (cliqueVal spec) ρ w) :
    (p, s) ∈ cliqueVal spec ρ w := by
  rw [cliqueVal_spec_pos hρ]
  exact ⟨_, h, rfl⟩

theorem sok_get {β : WithTop Th} {p : Cond} {w : Word} (hw : p ∈ Sok β w) {ρ : Th}
    (hρ0 : ¬ ρ.IsZero) (hρβ : (ρ : WithTop Th) < β) (hne : w.atLayer ρ ≠ Word.empty) :
    ∃ hm : (p.restrict ρ.succ, w.below ρ) ∈ PSet spec (cliqueVal spec) (ρ.succ : WithTop Th)
      (ρ : WithTop Th), (⟨_, hm⟩ : PR ρ) ⊩ cliqueRO spec (cliqueVal spec) ρ w :=
  exists_of_mem_cliqueVal hρ0 (hw.2.2.2 ρ hρ0 hρβ hne)

/-- The nodes of `D(η)` lie at the stage `η`. -/
theorem layer_of_mem {η : Th} {n : Node} (h : n ∈ (spec η).nodes) : n.layer = η :=
  layer_of_mem_spec_nodes h

/-- A legal word, cut below an earlier stage, is legal there (under the corresponding prefix). -/
theorem sok_below {β : WithTop Th} {p : Cond} {w : Word} (hw : p ∈ Sok β w) {ρ η : Th}
    (hρ : (ρ : WithTop Th) < β) (hη : ρ ≤ η) :
    p.restrict η ∈ Sok (ρ : WithTop Th) (w.below ρ) := by
  refine ⟨fin_restrict hw.1 _, ?_, fun r h => hw.2.2.1 r (fin_ne_of_restrict h),
    fun ρ' hρ'0 hρ'ρ hne => ?_⟩
  · intro n hn
    obtain ⟨hnw, hnl⟩ := supp_restrict _ _ hn
    obtain ⟨η', -, hn'⟩ := hw.2.1 hnw
    refine ⟨η', ?_, hn'⟩
    rw [← layer_of_mem hn']
    exact WithTop.coe_lt_coe.2 hnl
  · have h' := WithTop.coe_lt_coe.1 hρ'ρ
    have e1 : (w.below ρ).atLayer ρ' = w.atLayer ρ' := atLayer_below w h'
    rw [below_below w h'.le, restrict_restrict_of_le _ ((Th.succ_le_of_lt h').trans hη),
      cliqueVal_congr_w e1]
    exact hw.2.2.2 ρ' hρ'0 (lt_trans hρ'ρ hρ) (e1 ▸ hne)

/-! ## Induction on the stages -/

theorem withTop_induction {Q : WithTop Th → Prop}
    (h : ∀ β, (∀ ρ : Th, (ρ : WithTop Th) < β → Q ρ) → Q β) (β : WithTop Th) : Q β := by
  have hTh : ∀ ξ : Th, Q ξ := fun ξ =>
    (wellFounded_lt (α := Th)).induction ξ fun ξ ih =>
      h ξ fun ρ hρ => ih ρ (WithTop.coe_lt_coe.1 hρ)
  exact h β fun ρ _ => hTh ρ

/-! ### Idempotent projections and decided statements -/

section Proj

variable {P : Type} [Preorder P]

/-- An abstract restriction map: weaker, monotone, idempotent, and a reduction. -/
structure IsRes (π : P → P) : Prop where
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

theorem Det.compl (hπ : IsRes π) {φ : RO P} (h : Det π φ) : Det π φᶜ := by
  intro x hx
  rw [forces_compl] at hx ⊢
  intro y hy hyφ
  obtain ⟨z, hz1, hz2⟩ := hπ.red hy
  exact hx z hz2 (Forces.mono (h y hyφ) hz1)

theorem Det.iSup (hπ : IsRes π) {ι : Sort*} {φ : ι → RO P} (h : ∀ i, Det π (φ i)) :
    Det π (⨆ i, φ i) := by
  have e : (⨆ i, φ i) = (⨅ i, (φ i)ᶜ)ᶜ := by
    rw [compl_iInf]
    simp only [compl_compl]
  rw [e]
  exact Det.compl hπ (Det.iInf fun i => Det.compl hπ (h i))

theorem Det.meets (hπ : IsRes π) {A : Set P} (hA : ∀ a ∈ A, π a ∈ A) :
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

omit [Preorder P]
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

theorem Det.bform (hπ : IsRes π) (φ : BForm P) (h : AllAtoms (fun A => ∀ a ∈ A, π a ∈ A) φ) :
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

/-! ### The restriction map of a two-step preorder to a set of nodes -/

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

theorem projJ_isRes (J : Set Node)
    (hR : ∀ p s, p ∈ inSWith H cv β s → p ∈ inSWith H cv β (s.restrict J))
    (hRed : ∀ p ∈ Cset H α, ∀ s v, p ∈ inSWith H cv β s → p ∈ inSWith H cv β v → v.supp ⊆ J →
      v ≤ s.restrict J → p ∈ inSWith H cv β (v.merge s))
    (hMono : ∀ (q p : CT H α) s, q ≤ p → p.val ∈ inSWith H cv β s → q.val ∈ inSWith H cv β s) :
    IsRes (projJ (α := α) J hR) where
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

/-- The bits of the codes written at the nodes of `J` are decided by the `J`-part. -/
theorem slot_closed {ρ : Th} {J : Set Node} {hR}
    (hseq : ∀ (x : PT H cv (ρ.succ : WithTop Th) (ρ : WithTop Th)) (r : Node), r ∈ J →
      ∀ ξ y, (x.val.1 ρ).seq r ξ = some y → y.nodes ⊆ J)
    {r : Node} (hr : r ∈ J) (ξ : Om1) (n : ℕ) (b : Bool) :
    ∀ a ∈ (slotBits ρ r ξ : Bits (PT H cv (ρ.succ : WithTop Th) (ρ : WithTop Th))) n b,
      projJ J hR a ∈
        (slotBits ρ r ξ : Bits (PT H cv (ρ.succ : WithTop Th) (ρ : WithTop Th))) n b := by
  rintro a ⟨y, hy, w', hw', hle⟩
  exact ⟨y, hy, w', hw', restrict_le_of_supp hle fun m hm =>
    hseq a r hr ξ y hy (Set.mem_biUnion (x := w') ⟨n, b, hw'⟩ hm)⟩

/-- The clique statement of a word supported by `J` is decided by the `J`-part. -/
theorem det_cliqueRO {ρ : Th} {J : Set Node} {hR}
    (hπ : IsRes (projJ (α := (ρ.succ : WithTop Th)) (H := H) (cv := cv) (β := (ρ : WithTop Th))
      J hR))
    (hseq : ∀ (x : PT H cv (ρ.succ : WithTop Th) (ρ : WithTop Th)) (r : Node), r ∈ J →
      ∀ ξ y, (x.val.1 ρ).seq r ξ = some y → y.nodes ⊆ J)
    {w : Word} (hw : w.supp ⊆ J) : Det (projJ J hR) (cliqueRO H cv ρ w) := by
  unfold cliqueRO
  refine Det.iInf fun r => Det.iInf fun _ => Det.inf
    (Det.iInf fun ξ => Det.iInf fun _ => Det.meets hπ fun a ha => ha)
    (Det.iInf fun ξ => Det.iInf fun hξ => Det.iInf fun ξ' => Det.iInf fun _ => Det.iInf fun _ =>
      Det.bform hπ _ ?_)
  have hr : r ∈ J := hw (mem_supp_of_fin (Finset.ne_empty_of_mem hξ))
  exact allAtoms_adjF (slot_closed hseq hr ξ) (slot_closed hseq hr ξ')

end PTProj

/-- The point codes written at the stage `ρ` of a condition of `C_{ρ+1}` are supported by the
predecessors of their node. -/
theorem seq_nodes {ρ : Th} {p : Cond} (hp : p ∈ Cs (ρ.succ : WithTop Th)) {t : Node} {ξ : Om1}
    {y : PCode} (hy : (p ρ).seq t ξ = some y) : y.nodes ⊆ t.pred := by
  have h := hp.2.2 ρ (Th.coe_lt_coe.2 (Th.lt_succ ρ))
  rw [spec_legal] at h
  split_ifs at h
  · rw [h.2] at hy
    simp [Datum.empty] at hy
  · exact h.2.2.2.1 t ξ y hy

/-- The codes written at the nodes of a downward closed set use only nodes of it. -/
theorem seq_sub {cv : Th → Word → Set (Cond × Word)} {ρ : Th} {J : Set Node}
    (hJd : DownClosed J) (x : PT spec cv (ρ.succ : WithTop Th) (ρ : WithTop Th)) (r : Node)
    (hr : r ∈ J) (ξ : Om1) (y : PCode) (hy : (x.val.1 ρ).seq r ξ = some y) : y.nodes ⊆ J :=
  (seq_nodes x.mem.1 hy).trans (hJd r hr)

/-! ## Restriction of conditions and monotonicity of legality -/

section Mono

variable {H : Th → LayerSpec}

theorem restrict_of_lt (p : Cond) {β η : Th} (h : η < β) : p.restrict β η = p η := ite_eq_left h

theorem restrict_of_not_lt (p : Cond) {β η : Th} (h : ¬ η < β) : p.restrict β η = Datum.empty :=
  ite_eq_right h

/-- Restriction preserves the defining relation of the order. -/
theorem Rle_restrict {α : WithTop Th} {β : Th} (hβ : (β : WithTop Th) ≤ α) {p q : Cond}
    (h : Rle H α p q) : Rle H β (p.restrict β) (q.restrict β) := by
  intro η hη
  have hηβ : η < β := Th.coe_lt_coe.1 hη
  rw [restrict_restrict_of_le p hηβ.le, restrict_of_lt p hηβ, restrict_of_lt q hηβ]
  exact h η (lt_of_lt_of_le hη hβ)

/-- Restriction `C_α → C_β`. -/
def ctRes {α : WithTop Th} {β : Th} (hβ : (β : WithTop Th) ≤ α) (p : CT H α) : CT H β :=
  ⟨p.val.restrict β, restrict_mem_Cset p.mem hβ⟩

theorem ctRes_mono {α : WithTop Th} {β : Th} (hβ : (β : WithTop Th) ≤ α) {a b : CT H α}
    (h : a ≤ b) : ctRes hβ a ≤ ctRes hβ b :=
  Relation.ReflTransGen.lift (ctRes hβ) (fun _ _ hab => Rle_restrict hβ hab) _ _ h

theorem cle_restrict {α : WithTop Th} {β : Th} (hβ : (β : WithTop Th) ≤ α) {p q : Cond}
    (h : CLe H α p q) : CLe H β (p.restrict β) (q.restrict β) :=
  ⟨restrict_mem_Cset h.1 hβ, restrict_mem_Cset h.2.1 hβ,
    ctRes_mono hβ (a := ⟨p, h.1⟩) (b := ⟨q, h.2.1⟩) h.2.2⟩

theorem mem_PSet_of_mem_cliqueVal {ρ : Th} (h0 : ¬ ρ.IsZero) {x : Cond × Word} {w : Word}
    (h : x ∈ cliqueVal H ρ w) : x ∈ PSet H (cliqueVal H) (ρ.succ : WithTop Th) ρ := by
  rw [cliqueVal_pos H h0] at h
  obtain ⟨X, -, rfl⟩ := h
  exact X.mem

/-- The clique statement is downward closed in the condition. -/
theorem cliqueVal_mono {ρ : Th} (h0 : ¬ ρ.IsZero) {w s : Word} {p q : Cond}
    (hqp : CLe H (ρ.succ : WithTop Th) q p) (hqs : q ∈ inS H ρ s)
    (hp : (p, s) ∈ cliqueVal H ρ w) : (q, s) ∈ cliqueVal H ρ w := by
  rw [cliqueVal_pos H h0] at hp ⊢
  obtain ⟨⟨⟨p', s'⟩, hmem⟩, hX, hXv⟩ := hp
  simp only [Prod.mk.injEq] at hXv
  obtain ⟨rfl, rfl⟩ := hXv
  obtain ⟨hq, _, hle⟩ := hqp
  exact ⟨⟨(q, s'), hq, hqs⟩, (cliqueRO H (cliqueVal H) ρ w).isRegular.down hX ⟨hle, le_rfl⟩, rfl⟩

theorem inS_mono_of {β α : WithTop Th} (hβα : β ≤ α)
    (IH : ∀ ρ : Th, (ρ : WithTop Th) < β → ∀ (s : Word) (p q : Cond),
      CLe H (ρ.succ : WithTop Th) q p → p ∈ inS H ρ s → q ∈ inS H ρ s)
    {w : Word} {p q : Cond} (hqp : CLe H α q p) (hp : p ∈ inS H β w) : q ∈ inS H β w := by
  obtain ⟨hfin, hsupp, hRn, hR⟩ := hp
  refine ⟨hfin, hsupp, hRn, fun ρ h0 hρ hw => ?_⟩
  have h1 := hR ρ h0 hρ hw
  have hle : (ρ.succ : WithTop Th) ≤ α := le_trans (Th.succ_le_of_coe_lt hρ) hβα
  have hqp' := cle_restrict hle hqp
  have hpin : p.restrict ρ.succ ∈ inS H ρ (w.below ρ) := (mem_PSet_of_mem_cliqueVal h0 h1).2
  exact cliqueVal_mono h0 hqp' (IH ρ hρ _ _ _ hqp' hpin) h1

theorem inS_mono_th : ∀ ρ : Th, ∀ (s : Word) (p q : Cond) (α : WithTop Th),
    (ρ : WithTop Th) ≤ α → CLe H α q p → p ∈ inS H ρ s → q ∈ inS H ρ s := by
  intro ρ
  induction ρ using WellFoundedLT.induction with
  | ind ρ ih =>
    intro s p q α hρα hqp hp
    exact inS_mono_of hρα (fun ρ' hρ' s' p' q' h h' =>
      ih ρ' (Th.coe_lt_coe.1 hρ') s' p' q' _ (Th.coe_le_coe.2 (Th.lt_succ ρ').le) h h') hqp hp

/-- `p ⊩ w ∈ S_β` is preserved by strengthening `p`. -/
theorem inS_mono {β α : WithTop Th} (hβα : β ≤ α) {w : Word} {p q : Cond} (hqp : CLe H α q p)
    (hp : p ∈ inS H β w) : q ∈ inS H β w :=
  inS_mono_of hβα (fun ρ _ s p q h h' =>
    inS_mono_th ρ s p q _ (Th.coe_le_coe.2 (Th.lt_succ ρ).le) h h') hqp hp

/-- The empty word is legal. -/
theorem inS_empty {β : WithTop Th} (p : Cond) : p ∈ inS H β Word.empty := by
  refine ⟨⟨?_, ?_⟩, fun n hn => ?_, fun r h => absurd rfl h, fun ρ _ _ hne => absurd ?_ hne⟩
  · exact Set.finite_empty.subset fun i hi => hi rfl
  · exact Set.finite_empty.subset fun r hr => hr rfl
  · exact absurd hn fun h => ne_empty_of_mem_supp h rfl
  · exact empty_restrict _

end Mono

/-! ## Restriction and reduction -/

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
    fun r h => ?_, fun ρ hρ0 hρβ hne => ?_⟩
  · rw [merge_fin] at h
    by_cases hv0 : v.fin r = ∅
    · rw [hv0, Finset.empty_union] at h
      exact hw.2.2.1 r h
    · exact hv.2.2.1 r hv0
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
      exact (mem_PSet_R.1 (sok_get hw hρ0 hρβ hwne).1).1
    · exact (mem_PSet_R.1 (sok_get hv hρ0 hρβ hvne).1).1
  have hm : (p.restrict ρ.succ, (v.merge w).below ρ) ∈
      PSet spec (cliqueVal spec) (ρ.succ : WithTop Th) (ρ : WithTop Th) := mem_PSet_R.2 ⟨hC, hdm⟩
  refine mem_cliqueVal_of hρ0 hm (forces_cliqueRO.2 fun r hr => ?_)
  by_cases hrJ : r ∈ J
  · have heq : (v.merge w).fin r = v.fin r := by
      rw [merge_fin]
      have := hvw.2 r
      rw [restrict_fin, ite_eq_left hrJ] at this
      exact Finset.union_eq_left.2 this
    rw [heq]
    by_cases hS : v.fin r = ∅
    · rw [hS]
      exact CliqueAt.empty
    · obtain ⟨_, hxv⟩ := sok_get hv hρ0 hρβ (atLayer_ne_of_fin hr hS)
      exact (forces_cliqueRO.1 hxv r hr).mono ⟨le_rfl, restrict_mono (merge_le_left hvJ hvw)⟩
  · have heq : (v.merge w).fin r = w.fin r := by
      rw [merge_fin, fin_empty_of_not_mem fun h => hrJ (hvJ h), Finset.empty_union]
    rw [heq]
    by_cases hS : w.fin r = ∅
    · rw [hS]
      exact CliqueAt.empty
    · obtain ⟨_, hxw⟩ := sok_get hw hρ0 hρβ (atLayer_ne_of_fin hr hS)
      exact (forces_cliqueRO.1 hxw r hr).mono ⟨le_rfl, restrict_mono (merge_le_right v w)⟩

theorem restr_step {J : Set Node} (hJd : DownClosed J) {β : WithTop Th}
    (IHr : ∀ ρ : Th, (ρ : WithTop Th) < β → RestrAt J ρ)
    (IHd : ∀ ρ : Th, (ρ : WithTop Th) < β → RedAt J ρ) : RestrAt J β := by
  intro p w hw
  refine ⟨fin_restrict hw.1 J, (supp_restrict _ _).trans (Set.inter_subset_left.trans hw.2.1),
    fun r h => hw.2.2.1 r (fin_ne_of_restrict h), fun ρ hρ0 hρβ hne => ?_⟩
  have hne' : w.atLayer ρ ≠ Word.empty := by
    intro he
    apply hne
    rw [← atLayer_restrict, he, empty_restrict]
  obtain ⟨hm, hx⟩ := sok_get hw hρ0 hρβ hne'
  have hR : ∀ p s, p ∈ inSWith spec (cliqueVal spec) (ρ : WithTop Th) s →
      p ∈ inSWith spec (cliqueVal spec) (ρ : WithTop Th) (s.restrict J) :=
    fun p s h => IHr ρ hρβ p s h
  have hπ : IsRes (projJ (α := (ρ.succ : WithTop Th)) J hR) :=
    projJ_isRes J hR (fun p _ s v h1 h2 h3 h4 => IHd ρ hρβ p s v h1 h2 h3 h4)
      (fun q p s hqp h =>
        inS_mono (WithTop.coe_le_coe.2 (Th.lt_succ ρ).le) ⟨q.mem, p.mem, hqp⟩ h)
  have hdet := det_cliqueRO hπ (seq_sub hJd) (supp_restrict_subset w J)
  have hxJ : (⟨_, hm⟩ : PR ρ) ⊩ cliqueRO spec (cliqueVal spec) ρ (w.restrict J) := by
    refine forces_cliqueRO.2 fun r hr => (forces_cliqueRO.1 hx r hr).subset ?_
    rw [restrict_fin]
    split_ifs
    · exact subset_rfl
    · exact Finset.empty_subset _
  have h2 := hdet _ hxJ
  rw [← below_restrict]
  exact mem_cliqueVal_of hρ0 (projJ J hR ⟨_, hm⟩).mem h2

theorem restr_red_all {J : Set Node} (hJd : DownClosed J) :
    ∀ β : WithTop Th, RestrAt J β ∧ RedAt J β :=
  withTop_induction fun _ IH =>
    ⟨restr_step hJd (fun ρ h => (IH ρ h).1) (fun ρ h => (IH ρ h).2), red_step fun ρ h => (IH ρ h).2⟩

/-- The restriction map of `C_α * S_β` to `J`. -/
def projP {α β : WithTop Th} {J : Set Node} (hJd : DownClosed J) : Pt α β → Pt α β :=
  projJ (H := spec) (cv := cliqueVal spec) J fun p s h => (restr_red_all hJd β).1 p s h

theorem projP_isRes {α β : WithTop Th} (hβα : β ≤ α) {J : Set Node} (hJd : DownClosed J) :
    IsRes (projP (α := α) (β := β) hJd) :=
  projJ_isRes J _ (fun p _ s v h1 h2 h3 h4 => (restr_red_all hJd β).2 p s v h1 h2 h3 h4)
    (fun q p _s hqp h => inS_mono hβα ⟨q.mem, p.mem, hqp⟩ h)

theorem projP_val {α β : WithTop Th} {J : Set Node} (hJd : DownClosed J) (x : Pt α β) :
    (projP hJd x).val = (x.val.1, x.val.2.restrict J) := rfl

end Fac

open Fac

/-! ## Lemma 4.1 (ii) -/

/-- Lemma 4.1 (ii): restriction of a legal word to a downward closed set is legal. -/
theorem factor_restrict {β : WithTop Th} {J : Set Node} (hJd : DownClosed J) {p : Cond}
    {w : Word} (hw : p ∈ Sok β w) : p ∈ Sok β (w.restrict J) :=
  (restr_red_all hJd β).1 p w hw

/-- Lemma 4.1 (ii): `s|J` is a reduction of `s`: a legal strengthening of `s|J` supported by `J`
merges with `s` into a common legal strengthening. -/
theorem factor_reduction {β : WithTop Th} {J : Set Node} (hJd : DownClosed J) {p : Cond}
    {w v : Word} (hw : p ∈ Sok β w) (hv : p ∈ Sok β v) (hvJ : v.supp ⊆ J)
    (hvw : v ≤ w.restrict J) :
    p ∈ Sok β (v.merge w) ∧ v.merge w ≤ v ∧ v.merge w ≤ w :=
  ⟨(restr_red_all hJd β).2 p w v hw hv hvJ hvw, merge_le_left hvJ hvw, merge_le_right v w⟩

/-- `C_α * S[J]`: the pairs of `C_α * S_β` whose word is supported by `J`. -/
abbrev PJ (α β : WithTop Th) (J : Set Node) : Type := {x : Pt α β // x.val.2.supp ⊆ J}

/-- Lemma 4.1 (ii): `C_α * S[J]` is a complete suborder of `C_α * S_β` (`β ≤ α`), with
`(p, s) ↦ (p, s|J)` as reduction. -/
theorem factor_completeEmb {α β : WithTop Th} (hβα : β ≤ α) {J : Set Node} (hJd : DownClosed J) :
    CompleteEmb (fun x : PJ α β J => (x.val : Pt α β)) where
  mono _ _ h := h
  incompat a b hab hc := by
    apply hab
    obtain ⟨z, hza, hzb⟩ := hc
    have hπ := projP_isRes hβα hJd
    exact ⟨⟨projP hJd z, supp_restrict_subset _ _⟩, (hπ.mono hza).trans_eq (projJ_eq_self a.prop),
      (hπ.mono hzb).trans_eq (projJ_eq_self b.prop)⟩
  reduction y := by
    have hπ := projP_isRes hβα hJd
    refine ⟨⟨projP hJd y, supp_restrict_subset _ _⟩, fun q hq => ?_⟩
    obtain ⟨z, hz1, hz2⟩ := hπ.red (show q.val ≤ projP hJd y from hq)
    exact ⟨z, hz1.trans_eq (projJ_eq_self q.prop), hz2⟩

/-- The reduction of `(p, s)` to `C_α * S[J]` is `(p, s|J)`: every strengthening of it in
`C_α * S[J]` is compatible with `(p, s)`. -/
theorem factor_reduction_pair {α β : WithTop Th} (hβα : β ≤ α) {J : Set Node}
    (hJd : DownClosed J) (y : Pt α β) (q : PJ α β J) (hq : q.val ≤ projP hJd y) :
    Compat q.val y := by
  obtain ⟨z, hz1, hz2⟩ := (projP_isRes hβα hJd).red hq
  exact ⟨z, hz1.trans_eq (projJ_eq_self q.prop), hz2⟩

/-- Lemma 4.1 (ii) for two downward closed sets `J ⊆ J'`: `S[J]` is complete in `S[J']`. -/
theorem factor_completeEmb_incl {α β : WithTop Th} (hβα : β ≤ α) {J J' : Set Node}
    (hJJ' : J ⊆ J') (hJd : DownClosed J) (hJ'd : DownClosed J') :
    CompleteEmb (fun x : PJ α β J => (⟨x.val, x.prop.trans hJJ'⟩ : PJ α β J')) where
  mono _ _ h := h
  incompat a b hab hc := by
    apply hab
    obtain ⟨z, hza, hzb⟩ := hc
    have hπ := projP_isRes hβα hJd
    exact ⟨⟨projP hJd z.val, supp_restrict_subset _ _⟩,
      (hπ.mono hza).trans_eq (projJ_eq_self a.prop), (hπ.mono hzb).trans_eq (projJ_eq_self b.prop)⟩
  reduction y := by
    have hπ := projP_isRes hβα hJd
    have hπ' := projP_isRes hβα hJ'd
    refine ⟨⟨projP hJd y.val, supp_restrict_subset _ _⟩, fun q hq => ?_⟩
    obtain ⟨z, hz1, hz2⟩ := hπ.red (show q.val ≤ projP hJd y.val from hq)
    have hz1' : z ≤ q.val := hz1.trans_eq (projJ_eq_self q.prop)
    exact ⟨⟨projP hJ'd z, supp_restrict_subset _ _⟩,
      (hπ'.mono hz1').trans_eq (projJ_eq_self (q.prop.trans hJJ')),
      (hπ'.mono hz2).trans_eq (projJ_eq_self y.prop)⟩

/-! ## Lemma 4.1 (iii): the factorization (6) -/

namespace Fac

/-- Below the stage `β`, a word supported by `J ∪ L` (with `L ⊆ D(β)`) only uses `J`. -/
theorem below_restrict_eq {w : Word} {J L : Set Node} {β : Th} (hL : L ⊆ D β)
    (hw : w.supp ⊆ J ∪ L) : (w.restrict J).below β = w.below β := by
  rw [below_def, below_def, restrict_restrict]
  refine restrict_congr fun n hn => ?_
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rcases hw hn with hJ | hLn
  · exact hJ
  · exact absurd (layer_of_mem (hL hLn)) (ne_of_lt h)

theorem atLayer_restrict_L {w : Word} {L : Set Node} {β : Th} (hL : L ⊆ D β) :
    (w.atLayer β).restrict L = w.restrict L := by
  rw [atLayer_def, restrict_restrict]
  congr 1
  ext n
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact ⟨fun h => h.2, fun h => ⟨layer_of_mem (hL h), h⟩⟩

theorem lt_of_restrict_ne {α : WithTop Th} {β : Th} {L : Set Node} (hL : L ⊆ D β) {w : Word}
    (hw : w.supp ⊆ Dlt α) (hne : w.restrict L ≠ Word.empty) : (β : WithTop Th) < α := by
  obtain ⟨n, hn⟩ := exists_mem_supp hne
  obtain ⟨hnw, hnL⟩ := supp_restrict _ _ hn
  obtain ⟨η, hη, hnη⟩ := hw hnw
  rwa [← layer_of_mem hnη, layer_of_mem (hL hnL)] at hη

theorem isNode_of_mem {β : Th} (hβ : ¬ β.IsZero) {n : Node} (h : n ∈ D β) : n.IsNode := by
  have h' : n ∈ (spec β).nodes := h
  rw [spec_nodes_pos hβ] at h'
  obtain ⟨j, i, rfl, -⟩ := h'
  trivial

theorem not_isNode_of_mem_zero {β : Th} (hβ : β.IsZero) {n : Node} (h : n ∈ D β) :
    ¬ n.IsNode := by
  have h' : n ∈ (spec β).nodes := h
  rw [Th.isZero_iff] at hβ
  subst hβ
  rw [spec_nodes_zero] at h'
  obtain ⟨i, rfl⟩ := h'
  exact fun h => h

theorem decomp_fwd {α : WithTop Th} {β : Th} {J L : Set Node} (hJd : DownClosed J)
    (hL : L ⊆ D β) {p : Cond} {w : Word} (hw : w.supp ⊆ J ∪ L) (h : p ∈ Sok α w) :
    p ∈ Sok α (w.restrict J) ∧ (∀ r, (w.restrict L).fin r ≠ ∅ → r.IsNode) ∧
      (w.restrict L ≠ Word.empty → (β : WithTop Th) < α ∧
        (p.restrict β.succ, (w.restrict J).below β) ∈ cliqueVal spec β (w.restrict L)) := by
  refine ⟨(restr_red_all hJd α).1 p w h, fun r hr => h.2.2.1 r (fin_ne_of_restrict hr),
    fun hne => ?_⟩
  have hβα := lt_of_restrict_ne hL h.2.1 hne
  refine ⟨hβα, ?_⟩
  by_cases hβ0 : β.IsZero
  · rw [cliqueVal_spec, ite_eq_left hβ0]
    exact Set.mem_univ _
  · have hne' : w.atLayer β ≠ Word.empty := by
      intro he
      apply hne
      rw [← atLayer_restrict_L hL, he, empty_restrict]
    obtain ⟨hm, hx⟩ := sok_get h hβ0 hβα hne'
    rw [below_restrict_eq hL hw]
    refine mem_cliqueVal_of hβ0 hm
      (forces_cliqueRO.2 fun r hr => (forces_cliqueRO.1 hx r hr).subset ?_)
    rw [restrict_fin]
    split_ifs
    · exact subset_rfl
    · exact Finset.empty_subset _

theorem decomp_back {β : Th} {J L : Set Node} (hL : L ⊆ D β) :
    ∀ α : WithTop Th, ∀ (p : Cond) (w : Word),
    (∀ ρ : Th, ¬ ρ.IsZero → (ρ : WithTop Th) < α →
      p.restrict ρ.succ ∈ Cs (ρ.succ : WithTop Th)) →
    w.Fin → w.supp ⊆ J ∪ L → p ∈ Sok α (w.restrict J) →
    (∀ r, (w.restrict L).fin r ≠ ∅ → r.IsNode) →
    (w.restrict L ≠ Word.empty → (β : WithTop Th) < α ∧
      (p.restrict β.succ, (w.restrict J).below β) ∈ cliqueVal spec β (w.restrict L)) →
    p ∈ Sok α w := by
  refine withTop_induction fun α IH => ?_
  intro p w hp hwF hw hJ hLR hLc
  refine ⟨hwF, fun n hn => ?_, fun r h => ?_, fun ρ hρ0 hρα hne => ?_⟩
  · rcases hw hn with hnJ | hnL
    · exact hJ.2.1 (mem_supp_restrict hn hnJ)
    · exact ⟨β, (hLc (ne_empty_of_mem_supp (mem_supp_restrict hn hnL))).1, hL hnL⟩
  · rcases hw (mem_supp_of_fin h) with hrJ | hrL
    · exact hJ.2.2.1 r (by rw [restrict_fin, ite_eq_left hrJ]; exact h)
    · exact hLR r (by rw [restrict_fin, ite_eq_left hrL]; exact h)
  · have hC := hp ρ hρ0 hρα
    have hS : p.restrict ρ.succ ∈ Sok (ρ : WithTop Th) (w.below ρ) := by
      refine IH ρ hρα (p.restrict ρ.succ) (w.below ρ) (fun ρ' hρ'0 hρ'ρ => ?_)
        (fin_restrict hwF _) ((supp_restrict _ _).trans (Set.inter_subset_left.trans hw)) ?_
        (fun r h => hLR r (fin_ne_of_restrict (by rwa [below_restrict] at h))) (fun hne' => ?_)
      · rw [restrict_restrict_of_le _ (Th.succ_le_succ_iff.2 (WithTop.coe_lt_coe.1 hρ'ρ).le)]
        exact hp ρ' hρ'0 (hρ'ρ.trans hρα)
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
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
          exact ⟨fun h => h.2, fun h => ⟨by rw [layer_of_mem (hL h)]; exact hβρ, h⟩⟩
        have e2 : ((w.below ρ).restrict J).below β = (w.restrict J).below β := by
          rw [below_restrict, below_below _ hβρ.le]
        have e3 : (p.restrict ρ.succ).restrict β.succ = p.restrict β.succ :=
          restrict_restrict_of_le _ (Th.succ_le_succ_iff.2 hβρ.le)
        refine ⟨WithTop.coe_lt_coe.2 hβρ, ?_⟩
        rw [e1, e2, e3]
        exact hcl
    have hm : (p.restrict ρ.succ, w.below ρ) ∈
        PSet spec (cliqueVal spec) (ρ.succ : WithTop Th) (ρ : WithTop Th) := mem_PSet_R.2 ⟨hC, hS⟩
    refine mem_cliqueVal_of hρ0 hm (forces_cliqueRO.2 fun r hr => ?_)
    by_cases hS0 : w.fin r = ∅
    · rw [hS0]
      exact CliqueAt.empty
    · have hle : w.below ρ ≤ (w.restrict J).below ρ := by
        rw [← below_restrict]
        exact le_restrict _ _
      rcases hw (mem_supp_of_fin hS0) with hrJ | hrL
      · have hfin : (w.restrict J).fin r = w.fin r := by rw [restrict_fin, ite_eq_left hrJ]
        obtain ⟨_, hxJ⟩ := sok_get hJ hρ0 hρα (atLayer_ne_of_fin hr (by rw [hfin]; exact hS0))
        have := (forces_cliqueRO.1 hxJ r hr).mono (x' := ⟨_, hm⟩) ⟨le_rfl, hle⟩
        rwa [hfin] at this
      · have hρβ : ρ = β := hr.symm.trans (layer_of_mem (hL hrL))
        subst hρβ
        have hfin : (w.restrict L).fin r = w.fin r := by rw [restrict_fin, ite_eq_left hrL]
        have hwL : w.restrict L ≠ Word.empty :=
          ne_empty_of_mem_supp (mem_supp_of_fin (by rw [hfin]; exact hS0))
        obtain ⟨-, hcl⟩ := hLc hwL
        obtain ⟨_, hxL⟩ := exists_of_mem_cliqueVal hρ0 hcl
        have := (forces_cliqueRO.1 hxL r hr).mono (x' := ⟨_, hm⟩) ⟨le_rfl, hle⟩
        rwa [hfin] at this

/-- An order isomorphism is a complete embedding. -/
theorem completeEmb_of_orderIso {P Q : Type} [Preorder P] [Preorder Q] (e : P ≃o Q) :
    CompleteEmb e where
  mono _ _ h := e.monotone h
  incompat a b hab hc := hab (by
    obtain ⟨z, h1, h2⟩ := hc
    exact ⟨e.symm z, by simpa using e.symm.monotone h1, by simpa using e.symm.monotone h2⟩)
  reduction p := ⟨e.symm p, fun q hq => ⟨e q, le_rfl, by simpa using e.monotone hq⟩⟩

end Fac

open Fac

/-- Lemma 4.1 (iii), legality form of the factorization (6).  Let `J` be downward closed and
`L ⊆ D(β)`.  A word `w` supported by `J ∪ L` is legal iff `w|J` is legal, `w|L` writes finite sets
only at positive-stage nodes, and, if `w|L` is not empty, `β < α` and `(w|J)|<β` (with the prefix
`p|β+1`) forces that the finite sets written by `w|L` lie in the factors `K_t`. -/
theorem factor_decomp {α : WithTop Th} {β : Th} {J L : Set Node} (hJd : DownClosed J)
    (hL : L ⊆ D β) {p : Cond} (hp : p ∈ Cs α) {w : Word} (hwF : w.Fin) (hw : w.supp ⊆ J ∪ L) :
    p ∈ Sok α w ↔ p ∈ Sok α (w.restrict J) ∧ (∀ r, (w.restrict L).fin r ≠ ∅ → r.IsNode) ∧
      (w.restrict L ≠ Word.empty → (β : WithTop Th) < α ∧
        (p.restrict β.succ, (w.restrict J).below β) ∈ cliqueVal spec β (w.restrict L)) :=
  ⟨decomp_fwd hJd hL hw, fun h => decomp_back hL α p w
    (fun _ _ hρ => restrict_mem_Cset hp (Th.succ_le_of_coe_lt hρ)) hwF hw h.1 h.2.1 h.2.2⟩

/-- Lemma 4.1 (iii) at a positive stage `β`: `w` (supported by `J ∪ L`, `L ⊆ D(β)`) is legal iff
`w|J` is legal and, when `w|L` is not empty, `β < α` and `(w|J)|<β` forces that the finite sets
written by `w|L` lie in the factors `K_t`. -/
theorem factor_decomp_pos {α : WithTop Th} {β : Th} (hβ0 : ¬ β.IsZero) {J L : Set Node}
    (hJd : DownClosed J) (hL : L ⊆ D β) {p : Cond} (hp : p ∈ Cs α) {w : Word} (hwF : w.Fin)
    (hw : w.supp ⊆ J ∪ L) :
    p ∈ Sok α w ↔ p ∈ Sok α (w.restrict J) ∧ (w.restrict L ≠ Word.empty →
      (β : WithTop Th) < α ∧
        (p.restrict β.succ, (w.restrict J).below β) ∈ cliqueVal spec β (w.restrict L)) := by
  have hR : ∀ r, (w.restrict L).fin r ≠ ∅ → r.IsNode := fun r h =>
    isNode_of_mem hβ0 (hL (supp_restrict_subset w L (mem_supp_of_fin h)))
  rw [factor_decomp hJd hL hp hwF hw]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hR, h.2⟩⟩

/-- Lemma 4.1 (iii) at stage `0` (the second factor is the Cohen product on `L`): `w` is legal iff
`w|J` is legal and `w|L` is a Cohen word. -/
theorem factor_decomp_zero {α : WithTop Th} {β : Th} (hβ0 : β.IsZero) {J L : Set Node}
    (hJd : DownClosed J) (hL : L ⊆ D β) {p : Cond} (hp : p ∈ Cs α) {w : Word} (hwF : w.Fin)
    (hw : w.supp ⊆ J ∪ L) :
    p ∈ Sok α w ↔ p ∈ Sok α (w.restrict J) ∧ (∀ r, (w.restrict L).fin r = ∅) ∧
      (w.restrict L ≠ Word.empty → (β : WithTop Th) < α) := by
  rw [factor_decomp hJd hL hp hwF hw, cliqueVal_spec, ite_eq_left hβ0]
  have : (∀ r, (w.restrict L).fin r ≠ ∅ → r.IsNode) ↔ ∀ r, (w.restrict L).fin r = ∅ := by
    constructor
    · intro h r
      by_contra hne
      exact not_isNode_of_mem_zero hβ0 (hL (supp_restrict_subset w L (mem_supp_of_fin hne)))
        (h r hne)
    · intro h r hne
      exact absurd (h r) hne
  simp only [this, Set.mem_univ, and_true]

/-- The concrete pairs `(b, a)` of `B * K` in (6), over `C_α`: `b ∈ S[J]` is legal, `a` is a finite
word supported by `L` (finite sets at the factors `t ∈ L` at a positive stage; Cohen strings at
stage `0`), and `b|<β` forces that the sets written by `a` lie in the factors `K_t`. -/
def BKSet (α : WithTop Th) (β : Th) (J L : Set Node) : Set (Cond × Word × Word) :=
  {x | x.1 ∈ Cs α ∧ x.1 ∈ Sok α x.2.1 ∧ x.2.1.supp ⊆ J ∧ x.2.2.Fin ∧ x.2.2.supp ⊆ L ∧
    (∀ r, x.2.2.fin r ≠ ∅ → r.IsNode) ∧
    (x.2.2 ≠ Word.empty → (x.1.restrict β.succ, x.2.1.below β) ∈ cliqueVal spec β x.2.2)}

/-- `C_α * (B * K)` in (6), as concrete triples `(p, b, a)`. -/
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
  refine ⟨⟨hp, (factor_decomp hJd hL hp (fin_merge hb.1 haF) hs).2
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

/-- Lemma 4.1 (iii), (6): `C_α * S[J ∪ L] ≃ C_α * (B * K)` with `B = S[J]` and `K` the product of
the factors `K_t`, `t ∈ L` (the Cohen product at stage `0`), the pairs of `B * K` being the concrete
pairs `(b, a)` with `b` forcing `a ∈ K`. -/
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
    (factor_completeEmb_incl le_rfl Set.subset_union_left hJd hJLd)

/-- The image of `(p, b)` in `C_α * (B * K)` is `(p, b, ∅)`. -/
theorem bk_completeEmb_apply (hβ : (β : WithTop Th) < α) (hJd : DownClosed J) (hL : L ⊆ D β)
    (hJL : Disjoint J L) (x : PJ α α J) :
    ((bkIso hβ hJd hL hJL).symm ⟨x.val, x.prop.trans Set.subset_union_left⟩).val =
      (x.val.val.1, x.val.val.2, Word.empty) := by
  rw [bkIso_symm_apply]
  dsimp only
  rw [restrict_eq_self x.prop,
    restrict_eq_empty fun n hn hnL => Set.disjoint_left.1 hJL (x.prop hn) hnL]

/-- Under the hypotheses of (6) (`D_{<β} ⊆ J`, `L ⊆ D(β)`), `J ∪ L` is downward closed. -/
theorem factor_downClosed_union (hDJ : Dlt (β : WithTop Th) ⊆ J) (hJd : DownClosed J)
    (hL : L ⊆ D β) : DownClosed (J ∪ L) := by
  rintro n (hn | hn) m hm
  · exact Or.inl (hJd n hn hm)
  · exact Or.inl (hDJ (pred_subset_of_mem_spec_nodes (hL hn) hm))

end BKIso

/-! ## Lemma 4.1 (i) -/

namespace Fac

/-! ### Substituting a prefix -/

section Splice

theorem splice_of_lt (q p : Cond) {β ξ : Th} (h : ξ < β) : q.splice p β ξ = q ξ := ite_eq_left h

theorem splice_of_not_lt (q p : Cond) {β ξ : Th} (h : ¬ ξ < β) : q.splice p β ξ = p ξ := ite_eq_right h

theorem restrict_splice_of_le (q p : Cond) {β η : Th} (h : η ≤ β) :
    (q.splice p β).restrict η = q.restrict η := by
  funext ξ
  by_cases h1 : ξ < η
  · rw [restrict_of_lt _ h1, restrict_of_lt _ h1, splice_of_lt _ _ (lt_of_lt_of_le h1 h)]
  · rw [restrict_of_not_lt _ h1, restrict_of_not_lt _ h1]

theorem restrict_splice_of_ge (q p : Cond) {β η : Th} (h : β ≤ η) :
    (q.splice p β).restrict η = q.splice (p.restrict η) β := by
  funext ξ
  by_cases h1 : ξ < β
  · rw [restrict_of_lt _ (lt_of_lt_of_le h1 h), splice_of_lt _ _ h1, splice_of_lt _ _ h1]
  · rw [splice_of_not_lt _ _ h1]
    by_cases h2 : ξ < η
    · rw [restrict_of_lt _ h2, restrict_of_lt _ h2, splice_of_not_lt _ _ h1]
    · rw [restrict_of_not_lt _ h2, restrict_of_not_lt _ h2]

/-- A condition of `C_β` vanishes from `β` on. -/
theorem eq_empty_of_mem {H : Th → LayerSpec} {β : Th} {q : Cond} (hq : q ∈ Cset H β) {ξ : Th}
    (h : ¬ ξ < β) : q ξ = Datum.empty :=
  hq.2.1 ξ fun h' => h (Th.coe_lt_coe.1 h')

theorem splice_restrict_eq {H : Th → LayerSpec} {β : Th} {q : Cond} (hq : q ∈ Cset H β)
    (p : Cond) : (q.splice p β).restrict β = q := by
  rw [restrict_splice_of_le q p le_rfl]
  funext ξ
  by_cases h : ξ < β
  · exact restrict_of_lt q h
  · rw [restrict_of_not_lt q h, eq_empty_of_mem hq h]

theorem splice_restrict_self (p : Cond) (β : Th) : (p.restrict β).splice p β = p := by
  funext ξ
  by_cases h : ξ < β
  · rw [splice_of_lt _ _ h, restrict_of_lt _ h]
  · rw [splice_of_not_lt _ _ h]

theorem small_splice {q p : Cond} (hq : q.Small) (hp : p.Small) (β : Th) :
    (q.splice p β).Small := by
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

/-- Legality of an entry at a stage only needs the prefix to be a condition. -/
theorem legal_transfer {η : Th} {x : Datum} {r r' : Cond} (hr : r ∈ (spec η).legal x)
    (hr' : r' ∈ Cs (η : WithTop Th)) : r' ∈ (spec η).legal x := by
  rw [spec_legal] at hr ⊢
  split_ifs at hr ⊢
  · exact ⟨hr', hr.2⟩
  · exact ⟨hr', hr.2⟩

/-- Every legal entry strengthens itself, under any legal prefix. -/
theorem le_refl_of_legal {η : Th} {x : Datum} {r : Cond} (hr : r ∈ (spec η).legal x) :
    r ∈ (spec η).le x x := by
  rw [spec_legal] at hr
  rw [spec_le]
  split_ifs at hr ⊢ with h0
  · exact hr.1
  · refine ⟨hr.1, subset_rfl, le_rfl, fun _ _ _ _ => rfl, subset_rfl,
      fun _ _ _ _ _ ξ h1 h2 => absurd h2 (not_lt.2 h1), ?_⟩
    simp only [posRules, forces_iInf]
    intro F hF ts ξs hN
    obtain ⟨i, hi⟩ := (hr.2.2.2.2.1 F hF).1
    exact absurd (hN.1 i hi).2.2.1 (not_lt.2 (hN.1 i hi).2.1)

/-- Substituting a prefix `q ∈ C_β` into a condition of `C_η` (`β ≤ η`) gives a condition. -/
theorem splice_mem_th {β : Th} {q : Cond} (hq : q ∈ Cs (β : WithTop Th)) :
    ∀ η : Th, β ≤ η → ∀ p : Cond, p ∈ Cs (η : WithTop Th) →
      q.splice p β ∈ Cs (η : WithTop Th) := by
  intro η
  induction η using WellFoundedLT.induction with
  | ind η ih =>
    intro hβη p hp
    refine ⟨small_splice hq.1 hp.1 β, fun ξ hξ => ?_, fun ξ hξ => ?_⟩
    · have hξβ : ¬ ξ < β := fun h => hξ (Th.coe_lt_coe.2 (lt_of_lt_of_le h hβη))
      rw [splice_of_not_lt q p hξβ]
      exact hp.2.1 ξ hξ
    · by_cases hξβ : ξ < β
      · rw [restrict_splice_of_le q p hξβ.le, splice_of_lt q p hξβ]
        exact hq.2.2 ξ (Th.coe_lt_coe.2 hξβ)
      · have hβξ : β ≤ ξ := not_lt.1 hξβ
        have hξη : ξ < η := Th.coe_lt_coe.1 hξ
        rw [restrict_splice_of_ge q p hβξ, splice_of_not_lt q p hξβ]
        exact legal_transfer (hp.2.2 ξ hξ)
          (ih ξ hξη hβξ (p.restrict ξ) (restrict_mem_Cset hp (Th.coe_le_coe.2 hξη.le)))

theorem splice_mem {β : Th} {α : WithTop Th} (hβα : (β : WithTop Th) ≤ α) {q p : Cond}
    (hq : q ∈ Cs (β : WithTop Th)) (hp : p ∈ Cs α) : q.splice p β ∈ Cs α := by
  refine ⟨small_splice hq.1 hp.1 β, fun ξ hξ => ?_, fun ξ hξ => ?_⟩
  · have hξβ : ¬ ξ < β := fun h => hξ (lt_of_lt_of_le (Th.coe_lt_coe.2 h) hβα)
    rw [splice_of_not_lt q p hξβ]
    exact hp.2.1 ξ hξ
  · by_cases hξβ : ξ < β
    · rw [restrict_splice_of_le q p hξβ.le, splice_of_lt q p hξβ]
      exact hq.2.2 ξ (Th.coe_lt_coe.2 hξβ)
    · have hβξ : β ≤ ξ := not_lt.1 hξβ
      rw [restrict_splice_of_ge q p hβξ, splice_of_not_lt q p hξβ]
      exact legal_transfer (hp.2.2 ξ hξ)
        (splice_mem_th hq ξ hβξ (p.restrict ξ) (restrict_mem_Cset hp hξ.le))

theorem ct_le_of_val_eq {H : Th → LayerSpec} {α : WithTop Th} {a b : CT H α}
    (h : a.val = b.val) : a ≤ b := by
  obtain ⟨av, am⟩ := a
  obtain ⟨bv, bm⟩ := b
  dsimp only at h
  subst h
  exact le_rfl

/-- §3.2: a stronger prefix may be substituted while keeping the rest of a condition: if
`q ≤ p|β` in `C_β` then `q ⌢ p ≤ p` in `C_α`. -/
theorem splice_le {β : Th} {α : WithTop Th} (hβα : (β : WithTop Th) ≤ α) {q p : Cond}
    (hq : q ∈ Cs (β : WithTop Th)) (hp : p ∈ Cs α)
    (hqp : (⟨q, hq⟩ : C β) ≤ ⟨p.restrict β, restrict_mem_Cset hp hβα⟩) :
    (⟨q.splice p β, splice_mem hβα hq hp⟩ : C α) ≤ ⟨p, hp⟩ := by
  let f : C β → C α := fun c => ⟨c.val.splice p β, splice_mem hβα c.mem hp⟩
  have hf : ∀ a b : C β, Rle spec β a.val b.val → Rle spec α (f a).val (f b).val := by
    intro a b hab η hη
    show (a.val.splice p β).restrict η ∈ (spec η).le (a.val.splice p β η) (b.val.splice p β η)
    by_cases hηβ : η < β
    · rw [restrict_splice_of_le _ _ hηβ.le, splice_of_lt _ _ hηβ, splice_of_lt _ _ hηβ]
      exact hab η (Th.coe_lt_coe.2 hηβ)
    · rw [splice_of_not_lt _ _ hηβ, splice_of_not_lt _ _ hηβ]
      have hl := (splice_mem hβα a.mem hp).2.2 η hη
      rw [splice_of_not_lt _ _ hηβ] at hl
      exact le_refl_of_legal hl
  have h1 := Relation.ReflTransGen.lift (r := fun a b : C β => Rle spec β a.val b.val)
    (p := fun a b : C α => Rle spec α a.val b.val) f (fun a b hab => hf a b hab) _ _ hqp
  refine le_trans h1 (ct_le_of_val_eq ?_)
  exact splice_restrict_self p β

end Splice

/-! ### Legality of a word only reads the prefix -/

/-- Lemma 4.1 (i) for the order: legality of a word in `S_β` only reads the prefix of the
condition below any `γ ≥ β`; thus `S_β` computed in `V[H_α]` and in `V[H_γ]` coincide. -/
theorem sok_restrict_iff {β : WithTop Th} {γ : Th} (hβγ : β ≤ (γ : WithTop Th)) (p : Cond)
    (w : Word) : p.restrict γ ∈ Sok β w ↔ p ∈ Sok β w := by
  have key : ∀ ρ : Th, (ρ : WithTop Th) < β →
      (p.restrict γ).restrict ρ.succ = p.restrict ρ.succ :=
    fun ρ hρ => restrict_restrict_of_le p (Th.coe_le_coe.1 ((Th.succ_le_of_coe_lt hρ).trans hβγ))
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun ρ h0 hρ hne => by rw [← key ρ hρ]; exact h4 ρ h0 hρ hne⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun ρ h0 hρ hne => by rw [key ρ hρ]; exact h4 ρ h0 hρ hne⟩

end Fac

open Fac

section Res

variable {α β : WithTop Th} {γ : Th} (hγα : (γ : WithTop Th) ≤ α) (hβγ : β ≤ (γ : WithTop Th))

/-- The restriction `C_α * S_β → C_γ * S_β`, `(p, s) ↦ (p|γ, s)` (`β ≤ γ ≤ α`). -/
def resP (x : Pt α β) : Pt (γ : WithTop Th) β :=
  ⟨(x.val.1.restrict γ, x.val.2), restrict_mem_Cset x.mem.1 hγα,
    (sok_restrict_iff hβγ _ _).2 x.mem.2⟩

@[simp] theorem resP_val (x : Pt α β) : (resP hγα hβγ x).val = (x.val.1.restrict γ, x.val.2) :=
  rfl

/-- Lemma 4.1 (i): the restriction is a projection of `C_α * S_β` onto `C_γ * S_β`. -/
theorem resP_isProj : L2.IsProj (resP hγα hβγ) where
  mono a b h := ⟨ctRes_mono hγα h.1, h.2⟩
  lift z y hy := by
    have hq : y.val.1 ∈ Cs (γ : WithTop Th) := y.mem.1
    have hs := splice_mem hγα hq z.mem.1
    have hr : (y.val.1.splice z.val.1 γ).restrict γ = y.val.1 := splice_restrict_eq hq _
    have hS : y.val.1.splice z.val.1 γ ∈ Sok β y.val.2 := by
      rw [← sok_restrict_iff hβγ, hr]
      exact y.mem.2
    refine ⟨⟨(y.val.1.splice z.val.1 γ, y.val.2), hs, hS⟩, ⟨?_, hy.2⟩, ⟨ct_le_of_val_eq hr, le_rfl⟩⟩
    exact splice_le hγα hq z.mem.1 hy.1

/-- In the pull-back along `resP` a word atom stays a word atom. -/
theorem resP_pre_wordAtom (w : Word) :
    L2.pre (resP hγα hβγ) (wordAtom w : Set (Pt (γ : WithTop Th) β)) =
      (wordAtom w : Set (Pt α β)) := by
  ext z
  constructor
  · rintro ⟨a, ha, hz⟩
    exact le_trans hz.2 ha
  · intro hz
    exact ⟨resP hγα hβγ z, hz, le_rfl⟩

theorem resP_preBits_codeBits (y : PCode) :
    L2.preBits (resP hγα hβγ) (codeBits y : Bits (Pt (γ : WithTop Th) β)) =
      (codeBits y : Bits (Pt α β)) := by
  unfold codeBits
  rw [L2.preBits_bits]
  simp only [resP_pre_wordAtom]

theorem resP_preF_memF (F : CCode) (y : ℕ → PCode) :
    L2.preF (resP hγα hβγ)
        (memF wordAtom F (fun i => (codeBits (y i) : Bits (Pt (γ : WithTop Th) β)))) =
      memF wordAtom F (fun i => (codeBits (y i) : Bits (Pt α β))) := by
  rw [L2.preF_memF]
  simp only [resP_pre_wordAtom, resP_preBits_codeBits]

theorem resP_preF_adjF (y y' : PCode) :
    L2.preF (resP hγα hβγ)
        (adjF (codeBits y : Bits (Pt (γ : WithTop Th) β)) (codeBits y')) =
      adjF (codeBits y : Bits (Pt α β)) (codeBits y') := by
  rw [L2.preF_adjF, resP_preBits_codeBits, resP_preBits_codeBits]

theorem resP_preF_eqF (y y' : PCode) :
    L2.preF (resP hγα hβγ)
        (eqF (codeBits y : Bits (Pt (γ : WithTop Th) β)) (codeBits y')) =
      eqF (codeBits y : Bits (Pt α β)) (codeBits y') := by
  rw [L2.preF_eqF, resP_preBits_codeBits, resP_preBits_codeBits]

/-- Lemma 4.1 (i): membership of a tuple of codes in a color has the same value in `C_α * S_β`
and in `C_γ * S_β`. -/
theorem forces_memF_resP (F : CCode) (y : ℕ → PCode) (x : Pt α β) :
    x ⊩ (memF wordAtom F (fun i => codeBits (y i))).val ↔
      resP hγα hβγ x ⊩ (memF wordAtom F (fun i => codeBits (y i))).val := by
  rw [← resP_preF_memF hγα hβγ, L2.val_preF (resP_isProj hγα hβγ)]
  exact Iff.rfl

theorem forces_not_memF_resP (F : CCode) (y : ℕ → PCode) (x : Pt α β) :
    x ⊩ (memF wordAtom F (fun i => codeBits (y i))).valᶜ ↔
      resP hγα hβγ x ⊩ (memF wordAtom F (fun i => codeBits (y i))).valᶜ := by
  rw [← resP_preF_memF hγα hβγ, L2.val_preF (resP_isProj hγα hβγ),
    ← L2.pull_compl (resP_isProj hγα hβγ)]
  exact Iff.rfl

/-- Lemma 4.1 (i): adjacency of two codes has the same value in `C_α * S_β` and `C_γ * S_β`. -/
theorem forces_adjF_resP (y y' : PCode) (x : Pt α β) :
    x ⊩ (adjF (codeBits y) (codeBits y')).val ↔
      resP hγα hβγ x ⊩ (adjF (codeBits y) (codeBits y')).val := by
  rw [← resP_preF_adjF hγα hβγ, L2.val_preF (resP_isProj hγα hβγ)]
  exact Iff.rfl

/-- Lemma 4.1 (i): equality of two codes has the same value in `C_α * S_β` and `C_γ * S_β`. -/
theorem forces_eqF_resP (y y' : PCode) (x : Pt α β) :
    x ⊩ (eqF (codeBits y) (codeBits y')).val ↔
      resP hγα hβγ x ⊩ (eqF (codeBits y) (codeBits y')).val := by
  rw [← resP_preF_eqF hγα hβγ, L2.val_preF (resP_isProj hγα hβγ)]
  exact Iff.rfl

/-- Any statement pulled back along `resP`. -/
theorem forces_preF_resP (φ : BForm (Pt (γ : WithTop Th) β)) (x : Pt α β) :
    x ⊩ (L2.preF (resP hγα hβγ) φ).val ↔ resP hγα hβγ x ⊩ φ.val := by
  rw [L2.val_preF (resP_isProj hγα hβγ)]
  exact Iff.rfl

end Res

/-- `(p, ∅)` is a pair of `C_α * S_β`. -/
theorem factor_pair_empty_mem {α β : WithTop Th} {p : Cond} (hp : p ∈ Cs α) :
    (p, Word.empty) ∈ PSet spec (cliqueVal spec) α β :=
  ⟨hp, inS_empty p⟩

/-- Lemma 4.1 (i) for the test (2): for `p ∈ C_α` and `γ ≤ α`, `p|γ ⊩_{C_γ} 1_{S_γ} ⊩ z ∉ F`
(the test computed in `V[H_γ]`) iff `(p, ∅) ⊩ z ∉ F` in `C_α * S_γ` (the test computed in
`V[H_α]`). -/
theorem forcedOne_memF_restrict_iff {α : WithTop Th} {γ : Th} (hγα : (γ : WithTop Th) ≤ α) {p : Cond}
    (hp : p ∈ Cs α) (F : CCode) (y : ℕ → PCode) :
    p.restrict γ ∈ forcedOne spec γ (memF wordAtom F (fun i => codeBits (y i))).valᶜ ↔
      (⟨(p, Word.empty), factor_pair_empty_mem hp⟩ : Pt α (γ : WithTop Th)) ⊩
        (memF wordAtom F (fun i => codeBits (y i))).valᶜ := by
  rw [forces_not_memF_resP hγα le_rfl F y]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    exact ⟨_, h⟩

/-- The same for an arbitrary statement of `C_γ * S_γ`, pulled back along `resP`. -/
theorem forcedOne_preF_restrict_iff {α : WithTop Th} {γ : Th} (hγα : (γ : WithTop Th) ≤ α) {p : Cond}
    (hp : p ∈ Cs α) (φ : BForm (PG spec γ)) :
    p.restrict γ ∈ forcedOne spec γ φ.val ↔
      (⟨(p, Word.empty), factor_pair_empty_mem hp⟩ : Pt α (γ : WithTop Th)) ⊩
        (L2.preF (resP hγα le_rfl) φ).val := by
  rw [forces_preF_resP hγα le_rfl]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    exact ⟨_, h⟩

end

end OCA
