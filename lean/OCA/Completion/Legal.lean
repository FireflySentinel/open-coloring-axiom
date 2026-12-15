import OCA.Completion.Setting

/-!
# §6: the cuts `h^λ` are conditions, and `h^λ ≤ h^ξ` for `ξ ≤ λ`

All predecessors of a retained node are retained, and the prescribed closure of the colors uses no
further nodes: a formal projection has the nodes of its argument, a formal section at point codes
of retained nodes uses predecessors of those nodes.  No height changes between two cuts, so neither
extension rule requires a test.
-/

namespace OCA

namespace Comp

open Classical

noncomputable section

/-! ## Nodes of codes -/

theorem CCode.nodes_sec (F : CCode) (e : Finset ℕ) (y : ℕ → PCode) :
    CCode.nodes (ColorCode.sec F e y) = F.nodes ∪ ⋃ i, (y i).nodes := by
  ext n
  simp only [CCode.nodes, PCode.nodes, ColorCode.words, Set.mem_iUnion, Set.mem_union,
    exists_prop]
  constructor
  · rintro ⟨w, hw | ⟨i, hi⟩, hn⟩
    · exact Or.inl ⟨w, hw, hn⟩
    · exact Or.inr ⟨i, w, hi, hn⟩
  · rintro (⟨w, hw, hn⟩ | ⟨i, w, hi, hn⟩)
    · exact ⟨w, Or.inl hw, hn⟩
    · exact ⟨w, Or.inr ⟨i, hi⟩, hn⟩

theorem CCode.nodes_dop (F : CCode) (e : Finset ℕ) (σ τ : Stem) :
    CCode.nodes (ColorCode.dop F e σ τ) = F.nodes := rfl

theorem PCode.nodes_empty : PCode.nodes (⟨∅⟩ : PCode) = ∅ := by
  ext n
  simp [PCode.nodes, PtCode.words]

/-! ## Cuts of entries -/

theorem Datum.cut_small {x : Datum} (hx : x.Small) (J : Set Node) : (Datum.cut J x).Small := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx
  refine ⟨h1.mono Set.inter_subset_left, h2.mono fun F hF => hF.1, fun t ξ h => ?_,
    fun t ξ y h => ?_, fun F hF => h5 F hF.1⟩
  · by_cases ht : t ∈ J
    · simp only [Datum.cut, ite_eq_left ht] at h
      exact ⟨⟨(h3 t ξ h).1, ht⟩, (h3 t ξ h).2⟩
    · simp [Datum.cut, ht] at h
  · by_cases ht : t ∈ J
    · simp only [Datum.cut, ite_eq_left ht] at h
      exact h4 t ξ y h
    · simp [Datum.cut, ht] at h

theorem cut_small {p : Cond} (hp : p.Small) (J : Set Node) : (Cond.cut p J).Small := by
  refine ⟨hp.1.mono fun ξ hξ => ?_, fun ξ => ?_⟩
  · intro he
    apply hξ
    show Cond.cut p J ξ = Datum.empty
    simp only [Cond.cut, ite_eq_left he]
  · simp only [Cond.cut]
    split_ifs with he
    · exact ⟨Set.countable_empty, Set.countable_empty, fun t ξ h => (h rfl).elim,
        fun t ξ y h => by simp [Datum.empty] at h, fun F hF => hF.elim⟩
    · exact Datum.cut_small (hp.2 ξ) J

theorem Datum.cut_codes (J : Set Node) (x : Datum) : (Datum.cut J x).codes ⊆ x.codes := by
  rintro y ⟨t, ξ, h⟩
  by_cases ht : t ∈ J
  · simp only [Datum.cut, ite_eq_left ht] at h
    exact ⟨t, ξ, h⟩
  · simp [Datum.cut, ht] at h

/-- A cut of a legal entry by a downward closed set is legal over every prefix that is a
condition. -/
theorem cut_legal {ξ : Th} (h0 : ¬ ξ.IsZero) {x : Datum} {c c' : Cond}
    (hx : c ∈ posLegal spec ξ (D ξ) x) (hc' : c' ∈ Cs ξ) {J : Set Node} (hJ : DownClosed J) :
    c' ∈ (spec ξ).legal (Datum.cut J x) := by
  rw [spec_legal_pos h0]
  obtain ⟨-, hsm, hlist, hseq, hcol, hdop, hsec⟩ := hx
  refine ⟨hc', Datum.cut_small hsm J, fun n hn => hlist hn.1, fun t ζ y hy => ?_,
    fun F hF => hcol F hF.1, fun F hF e he hes σ τ hcr => ⟨hdop F hF.1 e he hes σ τ hcr, hF.2⟩,
    fun F hF e he hes y hy => ⟨hsec F hF.1 e he hes y ⟨fun i hi => Datum.cut_codes J x (hy.1 i hi),
      hy.2⟩, ?_⟩⟩
  · by_cases ht : t ∈ J
    · simp only [Datum.cut, ite_eq_left ht] at hy
      exact hseq t ζ y hy
    · simp [Datum.cut, ht] at hy
  · rw [CCode.nodes_sec]
    refine Set.union_subset hF.2 (Set.iUnion_subset fun i => ?_)
    by_cases hi : i ∈ e
    · obtain ⟨t, ζ, hty⟩ := hy.1 i hi
      by_cases ht : t ∈ J
      · simp only [Datum.cut, ite_eq_left ht] at hty
        exact (hseq t ζ _ hty).trans (hJ t ht)
      · simp [Datum.cut, ht] at hty
    · rw [hy.2 i hi, PCode.nodes_empty]
      exact Set.empty_subset _

/-! ## `h^λ` is a condition -/

namespace Setting

variable {𝒬 : Set QFam} (S : Setting 𝒬)

theorem h_zero {ξ : Th} (h0 : ξ.IsZero) : S.h ξ = Datum.empty := entry_zero S.h_mem h0

/-- `h^λ` is a condition of `C_α`. -/
theorem hc_mem (ℓ : WithTop Th) : S.hc ℓ ∈ Cs S.α := by
  have hsmall : (S.hc ℓ).Small := cut_small S.h_mem.1 _
  have hvan : ∀ η : Th, ¬ (η : WithTop Th) < S.α → S.hc ℓ η = Datum.empty := fun η hη => by
    rw [hc_apply, S.h_mem.2.1 η hη, ite_eq_left rfl]
  refine ⟨hsmall, hvan, ?_⟩
  intro ξ
  induction ξ using WellFoundedLT.induction with
  | _ ξ IH =>
  intro hξα
  have hpre : (S.hc ℓ).restrict ξ ∈ Cs ξ := by
    refine ⟨restrict_small hsmall ξ, fun η hη => restrict_not_lt _
      (fun h => hη (Th.coe_lt_coe.2 h)), fun η hη => ?_⟩
    have hηξ : η < ξ := Th.coe_lt_coe.1 hη
    rw [restrict_restrict _ hηξ.le, restrict_lt _ hηξ]
    exact IH η hηξ (lt_trans hη hξα)
  by_cases he : S.h ξ = Datum.empty
  · have h0 : S.hc ℓ ξ = Datum.empty := by rw [hc_apply, ite_eq_left he]
    rw [h0]
    exact legal_empty hpre
  · have h0 : S.hc ℓ ξ = Datum.cut (S.J ℓ) (S.h ξ) := by rw [hc_apply, ite_eq_right he]
    have hz : ¬ ξ.IsZero := fun hz => he (S.h_zero hz)
    rw [h0]
    exact cut_legal hz (legal_pos S.h_mem hξα hz) hpre (S.J_down ℓ)

/-- `posRules` holds trivially when the height does not change. -/
theorem posRules_of_height {γ : Th} {x' x : Datum} (hne : ∀ F ∈ x.colors, F.dim.Nonempty)
    (hh : x'.height = x.height) (c : C γ) : c ⊩ posRules spec γ x' x := by
  unfold posRules
  refine forces_iInf.2 fun F => forces_iInf.2 fun hF => forces_iInf.2 fun ts =>
    forces_iInf.2 fun ξs => forces_iInf.2 fun hN => ?_
  exfalso
  obtain ⟨i, hi⟩ := hne F hF
  have := hN.1 i hi
  rw [hh] at this
  exact absurd (lt_of_le_of_lt this.2.1 this.2.2.1) (lt_irrefl _)

/-- `h^λ ≤ h^ν` for `ν ≤ λ`. -/
theorem hc_le_of_le {ν ℓ : WithTop Th} (hνℓ : ν ≤ ℓ) : Cle S.α (S.hc ℓ) (S.hc ν) := by
  refine ⟨S.hc_mem ℓ, S.hc_mem ν, Relation.ReflTransGen.single ?_⟩
  intro ξ hξ
  have hJ : S.J ν ⊆ S.J ℓ := S.J_mono hνℓ
  have hr : (S.hc ℓ).restrict ξ ∈ Cs ξ := restrict_mem_Cs (S.hc_mem ℓ) hξ.le
  show (S.hc ℓ).restrict ξ ∈ (spec ξ).le (S.hc ℓ ξ) (S.hc ν ξ)
  by_cases h0 : ξ.IsZero
  · rw [spec_le_zero' h0]
    exact hr
  rw [spec_le_pos h0]
  by_cases he : S.h ξ = Datum.empty
  · rw [hc_apply, hc_apply, ite_eq_left he, ite_eq_left he]
    refine ⟨hr, subset_rfl, le_rfl, fun _ _ _ _ => rfl, subset_rfl,
      fun _ _ _ _ _ _ h1 h2 => absurd h2 (not_lt.2 h1), posRules_of_height
        (x' := Datum.empty) (x := Datum.empty) (fun F hF => hF.elim) rfl _⟩
  · rw [hc_apply, hc_apply, ite_eq_right he, ite_eq_right he]
    have hcol := (entry_facts S.h_mem ξ).2.2.2
    refine ⟨hr, Set.inter_subset_inter_right _ hJ, le_rfl, fun t ht ζ _ => ?_,
      fun F hF => ⟨hF.1, hF.2.trans hJ⟩, fun _ _ _ _ _ _ h1 h2 => absurd h2 (not_lt.2 h1),
      posRules_of_height (x' := Datum.cut (S.J ℓ) (S.h ξ)) (x := Datum.cut (S.J ν) (S.h ξ))
        (fun F hF => (hcol F hF.1).1) rfl _⟩
    show (if t ∈ S.J ℓ then (S.h ξ).seq t ζ else none) =
      (if t ∈ S.J ν then (S.h ξ).seq t ζ else none)
    rw [ite_eq_left ht.2, ite_eq_left (hJ ht.2)]

/-- `h ≤ h^λ`. -/
theorem h_le_hc {ℓ : WithTop Th} (hℓ : ℓ ≤ S.α) : Cle S.α S.h (S.hc ℓ) := by
  have := S.hc_le_of_le hℓ
  rwa [S.hc_top] at this

end Setting

end

end Comp

end OCA
