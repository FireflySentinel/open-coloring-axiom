import OCA.Completion.Glue

/-!
# §6.1: decisions on a prefix pass to a restriction, formula (11)

If `γ ∈ M ∩ α`, the sequence `g_i|γ` meets all dense subsets of `C_γ` in `M` (`Setting.restrict`),
its union is `h|γ` (`Setting.restrict_h`), and taking a cut commutes with taking this prefix
(`Setting.restrict_hc`).

Formula (11): if `h|γ ⊩ φ(c, Ḣ_γ)` with the nodes of `c` in `J^γ_λ`, then for every permutation
`ρ`, `ρ(h^λ|γ) ⊩ φ(ρ c, Ḣ_γ)`.  Ground form (`Setting.prefix_real`): below every
`r ≤ ρ(h^λ|γ)` there are `r' ≤ r` and `σ` agreeing with `ρ` on `J^γ_λ` with `r' ≤ σ(h|γ)`
(pull `r` back by `ρ`, apply Lemma 6.1 at length `γ`, push forward).  Since `σ c = ρ c`, any
statement invariant under renaming that `h|γ` forces is forced by `r'` about `ρ c`.
-/

namespace OCA

namespace Comp

open Classical Transport

noncomputable section

namespace Setting

variable {𝒬 : Set QFam} (S : Setting 𝒬)

theorem lay_cut {γ : Th} (hγM : γ ∈ S.M.lay) (hγα : (γ : WithTop Th) < S.α) :
    S.IsCut (γ : WithTop Th) := ⟨hγα.le, hγM⟩

/-- `J_{min λ γ} ∩ D_{<γ} = J_λ ∩ D_{<γ}`. -/
theorem J_min_inter (ℓ γ : WithTop Th) : S.J (min ℓ γ) ∩ Dlt γ = S.J ℓ ∩ Dlt γ := by
  rcases le_total ℓ γ with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    ext n
    simp only [J, Set.mem_inter_iff, Set.mem_union]
    constructor
    · rintro ⟨_, hn⟩
      exact ⟨Or.inr (Dlt_mono h hn), hn⟩
    · rintro ⟨_, hn⟩
      exact ⟨Or.inr hn, hn⟩

/-- **(11)**, ground form. -/
theorem prefix_real (hS : S.Shorter) {γ : Th} (hγM : γ ∈ S.M.lay)
    (hγα : (γ : WithTop Th) < S.α) {ℓ : WithTop Th} (hℓ : S.IsCut ℓ) {ρ : NodeEquiv}
    (hρ : Relab ρ) {r : Cond} (hr : Cle γ r (((S.hc ℓ).restrict γ).map ρ)) :
    ∃ σ : NodeEquiv, Relab σ ∧ AgreeOn σ ρ (S.J ℓ ∩ Dlt γ) ∧
      ∃ r', Cle γ r' r ∧ Cle γ r' ((S.h.restrict γ).map σ) := by
  have hγc := S.lay_cut hγM hγα
  set R := S.restrict γ hγc with hR
  have hRc : R.IsCut (min ℓ γ) := by
    refine ⟨min_le_right ℓ γ, ?_⟩
    rcases le_total ℓ (γ : WithTop Th) with h | h
    · rw [min_eq_left h]; exact hℓ.2
    · rw [min_eq_right h]; exact hγc.2
  have hRhc : R.hc (min ℓ γ) = (S.hc ℓ).restrict γ := by
    rw [hR, S.restrict_hc γ hγc ℓ, Cond.res_coe]
  have hRh : R.h = S.h.restrict γ := by rw [hR, S.restrict_h, Cond.res_coe]
  have hRJ : R.J (min ℓ γ) = S.J ℓ ∩ Dlt γ := by
    rw [hR, S.restrict_J γ hγc (min_le_right ℓ γ), S.J_min_inter]
  have hpull : Cle γ (r.map ρ.symm) ((S.hc ℓ).restrict γ) := by
    have := (relab_cle hρ.symm).2 hr
    rwa [Cond.map_symm_map] at this
  rw [← hRhc] at hpull
  obtain ⟨π, hπ, hπJ, s, hsr, hs⟩ := hS γ hγc hγα (min ℓ γ) hRc _ hpull
  rw [hRJ] at hπJ
  rw [hRh] at hs
  refine ⟨π.trans ρ, Relab.trans hπ hρ, fun n hn => ?_, s.map ρ, ?_, ?_⟩
  · show ρ.toEquiv (π.toEquiv n) = ρ.toEquiv n
    rw [hπJ n hn]
  · have := (relab_cle hρ).2 hsr
    rwa [Cond.map_map_symm] at this
  · rw [← Cond.map_map]
    exact (relab_cle hρ).2 hs

/-- (11) for a statement of `C_γ` (an element of `RO C_γ`) invariant under the permutations fixing
`J^γ_λ`: if `h|γ` forces it, so does `h^λ|γ`. -/
theorem prefix_forces (hS : S.Shorter) {γ : Th} (hγM : γ ∈ S.M.lay)
    (hγα : (γ : WithTop Th) < S.α) {ℓ : WithTop Th} (hℓ : S.IsCut ℓ) {φ : RO (C γ)}
    (hinv : ∀ (σ : NodeEquiv) (hσ : Relab σ), Fixes σ (S.J ℓ ∩ Dlt γ) →
      roMap (hσ.cmap le_top) φ = φ)
    (hm : S.h.restrict γ ∈ Cs (γ : WithTop Th)) (hφ : (⟨S.h.restrict γ, hm⟩ : C γ) ⊩ φ)
    (hm' : (S.hc ℓ).restrict γ ∈ Cs (γ : WithTop Th)) :
    (⟨(S.hc ℓ).restrict γ, hm'⟩ : C γ) ⊩ φ := by
  refine forces_of_dense fun r hr => ?_
  have hr' : Cle γ r.val (((S.hc ℓ).restrict γ).map NodeEquiv.refl) := by
    rw [Cond.map_refl]
    exact ⟨r.mem, hm', hr⟩
  obtain ⟨σ, hσ, hag, r', hr'r, hr'h⟩ := S.prefix_real hS hγM hγα hℓ Relab.refl hr'
  refine ⟨⟨r', hr'r.1⟩, hr'r.2.2, ?_⟩
  have h1 : hσ.cmap le_top (⟨S.h.restrict γ, hm⟩ : C γ) ⊩ roMap (hσ.cmap le_top) φ :=
    (forces_roMap_apply _ _ _).2 hφ
  rw [hinv σ hσ hag] at h1
  exact h1.mono hr'h.2.2

end Setting

end

end Comp

end OCA
