import OCA.Sec5.StepT
import OCA.Sec5.StepC
import OCA.Sec5.StepR
import OCA.Sec5.Lim

/-!
# Lemma 6 (PROOF.md §5): restriction to a countable model and completion

For a cut `ℓ ∈ M ∩ (α + 1)`:

* `h^ℓ` is a condition of `C_α` (`lemma6_cond`), and the `h^ℓ` decrease with `ℓ` (`lemma6_mono`);
* if `h^ℓ ∈ H_α` then `π h ∈ H_α` for some permutation `π` fixing `J_ℓ` (`lemma6`); ground form:
  every `q ≤ h^ℓ` is compatible with some `π h`;
* if `h^ℓ` is realized by `σ` fixing `I`, the completion keeps the action of `σ` on `J_ℓ`
  (`lemma6_keep`);
* at an `R` layer `β ∈ M ∩ α` (`lemma6_R`, ground form): below `q ≤ h^β` the new nodes can be sent
  to images whose retention sets are contained in given references and avoid given countably many
  free positions, realizing `h^{β+1}`.
-/

namespace OCA

open Classical Cardinal

noncomputable section

namespace Sec5

variable {𝒬 : Set QFam}

namespace Setting

variable (S : Setting 𝒬)

/-! ## Assembling the steps -/

/-- Trivial layers carry no nodes. -/
theorem D_triv {β : Th} (hT : ¬ β.IsT) (hR : ¬ β.IsR) (hZ : β ≠ Th.zero) : D β = ∅ := by
  show (spec β).nodes = ∅
  rw [Layers.spec_nodes]
  unfold layerNodes
  rw [if_neg (show ¬ β.IsZero from hZ), if_neg hT, if_neg hR]

theorem step_triv (hS : S.Shorter) {β : Th} (hT : ¬ β.IsT) (hR : ¬ β.IsR)
    (hZ : β ≠ Th.zero) (hβ : S.IsCut β) (hβα : (β : WithTop Th) < S.α) : S.StepAt β := by
  have hD : Dlt (β.succ : WithTop Th) = Dlt (β : WithTop Th) := by
    ext n
    constructor
    · rintro ⟨η, hη, hn⟩
      have hle : η ≤ β := Th.lt_succ_iff.1 (Th.coe_lt_coe.1 hη)
      rcases eq_or_lt_of_le hle with rfl | hlt
      · have hn' : n ∈ D η := hn
        rw [D_triv hT hR hZ] at hn'
        exact hn'.elim
      · exact ⟨η, Th.coe_lt_coe.2 hlt, hn⟩
    · exact fun h => Dlt_mono (Th.coe_le_coe.2 (Th.lt_succ β).le) h
  have hJ : S.J (β.succ : WithTop Th) = S.J β := by
    show S.I ∪ _ = S.I ∪ _
    rw [hD]
  intro q hq
  refine ⟨NodeEquiv.refl, PRelab.refl, fun _ _ => rfl, q, cle_refl hq.1, ?_⟩
  rw [Cond.map_refl]
  show Cle S.α q (Cond.cut S.h (S.J (β.succ : WithTop Th)))
  rw [hJ]
  exact hq

theorem step_all (hS : S.Shorter) (β : Th) (hβ : S.IsCut β) (hβα : (β : WithTop Th) < S.α) :
    S.StepAt β := by
  by_cases hT : β.IsT
  · exact S.step_T hS hT hβ hβα
  by_cases hR : β.IsR
  · exact S.step_R hS hR hβ hβα
  by_cases hZ : β = Th.zero
  · subst hZ
    exact S.step_C hS hβ hβα
  · exact S.step_triv hS hT hR hZ hβ hβα

/-- Lemma 6 in a setting, given Lemma 6 for the shorter environments. -/
theorem main_of_shorter (hS : S.Shorter) :
    (∀ ℓ, S.IsCut ℓ → S.hc ℓ ∈ Cs S.α) ∧ ∀ ℓ, S.IsCut ℓ → S.Fwd ℓ :=
  ⟨fun ℓ hℓ => S.hc_mem hS hℓ,
    S.fwd_all (fun ℓ hℓ => S.hc_mem hS hℓ) (S.step_all hS) (fun ℓ hℓ hl hne => S.step_lim hS hℓ hl hne)⟩


end Setting

/-- Lemma 6 in every setting (induction on the length). -/
theorem Setting.main {𝒬 : Set QFam} (S : Setting 𝒬) :
    (∀ ℓ, S.IsCut ℓ → S.hc ℓ ∈ Cs S.α) ∧ ∀ ℓ, S.IsCut ℓ → S.Fwd ℓ := by
  have hcoe : ∀ a : Th, ∀ S : Setting 𝒬, S.α = a →
      (∀ ℓ, S.IsCut ℓ → S.hc ℓ ∈ Cs S.α) ∧ ∀ ℓ, S.IsCut ℓ → S.Fwd ℓ := by
    intro a
    induction a using WellFoundedLT.induction with
    | _ a IH =>
      intro S hSa
      refine S.main_of_shorter fun γ hγ hγα => ?_
      rw [hSa] at hγα
      obtain ⟨c, rfl⟩ : ∃ c : Th, (c : WithTop Th) = γ := WithTop.ne_top_iff_exists.1 hγα.ne_top
      have := IH c (Th.coe_lt_coe.1 hγα) (S.restrict c hγ) rfl
      exact ⟨this.1, this.2 c ⟨le_rfl, hγ.2⟩⟩
  refine S.main_of_shorter fun γ hγ hγα => ?_
  obtain ⟨c, rfl⟩ : ∃ c : Th, (c : WithTop Th) = γ := WithTop.ne_top_iff_exists.1 hγα.ne_top
  have := hcoe c (S.restrict c hγ) rfl
  exact ⟨this.1, this.2 c ⟨le_rfl, hγ.2⟩⟩

namespace Setting

variable (S : Setting 𝒬)

/-! ## Lemma 6 -/

/-- Lemma 6: every `h^ℓ` is a condition of `C_α`. -/
theorem lemma6_cond {ℓ : WithTop Th} (hℓ : S.IsCut ℓ) : S.hc ℓ ∈ Cs S.α := S.main.1 ℓ hℓ

/-- `h^ℓ ≤ h^ν` for cuts `ν ≤ ℓ` (no heights increase). -/
theorem lemma6_mono {ν ℓ : WithTop Th} (hν : S.IsCut ν) (hℓ : S.IsCut ℓ) (hνℓ : ν ≤ ℓ) :
    Cle S.α (S.hc ℓ) (S.hc ν) :=
  S.hc_le_of_le (S.lemma6_cond hν) (S.lemma6_cond hℓ) hνℓ

/-- Lemma 6, general form: if `h^ℓ` is realized by a permutation `σ` fixing `I`, the completion
keeps the action of `σ` on `J_ℓ`. -/
theorem lemma6_keep {ℓ : WithTop Th} (hℓ : S.IsCut ℓ) {σ : NodeEquiv} (hσ : Relab σ)
    (hσI : Fixes σ S.I) {q : Cond} (hq : Cle S.α q ((S.hc ℓ).map σ)) :
    ∃ π : NodeEquiv, Relab π ∧ Fixes π S.I ∧ AgreeOn π σ (S.J ℓ) ∧
      ∃ r, Cle S.α r q ∧ Cle S.α r (S.h.map π) := by
  obtain ⟨π, hπ, hπI, hag, r, hrq, hr⟩ :=
    S.main.2 S.α ⟨le_rfl, S.α_mem⟩ ℓ hℓ hℓ.1 σ hσ hσI q hq
  rw [S.hc_top] at hr
  exact ⟨π, hπ, hπI, hag, r, hrq, hr⟩

/-- Lemma 6: if `h^ℓ ∈ H_α`, then `π h ∈ H_α` for some permutation `π` fixing `J_ℓ`.  Ground
form: every `q ≤ h^ℓ` is compatible with some `π h`. -/
theorem lemma6 {ℓ : WithTop Th} (hℓ : S.IsCut ℓ) {q : Cond} (hq : Cle S.α q (S.hc ℓ)) :
    ∃ π : NodeEquiv, Relab π ∧ Fixes π (S.J ℓ) ∧ ∃ r, Cle S.α r q ∧ Cle S.α r (S.h.map π) := by
  have hq' : Cle S.α q ((S.hc ℓ).map NodeEquiv.refl) := by rw [Cond.map_refl]; exact hq
  obtain ⟨π, hπ, -, hag, r, hrq, hr⟩ :=
    S.lemma6_keep hℓ PRelab.refl (fun _ _ => rfl) hq'
  exact ⟨π, hπ, fun n hn => hag n hn, r, hrq, hr⟩

/-- Lemma 6 for the shorter environments, from Lemma 6 in every setting. -/
theorem shorter_of_main : S.Shorter := fun c hc _ =>
  ⟨(S.restrict c hc).main.1, (S.restrict c hc).main.2 c ⟨le_rfl, hc.2⟩⟩

/-- Lemma 6 at an `R` layer `β ∈ M ∩ α`, the strengthened assertion in ground form: below
`q ≤ h^β` there are an admissible `ρ` fixing `J_β` and `r ≤ q, ρ h^{β+1}` such that at the layer
`β` of `r` the string of every new image `ρ n` is contained in the strings of the given references
`Vx n` (images of `n` under completions of `h`: they copy `h` below `η` and the old brothers from
`η` on), and for the free new nodes avoids the given countable set of positions `E₀ ⊆ [η, ω₁)`
(PROOF.md: 「可以把同父自由节点的公共尾部取为任意 `U'_t ⊆ U_t`，只要 `U_t ∖ U'_t` 可数」). -/
theorem lemma6_R {β : Th} (hβR : β.IsR) (hβ : S.IsCut β) (hβα : (β : WithTop Th) < S.α)
    {q : Cond} (hq : Cle S.α q (S.hc β)) (Vx : Node → Set Node)
    (hVx : ∀ n ∈ S.New β, (Vx n).Countable ∧ ∀ v ∈ Vx n, ∃ σ : NodeEquiv, Relab σ ∧
      (∀ m ∈ S.J β ∩ Dlt (β.succ : WithTop Th), σ.toEquiv m = m) ∧ σ.toEquiv n = v ∧
      Layers.RExt (q β).r ((S.h β).r.map σ))
    (E₀ : Set (Node × Om1)) (hE₀c : E₀.Countable) (hE₀η : ∀ z ∈ E₀, S.η ≤ z.2) :
    ∃ ρ : NodeEquiv, Relab ρ ∧ Fixes ρ (S.J β) ∧ ∃ r, Cle S.α r q ∧
      Cle S.α r ((S.hc (β.succ : WithTop Th)).map ρ) ∧
      (∀ n ∈ S.New β, ρ.toEquiv n ∈ (r β).r.nodes) ∧
      (∀ n ∈ S.New β, ∀ v ∈ Vx n, v ∈ (r β).r.nodes ∧
        ∀ ζ < (r β).r.height, (r β).r.str (ρ.toEquiv n) ζ = true → (r β).r.str v ζ = true) ∧
      (∀ n ∈ S.New β, ¬ S.OldBro β n → ∀ ξ, (n.par, ξ) ∈ E₀ →
        ξ < (r β).r.height ∧ (r β).r.str (ρ.toEquiv n) ξ = false) :=
  S.stepR_ground S.shorter_of_main (S.kinds qAntiS_mem_kinds5) (S.kinds qGamS_mem_kinds5) hβR hβ
    hβα hq Vx hVx E₀ hE₀c hE₀η

end Setting

end Sec5

end

end OCA
