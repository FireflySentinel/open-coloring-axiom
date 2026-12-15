import OCA.Completion.Legal
import OCA.Completion.PermIface

/-!
# §6.2: the induction through the cuts, and the induction on the length

Lemma 6.1 (`Setting.Lem`): for every cut `λ` and every `p ≤ h^λ` there are `q ≤ p` and a
permutation `π` fixing `J_λ` with `q ≤ π h`.

For a fixed setting (with Lemma 6.1 known at the shorter lengths, `Setting.Shorter`) the
completion runs forward along the cuts of `M ∩ (α + 1)` (formula (12)):

* `Fwd ℓ`: from any cut `ν ≤ ℓ` already realized (`q ≤ σ h^ν`, `σ` fixing `I`), the cut `ℓ` is
  realized by a permutation agreeing with `σ` on `J_ν`;
* `StepAt β`: the step from the cut `β` to the cut `β + 1` (pulled back by the permutation of the
  cut `β`, so that we start below `h^β` and seek `ρ` fixing `J_β`);
* `LimAt ℓ`: the limit step (pulled back by the glued permutation: `q ≤ h^ξ` at all earlier cuts).

`fwd_of_steps` assembles `Fwd` from the steps: at a successor cut one step after the induction
hypothesis (composing on the left by `π_β`), at a limit cut a cofinal `ω`-sequence of earlier
cuts, the permutations glued (`relab_glue`) and the conditions intersected (`glb_cle`).
`Setting.lem_of_steps` is the induction on the length.
-/

namespace OCA

namespace Comp

open Classical

noncomputable section

/-! ## Nodes of cuts -/

theorem Datum.cut_nodes {α : WithTop Th} {p : Cond} (hp : p ∈ Cs α) (ξ : Th) {J : Set Node}
    (hJ : DownClosed J) : (Datum.cut J (p ξ)).nodes ⊆ J := by
  obtain ⟨-, -, hseq, -⟩ := entry_facts hp ξ
  intro n hn
  rcases hn with (hn | hn) | hn
  · exact hn.2
  · obtain ⟨y, ⟨t, ζ, hy⟩, hny⟩ := Set.mem_iUnion₂.1 hn
    by_cases ht : t ∈ J
    · simp only [Datum.cut, ite_eq_left ht] at hy
      exact hJ t ht (hseq t ζ y hy hny)
    · simp [Datum.cut, ht] at hy
  · obtain ⟨F, hF, hnF⟩ := Set.mem_iUnion₂.1 hn
    exact hF.2 hnF

/-- A cut of a condition by a downward closed set only uses nodes of the set. -/
theorem cut_nodes {α : WithTop Th} {p : Cond} (hp : p ∈ Cs α) {J : Set Node}
    (hJ : DownClosed J) : (Cond.cut p J).nodes ⊆ J := by
  intro n hn
  obtain ⟨ξ, hξ⟩ := Set.mem_iUnion.1 hn
  by_cases he : p ξ = Datum.empty
  · have : Cond.cut p J ξ = Datum.empty := by simp only [Cond.cut, ite_eq_left he]
    rw [this] at hξ
    simp [Datum.nodes, Datum.empty, Datum.codes] at hξ
  · have : Cond.cut p J ξ = Datum.cut J (p ξ) := by simp only [Cond.cut, ite_eq_right he]
    rw [this] at hξ
    exact Datum.cut_nodes hp ξ hJ hξ

namespace Setting

variable {𝒬 : Set QFam} (S : Setting 𝒬)

/-- `h^ℓ` only uses nodes of `J_ℓ`: permutations agreeing on `J_ℓ` move it alike. -/
theorem hc_nodes (ℓ : WithTop Th) : (S.hc ℓ).nodes ⊆ S.J ℓ := cut_nodes S.h_mem (S.J_down ℓ)

theorem hc_map_congr {ℓ : WithTop Th} {π σ : NodeEquiv} (h : AgreeOn π σ (S.J ℓ)) :
    (S.hc ℓ).map π = (S.hc ℓ).map σ :=
  Cond.map_congr (cut_small S.h_mem.1 _) fun n hn => h n (S.hc_nodes ℓ hn)

theorem hc_map_eq_self {ℓ : WithTop Th} {π : NodeEquiv} (h : Fixes π (S.J ℓ)) :
    (S.hc ℓ).map π = S.hc ℓ := by
  rw [S.hc_map_congr (σ := NodeEquiv.refl) h, Cond.map_refl]

/-! ## The statements -/

/-- Lemma 6.1 for the setting. -/
def Lem : Prop :=
  ∀ ℓ, S.IsCut ℓ → ∀ p, Cle S.α p (S.hc ℓ) →
    ∃ π : NodeEquiv, Relab π ∧ Fixes π (S.J ℓ) ∧ ∃ q, Cle S.α q p ∧ Cle S.α q (S.h.map π)

/-- The induction hypothesis on the length: Lemma 6.1 at the shorter lengths `γ ∈ M ∩ α`. -/
def Shorter : Prop :=
  ∀ γ : WithTop Th, ∀ hγ : S.IsCut γ, γ < S.α → (S.restrict γ hγ).Lem

/-- From any cut `ν ≤ ℓ` realized by `σ` fixing `I`, the cut `ℓ` is realized by a permutation
agreeing with `σ` on `J_ν` (formula (12)). -/
def Fwd (ℓ : WithTop Th) : Prop :=
  ∀ ν : WithTop Th, S.IsCut ν → ν ≤ ℓ → ∀ σ : NodeEquiv, Relab σ → Fixes σ S.I →
    ∀ q, Cle S.α q ((S.hc ν).map σ) →
      ∃ π : NodeEquiv, Relab π ∧ Fixes π S.I ∧ AgreeOn π σ (S.J ν) ∧
        ∃ r, Cle S.α r q ∧ Cle S.α r ((S.hc ℓ).map π)

/-- The step from the cut `β` to the cut `β + 1`, pulled back: below `h^β`, a permutation `ρ`
fixing `J_β`. -/
def StepAt (β : Th) : Prop :=
  ∀ q, Cle S.α q (S.hc β) → ∃ ρ : NodeEquiv, Relab ρ ∧ Fixes ρ (S.J β) ∧
    ∃ r, Cle S.α r q ∧ Cle S.α r ((S.hc (β.succ : WithTop Th)).map ρ)

/-- `ℓ` is a limit of cuts: no cut below `ℓ` is the largest. -/
def IsLimCut (ℓ : WithTop Th) : Prop :=
  ∀ ξ : WithTop Th, S.IsCut ξ → ξ < ℓ → ∃ ξ', S.IsCut ξ' ∧ ξ < ξ' ∧ ξ' < ℓ

/-- The limit step at the cut `ℓ`, pulled back: below every condition below all earlier `h^ξ`
there is one below `h^ℓ`. -/
def LimAt (ℓ : WithTop Th) : Prop :=
  ∀ q, (∀ ξ : WithTop Th, S.IsCut ξ → ξ < ℓ → Cle S.α q (S.hc ξ)) →
    ∃ r, Cle S.α r q ∧ Cle S.α r (S.hc ℓ)

/-! ## The forward induction -/

/-- One step of the forward induction along the cuts. -/
theorem fwd_of_steps (hstep : ∀ β : Th, S.IsCut β → (β : WithTop Th) < S.α → S.StepAt β)
    (hlim : ∀ ℓ, S.IsCut ℓ → S.IsLimCut ℓ → (∃ ξ, S.IsCut ξ ∧ ξ < ℓ) → S.LimAt ℓ)
    {ℓ : WithTop Th} (hℓ : S.IsCut ℓ) (IH : ∀ ℓ', S.IsCut ℓ' → ℓ' < ℓ → S.Fwd ℓ') :
    S.Fwd ℓ := by
  intro ν hν hνℓ σ hσ hσI q hq
  rcases eq_or_lt_of_le hνℓ with rfl | hlt
  · exact ⟨σ, hσ, hσI, fun _ _ => rfl, q, cle_refl hq.1, hq⟩
  by_cases hmax : ∃ β : WithTop Th, S.IsCut β ∧ ν ≤ β ∧ β < ℓ ∧
      ∀ ξ, S.IsCut ξ → ξ < ℓ → ξ ≤ β
  · -- successor cut
    obtain ⟨β, hβ, hνβ, hβℓ, hβmax⟩ := hmax
    obtain ⟨b, rfl⟩ : ∃ b : Th, (b : WithTop Th) = β := WithTop.ne_top_iff_exists.1 hβℓ.ne_top
    have hbα : (b : WithTop Th) < S.α := lt_of_lt_of_le hβℓ hℓ.1
    have hsc := S.succ_cut hβ hbα
    have hsucc : ℓ = (b.succ : WithTop Th) := by
      have hle : (b.succ : WithTop Th) ≤ ℓ := Th.succ_le_of_coe_lt hβℓ
      rcases eq_or_lt_of_le hle with h | h
      · exact h.symm
      · exact absurd (hβmax _ hsc h) (not_le.2 (Th.coe_lt_coe.2 (Th.lt_succ b)))
    obtain ⟨π₁, hπ₁, hπ₁I, hag₁, r₁, hr₁q, hr₁⟩ := IH b hβ hβℓ ν hν hνβ σ hσ hσI q hq
    have hq' : Cle S.α (r₁.map π₁.symm) (S.hc b) := by
      have := (relab_cle hπ₁.symm).2 hr₁
      rwa [Cond.map_symm_map] at this
    obtain ⟨ρ, hρ, hρJ, r', hr'q, hr'⟩ := hstep b hβ hbα _ hq'
    refine ⟨ρ.trans π₁, Relab.trans hρ hπ₁, fun n hn => ?_, fun n hn => ?_, r'.map π₁, ?_, ?_⟩
    · show π₁.toEquiv (ρ.toEquiv n) = n
      rw [hρJ n (S.I_subset_J _ hn), hπ₁I n hn]
    · show π₁.toEquiv (ρ.toEquiv n) = σ.toEquiv n
      rw [hρJ n (S.J_mono hνβ hn)]
      exact hag₁ n hn
    · have := (relab_cle hπ₁).2 hr'q
      rw [Cond.map_map_symm] at this
      exact cle_trans this hr₁q
    · rw [hsucc, ← Cond.map_map]
      exact (relab_cle hπ₁).2 hr'
  · -- limit cut
    push Not at hmax
    have hlimcut : S.IsLimCut ℓ := by
      intro ξ hξ hξℓ
      by_cases hνξ : ν ≤ ξ
      · obtain ⟨ξ', hξ', hξ'ℓ, hlt'⟩ := hmax ξ hξ hνξ hξℓ
        exact ⟨ξ', hξ', hlt', hξ'ℓ⟩
      · exact ⟨ν, hν, not_le.1 hνξ, hlt⟩
    let K : Set (WithTop Th) := {ξ | S.IsCut ξ ∧ ν ≤ ξ ∧ ξ < ℓ}
    have hK : K.Countable := S.cuts_countable.mono fun ξ hξ => hξ.1
    obtain ⟨k, hk⟩ := hK.exists_eq_range ⟨ν, hν, le_rfl, hlt⟩
    have hkK : ∀ j, k j ∈ K := fun j => by rw [hk]; exact ⟨j, rfl⟩
    -- a cofinal increasing sequence of cuts
    let nx : ℕ → WithTop Th → WithTop Th := fun j x =>
      if h : ∃ y, S.IsCut y ∧ y < ℓ ∧ max x (k j) < y then Classical.choose h else x
    let ξs : ℕ → WithTop Th := fun j => Nat.rec ν (fun j x => nx j x) j
    have hξs0 : ξs 0 = ν := rfl
    have hξss : ∀ j, ξs (j + 1) = nx j (ξs j) := fun _ => rfl
    have hξK : ∀ j, ξs j ∈ K ∧ (ξs j < ξs (j + 1) ∧ k j < ξs (j + 1)) := by
      intro j
      induction j with
      | zero =>
        have hm : max ν (k 0) ∈ K := by
          rcases le_total ν (k 0) with h | h
          · rw [max_eq_right h]; exact hkK 0
          · rw [max_eq_left h]; exact ⟨hν, le_rfl, hlt⟩
        obtain ⟨y, hy, hyℓ, hmy⟩ := hmax _ hm.1 hm.2.1 hm.2.2
        have hex : ∃ y, S.IsCut y ∧ y < ℓ ∧ max (ξs 0) (k 0) < y := ⟨y, hy, hyℓ, hmy⟩
        have hspec := Classical.choose_spec hex
        refine ⟨⟨hν, le_rfl, hlt⟩, ?_⟩
        rw [hξss, show nx 0 (ξs 0) = Classical.choose hex from dite_eq_left hex]
        exact ⟨lt_of_le_of_lt (le_max_left _ _) hspec.2.2,
          lt_of_le_of_lt (le_max_right _ _) hspec.2.2⟩
      | succ j ih =>
        have hj1 : ξs (j + 1) ∈ K := by
          have h0 : ∃ y, S.IsCut y ∧ y < ℓ ∧ max (ξs j) (k j) < y := by
            have hm : max (ξs j) (k j) ∈ K := by
              rcases le_total (ξs j) (k j) with h | h
              · rw [max_eq_right h]; exact hkK j
              · rw [max_eq_left h]; exact ih.1
            obtain ⟨y, hy, hyℓ, hmy⟩ := hmax _ hm.1 hm.2.1 hm.2.2
            exact ⟨y, hy, hyℓ, hmy⟩
          have hspec := Classical.choose_spec h0
          rw [hξss, show nx j (ξs j) = Classical.choose h0 from dite_eq_left h0]
          exact ⟨hspec.1, le_trans ih.1.2.1 (le_trans (le_max_left _ _) hspec.2.2.le), hspec.2.1⟩
        have hm : max (ξs (j + 1)) (k (j + 1)) ∈ K := by
          rcases le_total (ξs (j + 1)) (k (j + 1)) with h | h
          · rw [max_eq_right h]; exact hkK _
          · rw [max_eq_left h]; exact hj1
        obtain ⟨y, hy, hyℓ, hmy⟩ := hmax _ hm.1 hm.2.1 hm.2.2
        have hex : ∃ y, S.IsCut y ∧ y < ℓ ∧ max (ξs (j + 1)) (k (j + 1)) < y :=
          ⟨y, hy, hyℓ, hmy⟩
        have hspec := Classical.choose_spec hex
        refine ⟨hj1, ?_⟩
        rw [hξss (j + 1), show nx (j + 1) (ξs (j + 1)) = Classical.choose hex from dite_eq_left hex]
        exact ⟨lt_of_le_of_lt (le_max_left _ _) hspec.2.2,
          lt_of_le_of_lt (le_max_right _ _) hspec.2.2⟩
    have hξmono : Monotone ξs := monotone_nat_of_le_succ fun j => (hξK j).2.1.le
    -- the realizations along the sequence
    let P : ℕ → NodeEquiv × Cond → Prop := fun j x =>
      Relab x.1 ∧ Fixes x.1 S.I ∧ Cle S.α x.2 ((S.hc (ξs j)).map x.1)
    let nxt : ℕ → NodeEquiv × Cond → NodeEquiv × Cond := fun j x =>
      if h : ∃ y : NodeEquiv × Cond, P (j + 1) y ∧ AgreeOn y.1 x.1 (S.J (ξs j)) ∧
          Cle S.α y.2 x.2 then Classical.choose h else x
    let F : ℕ → NodeEquiv × Cond := fun j => Nat.rec (σ, q) (fun j x => nxt j x) j
    have hF0 : F 0 = (σ, q) := rfl
    have hFs : ∀ j, F (j + 1) = nxt j (F j) := fun _ => rfl
    have hFP : ∀ j, P j (F j) ∧ AgreeOn (F (j + 1)).1 (F j).1 (S.J (ξs j)) ∧
        Cle S.α (F (j + 1)).2 (F j).2 := by
      have hstepF : ∀ j, P j (F j) → P (j + 1) (F (j + 1)) ∧
          AgreeOn (F (j + 1)).1 (F j).1 (S.J (ξs j)) ∧ Cle S.α (F (j + 1)).2 (F j).2 := by
        intro j hj
        have hcut1 := (hξK (j + 1)).1
        obtain ⟨π', hπ', hπ'I, hag', r', hr'q, hr'⟩ := IH (ξs (j + 1)) hcut1.1 hcut1.2.2
          (ξs j) (hξK j).1.1 (hξK j).2.1.le (F j).1 hj.1 hj.2.1 (F j).2 hj.2.2
        have hex : ∃ y : NodeEquiv × Cond, P (j + 1) y ∧ AgreeOn y.1 (F j).1 (S.J (ξs j)) ∧
            Cle S.α y.2 (F j).2 := ⟨(π', r'), ⟨hπ', hπ'I, hr'⟩, hag', hr'q⟩
        rw [hFs, show nxt j (F j) = Classical.choose hex from dite_eq_left hex]
        exact Classical.choose_spec hex
      have hP : ∀ j, P j (F j) := by
        intro j
        induction j with
        | zero => exact ⟨hσ, hσI, hq⟩
        | succ j ih => exact (hstepF j ih).1
      exact fun j => ⟨hP j, (hstepF j (hP j)).2⟩
    have hagree : ∀ j m, j ≤ m → AgreeOn (F m).1 (F j).1 (S.I ∪ Dlt (ξs j)) := by
      intro j m hjm
      induction m, hjm using Nat.le_induction with
      | base => exact fun _ _ => rfl
      | succ m hjm ih =>
        exact ((hFP m).2.1.mono (S.J_mono (hξmono hjm))).trans ih
    obtain ⟨πω, hπω, hπωI, hπωag⟩ := relab_glue S.I_down ξs (fun j => (F j).1)
      (fun j => (hFP j).1.1) (fun j => (hFP j).1.2.1) hagree
    have hdesc : ∀ j, Cle S.α (F (j + 1)).2 (F j).2 := fun j => (hFP j).2.2
    obtain ⟨hωmem, hωle⟩ := glb_cle (f := fun j => (F j).2) hdesc
    set rω := Cond.glb fun j => (F j).2 with hrω
    have hpull : ∀ j, Cle S.α (rω.map πω.symm) (S.hc (ξs j)) := by
      intro j
      have h1 : Cle S.α rω ((S.hc (ξs j)).map πω) := by
        rw [S.hc_map_congr (hπωag j)]
        exact cle_trans (hωle j) (hFP j).1.2.2
      have := (relab_cle hπω.symm).2 h1
      rwa [Cond.map_symm_map] at this
    have hall : ∀ ξ : WithTop Th, S.IsCut ξ → ξ < ℓ → Cle S.α (rω.map πω.symm) (S.hc ξ) := by
      intro ξ hξ hξℓ
      by_cases hνξ : ν ≤ ξ
      · obtain ⟨j, hj⟩ : ξ ∈ Set.range k := by rw [← hk]; exact ⟨hξ, hνξ, hξℓ⟩
        have hj1 := (hξK j).2.2
        rw [← hj] at hξ ⊢
        exact cle_trans (hpull (j + 1)) (S.hc_le_of_le hj1.le)
      · exact cle_trans (hpull 0) (S.hc_le_of_le (le_of_lt (not_le.1 hνξ)))
    obtain ⟨r', hr'q, hr'⟩ := hlim ℓ hℓ hlimcut ⟨ν, hν, hlt⟩ _ hall
    refine ⟨πω, hπω, hπωI, ?_, r'.map πω, ?_, (relab_cle hπω).2 hr'⟩
    · have h0 := hπωag 0
      rw [hξs0] at h0
      exact h0
    · have := (relab_cle hπω).2 hr'q
      rw [Cond.map_map_symm] at this
      exact cle_trans this (cle_trans (hωle 0) (by rw [hF0]; exact cle_refl hq.1))

/-- `Fwd` at every cut, from the steps. -/
theorem fwd_all (hstep : ∀ β : Th, S.IsCut β → (β : WithTop Th) < S.α → S.StepAt β)
    (hlim : ∀ ℓ, S.IsCut ℓ → S.IsLimCut ℓ → (∃ ξ, S.IsCut ξ ∧ ξ < ℓ) → S.LimAt ℓ) :
    ∀ ℓ, S.IsCut ℓ → S.Fwd ℓ := by
  have hcoe : ∀ b : Th, S.IsCut b → S.Fwd b := by
    intro b
    induction b using WellFoundedLT.induction with
    | _ b IH =>
      intro hb
      refine S.fwd_of_steps hstep hlim hb fun ℓ' hℓ' hlt => ?_
      obtain ⟨c, rfl⟩ : ∃ c : Th, (c : WithTop Th) = ℓ' := WithTop.ne_top_iff_exists.1 hlt.ne_top
      exact IH c (Th.coe_lt_coe.1 hlt) hℓ'
  intro ℓ hℓ
  cases ℓ with
  | coe b => exact hcoe b hℓ
  | top =>
    refine S.fwd_of_steps hstep hlim hℓ fun ℓ' hℓ' hlt => ?_
    obtain ⟨c, rfl⟩ : ∃ c : Th, (c : WithTop Th) = ℓ' := WithTop.ne_top_iff_exists.1 hlt.ne_top
    exact hcoe c hℓ'

/-- Lemma 6.1 from `Fwd` at the last cut `α`. -/
theorem lem_of_fwd (h : S.Fwd S.α) : S.Lem := by
  intro ℓ hℓ p hp
  have hp' : Cle S.α p ((S.hc ℓ).map NodeEquiv.refl) := by rw [Cond.map_refl]; exact hp
  obtain ⟨π, hπ, -, hag, r, hrp, hr⟩ := h ℓ hℓ hℓ.1 NodeEquiv.refl Relab.refl (fixes_refl _) p hp'
  rw [S.hc_top] at hr
  exact ⟨π, hπ, fun n hn => hag n hn, r, hrp, hr⟩

end Setting

/-- **Lemma 6.1**, by induction on the length, from the successor steps and the limit steps
(both given the induction hypothesis `Shorter`). -/
theorem Setting.lem_of_steps {𝒬 : Set QFam}
    (hstep : ∀ S : Setting 𝒬, S.Shorter → ∀ β : Th, S.IsCut β → (β : WithTop Th) < S.α →
      S.StepAt β)
    (hlim : ∀ S : Setting 𝒬, S.Shorter → ∀ ℓ, S.IsCut ℓ → S.IsLimCut ℓ →
      (∃ ξ, S.IsCut ξ ∧ ξ < ℓ) → S.LimAt ℓ) (S : Setting 𝒬) : S.Lem := by
  have main : ∀ S : Setting 𝒬, S.Shorter → S.Lem := fun S hS =>
    S.lem_of_fwd (S.fwd_all (hstep S hS) (hlim S hS) S.α S.alpha_cut)
  have hcoe : ∀ a : Th, ∀ S : Setting 𝒬, S.α = a → S.Lem := by
    intro a
    induction a using WellFoundedLT.induction with
    | _ a IH =>
      intro S hSa
      refine main S fun γ hγ hγα => ?_
      rw [hSa] at hγα
      obtain ⟨c, rfl⟩ : ∃ c : Th, (c : WithTop Th) = γ := WithTop.ne_top_iff_exists.1 hγα.ne_top
      exact IH c (Th.coe_lt_coe.1 hγα) (S.restrict c hγ) rfl
  refine main S fun γ hγ hγα => ?_
  obtain ⟨c, rfl⟩ : ∃ c : Th, (c : WithTop Th) = γ := WithTop.ne_top_iff_exists.1 hγα.ne_top
  exact hcoe c (S.restrict c hγ) rfl

end

end Comp

end OCA
