import OCA.Sec5.Setting
import OCA.Construction.Perm.Shape
import OCA.Construction.Perm

/-!
# PROOF.md §5.1, §5.6: the induction proving Lemma 6

Lemma 6 is proved by induction on the length `α` of the environment.  For a fixed setting `S`
(with the conclusion known for the shorter environments `S.restrict γ`, `γ ∈ M ∩ α`) the
completion runs forward along the cuts of `M ∩ (α + 1)`:

* `Fwd ℓ`: from any cut `ν ≤ ℓ` already realized by a permutation `σ` fixing `I`, the cut `ℓ`
  is realized by a permutation that agrees with `σ` on `J_ν`;
* `StepAt β`: the step from the cut `β` to the cut `β + 1` (§5.2–§5.5, by the kind of the layer
  `β`);
* `LimAt ℓ`: the limit step (§5.6): if all earlier cuts are realized, so is `ℓ`.

`fwd_of_steps` assembles `Fwd` from the steps (successor cuts: one step after the induction
hypothesis; limit cuts: a cofinal `ω`-sequence of earlier cuts, the permutations glued and the
conditions intersected).
-/

namespace OCA

open Classical Cardinal

noncomputable section

namespace Sec5

/-! ## Interfaces of other files (to be replaced by their lemmas) -/

/-- (oca-g) Admissible permutations compose. -/
theorem relab_trans {π σ : NodeEquiv} (hπ : Relab π) (hσ : Relab σ) : Relab (π.trans σ) :=
  Relab.trans hπ hσ

/-- (oca-g) Admissible permutations act on every `C_α`. -/
theorem relab_mem {π : NodeEquiv} (hπ : Relab π) {α : WithTop Th} {p : Cond} :
    p.map π ∈ Cs α ↔ p ∈ Cs α :=
  PRelab.Cs_iff hπ le_top p

/-- (oca-g) Admissible permutations are automorphisms of every `C_α`. -/
theorem relab_cle {π : NodeEquiv} (hπ : Relab π) {α : WithTop Th} {p q : Cond} :
    Cle α (p.map π) (q.map π) ↔ Cle α p q :=
  PRelab.Cle_iff hπ le_top p q

/-- (oca-g) Gluing permutations along an increasing sequence of cuts (§5.6). -/
theorem relab_glue {I : Set Node} (hI : DownClosed I) (ξ : ℕ → WithTop Th) (hξ : Monotone ξ)
    (π : ℕ → NodeEquiv) (hπ : ∀ j, Relab (π j)) (hπI : ∀ j, Fixes (π j) I)
    (hag : ∀ j k, j ≤ k → AgreeOn (π k) (π j) (I ∪ Dlt (ξ j))) :
    ∃ π' : NodeEquiv, Relab π' ∧ Fixes π' I ∧ ∀ j, AgreeOn π' (π j) (I ∪ Dlt (ξ j)) :=
  _root_.OCA.relab_glue hI ξ hξ π hπ hπI hag

/-- (oca-g) Admissible permutations transport "`p ⊩ (1_S ⊩ y ∈ X_t)`". -/
theorem relab_forcedOne_inXt {π : NodeEquiv} (hπ : Relab π) {γ : Th} {c : Cond} {t : Node}
    (ht : t ∈ Dlt ⊤) {y : PCode}
    (h : c ∈ forcedOne (Layers.Hs γ) γ (inXtRO (Layers.Hs γ) γ t (codeBits y))) :
    c.map π ∈ forcedOne (Layers.Hs γ) γ
      (inXtRO (Layers.Hs γ) γ (π.toEquiv t) (codeBits (y.map π))) :=
  PRelab.forcedOne_inXt_map hπ le_top (agree_Hs γ) ht h

/-! ## Realization -/

theorem Real.mono {α : WithTop Th} {q q' u : Cond} (h : Real α q u) (hq : Cle α q' q) :
    Real α q' u := fun q'' hq'' => h q'' (cle_trans hq'' hq)

theorem real_of_cle {α : WithTop Th} {q u : Cond} (h : Cle α q u) : Real α q u :=
  fun q' hq' => ⟨q', cle_refl hq'.1, cle_trans hq' h⟩

theorem Real.weaken {α : WithTop Th} {q u u' : Cond} (h : Real α q u) (hu : Cle α u u') :
    Real α q u' := fun q' hq' => by
  obtain ⟨r, hr, hru⟩ := h q' hq'
  exact ⟨r, hr, cle_trans hru hu⟩

theorem Real.exists {α : WithTop Th} {q u : Cond} (h : Real α q u) (hq : q ∈ Cs α) :
    ∃ r, Cle α r q ∧ Cle α r u := h q (cle_refl hq)

theorem real_of_dense {α : WithTop Th} {q u : Cond}
    (h : ∀ q', Cle α q' q → ∃ q'', Cle α q'' q' ∧ Real α q'' u) : Real α q u := fun q' hq' => by
  obtain ⟨q'', hq'', hr⟩ := h q' hq'
  obtain ⟨r, hr1, hr2⟩ := hr.exists hq''.1
  exact ⟨r, cle_trans hr1 hq'', hr2⟩

theorem Fixes.mono {π : NodeEquiv} {J K : Set Node} (h : Fixes π K) (hJK : J ⊆ K) : Fixes π J :=
  fun n hn => h n (hJK hn)

theorem AgreeOn.mono {π σ : NodeEquiv} {J K : Set Node} (h : AgreeOn π σ K) (hJK : J ⊆ K) :
    AgreeOn π σ J := fun n hn => h n (hJK hn)

theorem AgreeOn.trans {π σ τ : NodeEquiv} {J : Set Node} (h1 : AgreeOn π σ J)
    (h2 : AgreeOn σ τ J) : AgreeOn π τ J := fun n hn => (h1 n hn).trans (h2 n hn)

theorem AgreeOn.symm {π σ : NodeEquiv} {J : Set Node} (h : AgreeOn π σ J) : AgreeOn σ π J :=
  fun n hn => (h n hn).symm

namespace Setting

variable {𝒬 : Set QFam} (S : Setting 𝒬)

/-! ## Cuts -/

theorem J_mono {ν ℓ : WithTop Th} (h : ν ≤ ℓ) : S.J ν ⊆ S.J ℓ :=
  Set.union_subset_union_right _ (Dlt_mono h)

theorem I_subset_J (ℓ : WithTop Th) : S.I ⊆ S.J ℓ := Set.subset_union_left

theorem J_down (ℓ : WithTop Th) : DownClosed (S.J ℓ) := DownClosed.union S.I_down (Dlt_downClosed ℓ)

theorem cut_lay_mem {ℓ : WithTop Th} (h : S.IsCut ℓ) : Obj.lay ℓ ∈ S.M.carrier := h.2

/-- The successor of a cut below `α` is a cut. -/
theorem succ_cut {b : Th} (hb : S.IsCut b) (hbα : (b : WithTop Th) < S.α) :
    S.IsCut (b.succ : WithTop Th) := by
  refine ⟨Th.succ_le_of_coe_lt hbα, ?_⟩
  refine S.M.mem_of_sk (f := skLay) (mem_allSk_basic (by simp [basicSk])) (xs := [Obj.lay b])
    (S.M.mem1 hb.2) (skLay_countable _) (Or.inl ⟨b, rfl, rfl⟩)

theorem cuts_countable : {ξ : WithTop Th | S.IsCut ξ}.Countable :=
  (S.M.countable.preimage fun _ _ h => Obj.lay.inj h).mono fun _ hξ => hξ.2

/-- `h^ℓ` only uses nodes of `J_ℓ`: permutations agreeing on `J_ℓ` move it alike. -/
theorem hc_map_congr {ℓ : WithTop Th} {π σ : NodeEquiv} (h : AgreeOn π σ (S.J ℓ)) :
    (S.hc ℓ).map π = (S.hc ℓ).map σ :=
  Cond.map_congr (cut_small S.h_mem.1 _) fun n hn => h n (cut_nodes S.h_mem (S.J_down ℓ) hn)

theorem hc_map_eq_self {ℓ : WithTop Th} {π : NodeEquiv} (h : Fixes π (S.J ℓ)) :
    (S.hc ℓ).map π = S.hc ℓ := by
  rw [S.hc_map_congr (σ := NodeEquiv.refl) h, Cond.map_refl]

/-- `h^ℓ ≤ h^ν` for cuts `ν ≤ ℓ`, once both are conditions. -/
theorem hc_le_of_le {ν ℓ : WithTop Th} (hν : S.hc ν ∈ Cs S.α) (hℓ : S.hc ℓ ∈ Cs S.α)
    (hνℓ : ν ≤ ℓ) : Cle S.α (S.hc ℓ) (S.hc ν) := by
  refine ⟨hℓ, hν, Relation.ReflTransGen.single ?_⟩
  intro ξ hξ
  have hJ : S.J ν ⊆ S.J ℓ := S.J_mono hνℓ
  have hr : (S.hc ℓ).restrict ξ ∈ Cset (Layers.Hs ξ) ξ := Layers.restrict_mem hℓ hξ
  have hlegν := hν.2.2 ξ hξ
  show (S.hc ℓ).restrict ξ ∈ (spec ξ).le (Cond.cut S.h (S.J ℓ) ξ) (Cond.cut S.h (S.J ν) ξ)
  by_cases he : S.h ξ = LDatum.empty
  · have h1 : Cond.cut S.h (S.J ℓ) ξ = LDatum.empty := by simp only [Cond.cut, if_pos he]
    have h2 : Cond.cut S.h (S.J ν) ξ = LDatum.empty := by simp only [Cond.cut, if_pos he]
    rw [h1, h2]
    have hl : (S.hc ℓ).restrict ξ ∈ (spec ξ).legal (S.hc ℓ ξ) := hℓ.2.2 ξ hξ
    have h1' : S.hc ℓ ξ = LDatum.empty := h1
    rw [h1'] at hl
    exact Layers.le_refl_of_legal hr hl
  · have h1 : Cond.cut S.h (S.J ℓ) ξ = ⟨(S.h ξ).t.cut (S.J ℓ), (S.h ξ).r.cut (S.J ℓ)⟩ := by
      simp only [Cond.cut, if_neg he]
    have h2 : Cond.cut S.h (S.J ν) ξ = ⟨(S.h ξ).t.cut (S.J ν), (S.h ξ).r.cut (S.J ν)⟩ := by
      simp only [Cond.cut, if_neg he]
    rw [h1, h2, Layers.spec_le]
    have hf := datum_facts S.h_mem hξ
    split_ifs with hT hR
    · have hside : ∀ s ∈ ((S.h ξ).t.cut (S.J ν)).side, s.d.Nonempty := fun s hs =>
        ((Layers.tLegalFacts hT (S.h_mem.2.2 ξ hξ)).side s hs.1).1
      have hnew : ∀ t ζ, ((S.h ξ).t.cut (S.J ν)).height ≤ ζ →
          ζ < ((S.h ξ).t.cut (S.J ℓ)).height → ((S.h ξ).t.cut (S.J ℓ)).stem t ζ = none :=
        fun _ _ h1 h2 => absurd h2 (not_lt.2 h1)
      refine ⟨hr, ?_, ?_, ?_, ?_, Layers.tRules_of_noNew hside hnew _⟩
      · exact Set.inter_subset_inter_right _ hJ
      · exact le_rfl
      · intro t ht ζ _
        show (if t ∈ S.J ℓ then (S.h ξ).t.stem t ζ else none) =
          (if t ∈ S.J ν then (S.h ξ).t.stem t ζ else none)
        rw [if_pos ht.2, if_pos (hJ ht.2)]
      · intro s hs
        exact ⟨hs.1, fun i => hJ (hs.2.1 i), hs.2.2.trans hJ⟩
    · refine ⟨hr, ?_, ?_, ?_, ?_⟩
      · exact Set.inter_subset_inter_right _ hJ
      · exact le_rfl
      · intro r hr' ζ _
        show (if r ∈ S.J ℓ then (S.h ξ).r.str r ζ else false) =
          (if r ∈ S.J ν then (S.h ξ).r.str r ζ else false)
        rw [if_pos hr'.2, if_pos (hJ hr'.2)]
      · intro r _ r' _ _ ζ h1 h2
        exact absurd h2 (not_lt.2 h1)
    · exact hr

/-! ## The induction -/

/-- From any cut `ν ≤ ℓ` realized by `σ` fixing `I`, the cut `ℓ` is realized by a permutation
agreeing with `σ` on `J_ν`. -/
def Fwd (ℓ : WithTop Th) : Prop :=
  ∀ ν : WithTop Th, S.IsCut ν → ν ≤ ℓ → ∀ σ : NodeEquiv, Relab σ → Fixes σ S.I →
    ∀ q, Cle S.α q ((S.hc ν).map σ) →
      ∃ π : NodeEquiv, Relab π ∧ Fixes π S.I ∧ AgreeOn π σ (S.J ν) ∧
        ∃ r, Cle S.α r q ∧ Cle S.α r ((S.hc ℓ).map π)

/-- The step from the cut `β` to the cut `β + 1`. -/
def StepAt (β : Th) : Prop :=
  ∀ q, Cle S.α q (S.hc β) → ∃ ρ : NodeEquiv, Relab ρ ∧ Fixes ρ (S.J β) ∧
    ∃ r, Cle S.α r q ∧ Cle S.α r ((S.hc (β.succ : WithTop Th)).map ρ)

/-- `ℓ` is a limit of cuts: no cut below `ℓ` is the largest. -/
def IsLimCut (ℓ : WithTop Th) : Prop :=
  ∀ ξ : WithTop Th, S.IsCut ξ → ξ < ℓ → ∃ ξ', S.IsCut ξ' ∧ ξ < ξ' ∧ ξ' < ℓ

/-- The limit step at the cut `ℓ`: if all earlier cuts are realized, so is `ℓ`. -/
def LimAt (ℓ : WithTop Th) : Prop :=
  ∀ q, (∀ ξ : WithTop Th, S.IsCut ξ → ξ < ℓ → Cle S.α q (S.hc ξ)) → Real S.α q (S.hc ℓ)

/-- The induction hypothesis on the length: Lemma 6 for the shorter environments. -/
def Shorter : Prop :=
  ∀ γ : WithTop Th, ∀ hγ : S.IsCut γ, γ < S.α →
    (∀ ℓ, (S.restrict γ hγ).IsCut ℓ → (S.restrict γ hγ).hc ℓ ∈ Cs γ) ∧ (S.restrict γ hγ).Fwd γ

/-- One step of the forward induction along the cuts. -/
theorem fwd_of_steps (hcond : ∀ ℓ, S.IsCut ℓ → S.hc ℓ ∈ Cs S.α)
    (hstep : ∀ β : Th, S.IsCut β → (β : WithTop Th) < S.α → S.StepAt β)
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
    refine ⟨ρ.trans π₁, relab_trans hρ hπ₁, fun n hn => ?_, fun n hn => ?_, r'.map π₁, ?_, ?_⟩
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
        rw [hξss, show nx 0 (ξs 0) = Classical.choose hex from dif_pos hex]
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
          rw [hξss, show nx j (ξs j) = Classical.choose h0 from dif_pos h0]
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
        rw [hξss (j + 1), show nx (j + 1) (ξs (j + 1)) = Classical.choose hex from dif_pos hex]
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
        rw [hFs, show nxt j (F j) = Classical.choose hex from dif_pos hex]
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
    obtain ⟨πω, hπω, hπωI, hπωag⟩ := relab_glue S.I_down ξs hξmono (fun j => (F j).1)
      (fun j => (hFP j).1.1) (fun j => (hFP j).1.2.1) hagree
    have hdesc : ∀ j, Cle S.α (F (j + 1)).2 (F j).2 := fun j => (hFP j).2.2
    obtain ⟨hωmem, hωle⟩ := seqInf_cle (fun j => (hFP j).1.2.2.1) hdesc
    set rω := Cond.seqInf fun j => (F j).2 with hrω
    have hqle : ∀ j m, j ≤ m → Cle S.α (F m).2 (F j).2 := by
      intro j m hjm
      induction m, hjm using Nat.le_induction with
      | base => exact cle_refl (hFP j).1.2.2.1
      | succ m hjm ih => exact cle_trans (hdesc m) ih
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
        have hc1 := (hξK (j + 1)).1
        exact cle_trans (hpull (j + 1))
          (S.hc_le_of_le (hcond _ hξ) (hcond _ hc1.1) hj1.le)
      · exact cle_trans (hpull 0)
          (S.hc_le_of_le (hcond _ hξ) (hcond _ hν) (le_of_lt (not_le.1 hνξ)))
    obtain ⟨r', hr'q, hr'⟩ := (hlim ℓ hℓ hlimcut ⟨ν, hν, hlt⟩ _ hall).exists (hall ν hν hlt).1
    refine ⟨πω, hπω, hπωI, ?_, r'.map πω, ?_, (relab_cle hπω).2 hr'⟩
    · have h0 := hπωag 0
      rw [hξs0] at h0
      exact h0
    · have := (relab_cle hπω).2 hr'q
      rw [Cond.map_map_symm] at this
      exact cle_trans this (cle_trans (hωle 0) (by rw [hF0]; exact cle_refl hq.1))

/-- `Fwd` at every cut, from the steps. -/
theorem fwd_all (hcond : ∀ ℓ, S.IsCut ℓ → S.hc ℓ ∈ Cs S.α)
    (hstep : ∀ β : Th, S.IsCut β → (β : WithTop Th) < S.α → S.StepAt β)
    (hlim : ∀ ℓ, S.IsCut ℓ → S.IsLimCut ℓ → (∃ ξ, S.IsCut ξ ∧ ξ < ℓ) → S.LimAt ℓ) :
    ∀ ℓ, S.IsCut ℓ → S.Fwd ℓ := by
  have hcoe : ∀ b : Th, S.IsCut b → S.Fwd b := by
    intro b
    induction b using WellFoundedLT.induction with
    | _ b IH =>
      intro hb
      refine S.fwd_of_steps hcond hstep hlim hb fun ℓ' hℓ' hlt => ?_
      obtain ⟨c, rfl⟩ : ∃ c : Th, (c : WithTop Th) = ℓ' := WithTop.ne_top_iff_exists.1 hlt.ne_top
      exact IH c (Th.coe_lt_coe.1 hlt) hℓ'
  intro ℓ hℓ
  cases ℓ with
  | coe b => exact hcoe b hℓ
  | top =>
    refine S.fwd_of_steps hcond hstep hlim hℓ fun ℓ' hℓ' hlt => ?_
    obtain ⟨c, rfl⟩ : ∃ c : Th, (c : WithTop Th) = ℓ' := WithTop.ne_top_iff_exists.1 hlt.ne_top
    exact hcoe c hℓ'

end Setting

end Sec5

end

end OCA
