import OCA.Sec5.Lemma6
import OCA.Sec6.Mix
import OCA.Sec6.Perm

/-!
# PROOF.md §6: the completion along the cuts keeping (15)

The proof of Lemma 7 runs the completion of Lemma 6 along the cuts of `M ∩ (α + 1)` and keeps
the assertion (15): with the current permutation `σ` (fixing `I`),

  `σ h ∈ H_α` and `1_{S_α} ⊩ x ∉ σF` for every unary color code `F ∈ M` supported by `J_ℓ`,

where `x` is a fixed point code supported by `I`.  Here

* `Avoid ℓ σ q`: the second half of (15) below `q`;
* `Inv ℓ σ q`: (15) below `q` (`σ` admissible, fixing `I`, `q ≤ σ h`);
* `Succ15At β`, `Lim15At ℓ`: the steps of §6 (pulled back, i.e. for the identity permutation);
* `fwd15_all`: from the steps, (15) is carried from any cut to any later cut, the new
  permutation agreeing with the old one on the old `J`.

The assembly mirrors `OCA.Sec5.Setting.fwd_of_steps` (successor cuts: one step after the induction
hypothesis; limit cuts: a cofinal `ω`-sequence of earlier cuts, the permutations glued, the
conditions intersected, the limit cut realized by §5.6 and completed by Lemma 6).
-/

namespace OCA

open Classical

noncomputable section

namespace Sec6

open Sec5

/-- Unary color codes with countable data and finite words. -/
def Unary (F : CCode) : Prop := (∃ i, F.dim = {i}) ∧ F.Ctbl ∧ ∀ w ∈ F.words, w.Fin

/-- `q ⊩_{C_γ} (1_{S_γ} ⊩ y ∉ F)`. -/
def AvoidC (γ : Th) (y : PCode) (q : Cond) (F : CCode) : Prop :=
  q ∈ forcedOne spec γ (memF wordAtom F (fun _ => codeBits y)).valᶜ

/-- `AvoidC` is invariant under admissible permutations (the action of PROOF.md §3「置换」 on
`C_γ * S_γ`). -/
def AvoidInvar (γ : Th) : Prop :=
  ∀ π : NodeEquiv, Relab π → ∀ (y : PCode) (q : Cond) (F : CCode),
    AvoidC γ y q F → AvoidC γ (y.map π) (q.map π) (F.map π)

theorem avoidInvar (γ : Th) : AvoidInvar γ :=
  fun _ hπ y q F h => forcedOne_memF_compl_map hπ y q F h

/-- Removing the entries with never-legal words does not change `AvoidC`. -/
theorem avoidC_cleanR {γ : Th} {y : PCode} {q : Cond} {F : CCode} :
    AvoidC γ y q (cleanR F) ↔ AvoidC γ y q F := by
  unfold AvoidC
  rw [val_memF_cleanR]

theorem AvoidC.mono {γ : Th} {y : PCode} {q q' : Cond} {F : CCode} (h : AvoidC γ y q F)
    (hq : Cle γ q' q) : AvoidC γ y q' F := by
  obtain ⟨hq', hq0, hle⟩ := hq
  exact Layers.forcedOne_mono hq' hq0 hle h

theorem fixes_symm {π : NodeEquiv} {J : Set Node} (h : Fixes π J) : Fixes π.symm J := by
  intro n hn
  show π.toEquiv.symm n = n
  rw [Equiv.symm_apply_eq]
  exact (h n hn).symm

theorem pcode_map_eq_self {π : NodeEquiv} {J : Set Node} (h : Fixes π J) {y : PCode}
    (hy : y.nodes ⊆ J) : y.map π = y := by
  rw [PCode.map_congr π NodeEquiv.refl (fun n hn => h n (hy hn)), PCode.map_refl]

theorem ccode_map_eq_self {π : NodeEquiv} {J : Set Node} (h : Fixes π J) {F : CCode}
    (hF : F.nodes ⊆ J) : F.map π = F := by
  rw [CCode.map_congr π NodeEquiv.refl (fun n hn => h n (hF hn)), CCode.map_refl]

theorem refl_trans (π : NodeEquiv) : NodeEquiv.refl.trans π = π :=
  NodeEquiv.ext' (fun _ => rfl) (fun _ => rfl)

theorem trans_refl (π : NodeEquiv) : π.trans NodeEquiv.refl = π :=
  NodeEquiv.ext' (fun _ => rfl) (fun _ => rfl)

namespace Setting

variable {𝒬 : Set QFam} (S : Sec5.Setting 𝒬) (γ : Th) (x : PCode)

/-- The second half of (15) at the cut `ℓ` for the permutation `σ`, below `q`.  Entries of `F`
with never-legal words are removed (`cleanR`): they are never read, and their nodes (possibly
parent nodes) play no role. -/
def Avoid (ℓ : WithTop Th) (σ : NodeEquiv) (q : Cond) : Prop :=
  ∀ F ∈ S.M.codes, Unary F → (cleanR F).nodes ⊆ S.J ℓ → AvoidC γ x q ((cleanR F).map σ)

/-- (15) at the cut `ℓ` for the permutation `σ`, below `q`. -/
structure Inv (ℓ : WithTop Th) (σ : NodeEquiv) (q : Cond) : Prop where
  relab : Relab σ
  fixI : Fixes σ S.I
  le : Cle S.α q (S.h.map σ)
  avoid : Avoid S γ x ℓ σ q

/-- (15) is carried from any cut `ν ≤ ℓ` to `ℓ`, keeping the action on `J_ν`. -/
def Fwd15 (ℓ : WithTop Th) : Prop :=
  ∀ ν : WithTop Th, S.IsCut ν → ν ≤ ℓ → ∀ σ q, Inv S γ x ν σ q →
    ∃ π r, Inv S γ x ℓ π r ∧ Cle S.α r q ∧ Sec5.AgreeOn π σ (S.J ν)

/-- The step of §6 from the cut `β` to `β + 1` (pulled back: `h ∈ H_α`). -/
def Succ15At (β : Th) : Prop :=
  ∀ q, Cle S.α q S.h → Avoid S γ x β NodeEquiv.refl q →
    ∃ ρ : NodeEquiv, Relab ρ ∧ Fixes ρ (S.J β) ∧ ∃ r, Cle S.α r q ∧ Cle S.α r (S.h.map ρ) ∧
      Avoid S γ x (β.succ : WithTop Th) ρ r

/-- The limit step of §6 at the cut `ℓ` (pulled back: `h ∈ H_α`). -/
def Lim15At (ℓ : WithTop Th) : Prop :=
  (∃ ξ, S.IsCut ξ ∧ ξ < ℓ) →
  ∀ q, Cle S.α q S.h → (∀ ξ, S.IsCut ξ → ξ < ℓ → Avoid S γ x ξ NodeEquiv.refl q) →
    Avoid S γ x ℓ NodeEquiv.refl q

variable {S γ x}

theorem Avoid.mono_cut {ν ℓ : WithTop Th} {σ : NodeEquiv} {q : Cond} (h : Avoid S γ x ℓ σ q)
    (hνℓ : ν ≤ ℓ) : Avoid S γ x ν σ q :=
  fun F hF hu hJ => h F hF hu (hJ.trans (S.J_mono hνℓ))

theorem Avoid.mono {ℓ : WithTop Th} {σ : NodeEquiv} {q q' : Cond} (h : Avoid S γ x ℓ σ q)
    (hα : S.α = γ) (hq : Cle S.α q' q) : Avoid S γ x ℓ σ q' :=
  fun F hF hu hJ => (h F hF hu hJ).mono (hα ▸ hq)

theorem Avoid.congr {ℓ : WithTop Th} {π σ : NodeEquiv} {q : Cond} (h : Avoid S γ x ℓ σ q)
    (hag : Sec5.AgreeOn π σ (S.J ℓ)) : Avoid S γ x ℓ π q := by
  intro F hF hu hJ
  rw [CCode.map_congr π σ fun n hn => hag n (hJ hn)]
  exact h F hF hu hJ

/-- Transport of `Avoid` along an admissible permutation fixing `I`. -/
theorem Avoid.map (hinv : AvoidInvar γ) (hxI : x.nodes ⊆ S.I) {ℓ : WithTop Th} {σ π : NodeEquiv}
    {q : Cond} (h : Avoid S γ x ℓ σ q) (hπ : Relab π) (hπI : Fixes π S.I) :
    Avoid S γ x ℓ (σ.trans π) (q.map π) := by
  intro F hF hu hJ
  have := hinv π hπ x q ((cleanR F).map σ) (h F hF hu hJ)
  rwa [pcode_map_eq_self hπI hxI, CCode.map_map] at this

/-- Pulling back (15) along its permutation. -/
theorem Inv.pull (hinv : AvoidInvar γ) (hxI : x.nodes ⊆ S.I) {ℓ : WithTop Th} {σ : NodeEquiv}
    {q : Cond} (h : Inv S γ x ℓ σ q) :
    Cle S.α (q.map σ.symm) S.h ∧ Avoid S γ x ℓ NodeEquiv.refl (q.map σ.symm) := by
  refine ⟨?_, ?_⟩
  · have := (relab_cle h.relab.symm).2 h.le
    rwa [Cond.map_symm_map] at this
  · have := h.avoid.map hinv hxI h.relab.symm (fixes_symm h.fixI)
    rwa [NodeEquiv.trans_symm] at this

/-- Pushing forward a pulled-back (15). -/
theorem Inv.push (hinv : AvoidInvar γ) (hxI : x.nodes ⊆ S.I) {ℓ : WithTop Th} {ρ π : NodeEquiv}
    {r : Cond} (hρ : Relab ρ) (hρI : Fixes ρ S.I) (hr : Cle S.α r (S.h.map ρ))
    (hav : Avoid S γ x ℓ ρ r) (hπ : Relab π) (hπI : Fixes π S.I) :
    Inv S γ x ℓ (ρ.trans π) (r.map π) := by
  refine ⟨relab_trans hρ hπ, fun n hn => ?_, ?_, hav.map hinv hxI hπ hπI⟩
  · show π.toEquiv (ρ.toEquiv n) = n
    rw [hρI n hn, hπI n hn]
  · rw [← Cond.map_map]
    exact (relab_cle hπ).2 hr

/-- Lemma 6 holds for the shorter environments (from `OCA.Sec5.Setting.main`). -/
theorem shorter (S : Sec5.Setting 𝒬) : S.Shorter := fun c hc _ =>
  ⟨(S.restrict c hc).main.1, (S.restrict c hc).main.2 c ⟨le_rfl, hc.2⟩⟩

/-! ## The assembly -/

/-- One step of the forward induction along the cuts, keeping (15). -/
theorem fwd15_of_steps (hα : S.α = γ) (hinv : AvoidInvar γ) (hxI : x.nodes ⊆ S.I)
    (hsucc : ∀ β : Th, S.IsCut β → (β : WithTop Th) < S.α → Succ15At S γ x β)
    (hlim : ∀ ℓ, S.IsCut ℓ → S.IsLimCut ℓ → Lim15At S γ x ℓ)
    {ℓ : WithTop Th} (hℓ : S.IsCut ℓ) (IH : ∀ ℓ', S.IsCut ℓ' → ℓ' < ℓ → Fwd15 S γ x ℓ') :
    Fwd15 S γ x ℓ := by
  have hcond : ∀ ℓ, S.IsCut ℓ → S.hc ℓ ∈ Cs S.α := S.main.1
  intro ν hν hνℓ σ q hq
  rcases eq_or_lt_of_le hνℓ with rfl | hlt
  · exact ⟨σ, q, hq, CLe.refl hq.le.1, fun _ _ => rfl⟩
  by_cases hmax : ∃ β : WithTop Th, S.IsCut β ∧ ν ≤ β ∧ β < ℓ ∧
      ∀ ξ, S.IsCut ξ → ξ < ℓ → ξ ≤ β
  · -- successor cut
    obtain ⟨β, hβ, hνβ, hβℓ, hβmax⟩ := hmax
    obtain ⟨b, rfl⟩ : ∃ b : Th, (b : WithTop Th) = β := WithTop.ne_top_iff_exists.1 hβℓ.ne_top
    have hbα : (b : WithTop Th) < S.α := lt_of_lt_of_le hβℓ hℓ.1
    have hsc := S.succ_cut hβ hbα
    have hsucc' : ℓ = (b.succ : WithTop Th) := by
      have hle : (b.succ : WithTop Th) ≤ ℓ := Th.succ_le_of_coe_lt hβℓ
      rcases eq_or_lt_of_le hle with h | h
      · exact h.symm
      · exact absurd (hβmax _ hsc h) (not_le.2 (Th.coe_lt_coe.2 (Th.lt_succ b)))
    obtain ⟨π₁, r₁, hr₁, hr₁q, hag₁⟩ := IH b hβ hβℓ ν hν hνβ σ q hq
    obtain ⟨hq'h, hq'av⟩ := hr₁.pull hinv hxI
    obtain ⟨ρ, hρ, hρJ, r, hrq', hrh, hrav⟩ := hsucc b hβ hbα _ hq'h hq'av
    have hρI : Fixes ρ S.I := hρJ.mono (S.I_subset_J _)
    refine ⟨ρ.trans π₁, r.map π₁, ?_, ?_, fun n hn => ?_⟩
    · rw [hsucc']
      exact Inv.push hinv hxI hρ hρI hrh hrav hr₁.relab hr₁.fixI
    · have := (relab_cle hr₁.relab).2 hrq'
      rw [Cond.map_map_symm] at this
      exact CLe.trans this hr₁q
    · show π₁.toEquiv (ρ.toEquiv n) = σ.toEquiv n
      rw [hρJ n (S.J_mono hνβ hn)]
      exact hag₁ n hn
  · -- limit cut
    push Not at hmax
    have hlimcut : S.IsLimCut ℓ := by
      intro ξ hξ hξℓ
      by_cases hνξ : ν ≤ ξ
      · obtain ⟨ξ', hξ', hξ'ℓ, hlt'⟩ := hmax ξ hξ hνξ hξℓ
        exact ⟨ξ', hξ', hlt', hξ'ℓ⟩
      · exact ⟨ν, hν, lt_of_not_ge hνξ, hlt⟩
    let K : Set (WithTop Th) := {ξ | S.IsCut ξ ∧ ν ≤ ξ ∧ ξ < ℓ}
    have hK : K.Countable := S.cuts_countable.mono fun ξ hξ => hξ.1
    obtain ⟨k, hk⟩ := hK.exists_eq_range ⟨ν, hν, le_rfl, hlt⟩
    have hkK : ∀ j, k j ∈ K := fun j => by rw [hk]; exact ⟨j, rfl⟩
    -- a cofinal increasing sequence of cuts
    have hnext : ∀ y ∈ K, ∀ j, ∃ y', y' ∈ K ∧ y < y' ∧ k j < y' := by
      intro y hy j
      have hm : max y (k j) ∈ K := by
        rcases le_total y (k j) with h | h
        · rw [max_eq_right h]; exact hkK j
        · rw [max_eq_left h]; exact hy
      obtain ⟨y', hy', hy'ℓ, hmy⟩ := hmax _ hm.1 hm.2.1 hm.2.2
      exact ⟨y', ⟨hy', le_trans hm.2.1 hmy.le, hy'ℓ⟩, lt_of_le_of_lt (le_max_left _ _) hmy,
        lt_of_le_of_lt (le_max_right _ _) hmy⟩
    let nx : ℕ → WithTop Th → WithTop Th := fun j y =>
      if h : ∃ y', y' ∈ K ∧ y < y' ∧ k j < y' then Classical.choose h else y
    let ξs : ℕ → WithTop Th := fun j => Nat.rec ν (fun j y => nx j y) j
    have hξs0 : ξs 0 = ν := rfl
    have hξss : ∀ j, ξs (j + 1) = nx j (ξs j) := fun _ => rfl
    have hξK : ∀ j, ξs j ∈ K ∧ ξs j < ξs (j + 1) ∧ k j < ξs (j + 1) := by
      intro j
      induction j with
      | zero =>
        have hex := hnext ν ⟨hν, le_rfl, hlt⟩ 0
        have hspec := Classical.choose_spec hex
        refine ⟨⟨hν, le_rfl, hlt⟩, ?_⟩
        rw [hξss, show nx 0 (ξs 0) = Classical.choose hex from dite_eq_left hex]
        exact ⟨hspec.2.1, hspec.2.2⟩
      | succ j ih =>
        have hj1 : ξs (j + 1) ∈ K := by
          have hex := hnext (ξs j) ih.1 j
          rw [hξss, show nx j (ξs j) = Classical.choose hex from dite_eq_left hex]
          exact (Classical.choose_spec hex).1
        have hex := hnext (ξs (j + 1)) hj1 (j + 1)
        have hspec := Classical.choose_spec hex
        refine ⟨hj1, ?_⟩
        rw [hξss (j + 1), show nx (j + 1) (ξs (j + 1)) = Classical.choose hex from dite_eq_left hex]
        exact ⟨hspec.2.1, hspec.2.2⟩
    have hξmono : Monotone ξs := monotone_nat_of_le_succ fun j => (hξK j).2.1.le
    -- (15) along the sequence
    let P : ℕ → NodeEquiv × Cond → Prop := fun j y => Inv S γ x (ξs j) y.1 y.2
    let nxt : ℕ → NodeEquiv × Cond → NodeEquiv × Cond := fun j y =>
      if h : ∃ z : NodeEquiv × Cond, P (j + 1) z ∧ Sec5.AgreeOn z.1 y.1 (S.J (ξs j)) ∧
          Cle S.α z.2 y.2 then Classical.choose h else y
    let Fs : ℕ → NodeEquiv × Cond := fun j => Nat.rec (σ, q) (fun j y => nxt j y) j
    have hF0 : Fs 0 = (σ, q) := rfl
    have hFs : ∀ j, Fs (j + 1) = nxt j (Fs j) := fun _ => rfl
    have hstepF : ∀ j, P j (Fs j) → P (j + 1) (Fs (j + 1)) ∧
        Sec5.AgreeOn (Fs (j + 1)).1 (Fs j).1 (S.J (ξs j)) ∧ Cle S.α (Fs (j + 1)).2 (Fs j).2 := by
      intro j hj
      have hcut1 := (hξK (j + 1)).1
      obtain ⟨π', r', hr', hr'q, hag'⟩ := IH (ξs (j + 1)) hcut1.1 hcut1.2.2
        (ξs j) (hξK j).1.1 (hξK j).2.1.le (Fs j).1 (Fs j).2 hj
      have hex : ∃ z : NodeEquiv × Cond, P (j + 1) z ∧ Sec5.AgreeOn z.1 (Fs j).1 (S.J (ξs j)) ∧
          Cle S.α z.2 (Fs j).2 := ⟨(π', r'), hr', hag', hr'q⟩
      rw [hFs, show nxt j (Fs j) = Classical.choose hex from dite_eq_left hex]
      exact Classical.choose_spec hex
    have hP : ∀ j, P j (Fs j) := by
      intro j
      induction j with
      | zero => exact hq
      | succ j ih => exact (hstepF j ih).1
    have hFP : ∀ j, P j (Fs j) ∧ Sec5.AgreeOn (Fs (j + 1)).1 (Fs j).1 (S.J (ξs j)) ∧
        Cle S.α (Fs (j + 1)).2 (Fs j).2 := fun j => ⟨hP j, (hstepF j (hP j)).2⟩
    have hagree : ∀ j m, j ≤ m → Sec5.AgreeOn (Fs m).1 (Fs j).1 (S.I ∪ Dlt (ξs j)) := by
      intro j m hjm
      induction m, hjm using Nat.le_induction with
      | base => exact fun _ _ => rfl
      | succ m hjm ih =>
        exact ((hFP m).2.1.mono (S.J_mono (hξmono hjm))).trans ih
    obtain ⟨πω, hπω, hπωI, hπωag⟩ := relab_glue S.I_down ξs hξmono (fun j => (Fs j).1)
      (fun j => (hP j).relab) (fun j => (hP j).fixI) hagree
    have hdesc : ∀ j, Cle S.α (Fs (j + 1)).2 (Fs j).2 := fun j => (hFP j).2.2
    obtain ⟨hωmem, hωle⟩ := seqInf_cle (fun j => (hP j).le.1) hdesc
    set rω := Cond.seqInf fun j => (Fs j).2 with hrω
    -- the pulled-back limit condition
    have hpull : ∀ j, Cle S.α (rω.map πω.symm) (S.hc (ξs j)) := by
      intro j
      have hcj : S.IsCut (ξs j) := (hξK j).1.1
      have h1 : Cle S.α rω ((S.hc (ξs j)).map πω) := by
        rw [S.hc_map_congr (hπωag j)]
        have h2 : Cle S.α (S.h.map (Fs j).1) ((S.hc (ξs j)).map (Fs j).1) := by
          refine (relab_cle (hP j).relab).2 ?_
          rw [← S.hc_top]
          exact S.hc_le_of_le (hcond _ hcj) (hcond _ ⟨le_rfl, S.α_mem⟩) hcj.1
        exact CLe.trans (CLe.trans (hωle j) (hP j).le) h2
      have := (relab_cle hπω.symm).2 h1
      rwa [Cond.map_symm_map] at this
    have hcof : ∀ ξ : WithTop Th, S.IsCut ξ → ξ < ℓ → ∃ j, ξ ≤ ξs j := by
      intro ξ hξ hξℓ
      by_cases hνξ : ν ≤ ξ
      · obtain ⟨j, hj⟩ : ξ ∈ Set.range k := by rw [← hk]; exact ⟨hξ, hνξ, hξℓ⟩
        exact ⟨j + 1, hj ▸ (hξK j).2.2.le⟩
      · exact ⟨0, le_of_lt (lt_of_not_ge hνξ)⟩
    have hall : ∀ ξ : WithTop Th, S.IsCut ξ → ξ < ℓ → Cle S.α (rω.map πω.symm) (S.hc ξ) := by
      intro ξ hξ hξℓ
      obtain ⟨j, hj⟩ := hcof ξ hξ hξℓ
      exact CLe.trans (hpull j) (S.hc_le_of_le (hcond _ hξ) (hcond _ (hξK j).1.1) hj)
    have havω : ∀ j, Avoid S γ x (ξs j) NodeEquiv.refl (rω.map πω.symm) := by
      intro j
      have h1 : Avoid S γ x (ξs j) πω rω :=
        ((hP j).avoid.congr fun n hn => hπωag j n hn).mono hα (hωle j)
      have := h1.map hinv hxI hπω.symm (fixes_symm hπωI)
      rwa [NodeEquiv.trans_symm] at this
    -- realize the limit cut (§5.6) and complete (Lemma 6)
    have hℓℓ : S.IsCut ℓ := hℓ
    obtain ⟨q'', hq''q, hq''⟩ := (S.step_lim (shorter S) hℓℓ hlimcut ⟨ν, hν, hlt⟩ _ hall).exists
      (hall ν hν hlt).1
    have hq''' : Cle S.α q'' ((S.hc ℓ).map NodeEquiv.refl) := by rw [Cond.map_refl]; exact hq''
    obtain ⟨π, hπ, hπI, hπag, r, hrq'', hrh⟩ :=
      S.lemma6_keep hℓ PRelab.refl (fun _ _ => rfl) hq'''
    -- (15) at the limit cut
    have hr0 : Cle S.α (r.map π.symm) S.h := by
      have := (relab_cle hπ.symm).2 hrh
      rwa [Cond.map_symm_map] at this
    have hav0 : ∀ ξ, S.IsCut ξ → ξ < ℓ → Avoid S γ x ξ NodeEquiv.refl (r.map π.symm) := by
      intro ξ hξ hξℓ
      obtain ⟨j, hj⟩ := hcof ξ hξ hξℓ
      have h1 : Avoid S γ x ξ NodeEquiv.refl r :=
        ((havω j).mono hα (CLe.trans hrq'' hq''q)).mono_cut hj
      have h2 : Avoid S γ x ξ π r := h1.congr fun n hn => hπag n (S.J_mono hξℓ.le hn)
      have := h2.map hinv hxI hπ.symm (fixes_symm hπI)
      rwa [NodeEquiv.trans_symm] at this
    have havℓ := hlim ℓ hℓℓ hlimcut ⟨ν, hν, hlt⟩ _ hr0 hav0
    have havℓ' : Avoid S γ x ℓ π r := by
      have := havℓ.map hinv hxI hπ hπI
      rwa [refl_trans, Cond.map_map_symm] at this
    refine ⟨π.trans πω, r.map πω, Inv.push hinv hxI hπ hπI hrh havℓ' hπω hπωI, ?_, ?_⟩
    · have := (relab_cle hπω).2 (CLe.trans hrq'' hq''q)
      rw [Cond.map_map_symm] at this
      exact CLe.trans this (CLe.trans (hωle 0) (by rw [hF0]; exact CLe.refl hq.le.1))
    · intro n hn
      show πω.toEquiv (π.toEquiv n) = σ.toEquiv n
      rw [hπag n (S.J_mono hlt.le hn)]
      have h0 := hπωag 0 n hn
      rw [hF0] at h0
      exact h0

/-- (15) is carried along all cuts, from the steps. -/
theorem fwd15_all (hα : S.α = γ) (hinv : AvoidInvar γ) (hxI : x.nodes ⊆ S.I)
    (hsucc : ∀ β : Th, S.IsCut β → (β : WithTop Th) < S.α → Succ15At S γ x β)
    (hlim : ∀ ℓ, S.IsCut ℓ → S.IsLimCut ℓ → Lim15At S γ x ℓ) :
    ∀ ℓ, S.IsCut ℓ → Fwd15 S γ x ℓ := by
  have hcoe : ∀ b : Th, S.IsCut b → Fwd15 S γ x b := by
    intro b
    induction b using WellFoundedLT.induction with
    | _ b IH =>
      intro hb
      refine fwd15_of_steps hα hinv hxI hsucc hlim hb fun ℓ' hℓ' hlt => ?_
      obtain ⟨c, rfl⟩ : ∃ c : Th, (c : WithTop Th) = ℓ' := WithTop.ne_top_iff_exists.1 hlt.ne_top
      exact IH c (Th.coe_lt_coe.1 hlt) hℓ'
  intro ℓ hℓ
  cases ℓ with
  | coe b => exact hcoe b hℓ
  | top =>
    refine fwd15_of_steps hα hinv hxI hsucc hlim hℓ fun ℓ' hℓ' hlt => ?_
    obtain ⟨c, rfl⟩ : ∃ c : Th, (c : WithTop Th) = ℓ' := WithTop.ne_top_iff_exists.1 hlt.ne_top
    exact hcoe c hℓ'

end Setting

end Sec6

end

end OCA
