import OCA.Pair.Concrete
import OCA.Construction.Layers

/-!
# Two clique products on copies (§6.4)

Two families of copies `ν t`, `ν' t` (`t ∈ L`) at the stage `β`, all listed in a condition `q` of
`C_γ`.  Below `⟦q ∈ H_γ⟧` the clique products `Kc ν'` and `Kc ν` over `B = S[J]` compare as in
(10):

* `Kc_subUnder`: if at every nonblank place of `ν' t` below the height of `q` the sequence of
  `ν t` is the same, then `K^{ν'}` is obtained from `K^ν` by restricting the sets `E_t` and keeping
  the values (`SubUnder`).  Above the height of `q` the copies agree by rule (i).  In §6.4,
  `ν = u`, `ν' = ρ`: "the values used to test edges at every retained index are identical", and
  `K^ρ = {a ∈ K^u : a uses no index in [η, ζ)}`.
* `Kc_omit`: if `ν' t` is blank in `q` on `[η, ζ)`, no condition of `K^{ν'}` uses an index in
  `[η, τ)` for `τ ≤ ζ`.
-/

namespace OCA

noncomputable section

namespace Pair

open Classical

/-! ## Reading a value below a condition -/

/-- Atoms pulled back along a monotone map are down-closed. -/
theorem pre_down {P Q : Type} [Preorder P] [Preorder Q] {π : P → Q} (hπ : L2.IsProj π)
    {A : Set Q} {a : P} (ha : a ∈ L2.pre π A) {a' : P} (ha' : a' ≤ a) : a' ∈ L2.pre π A := by
  obtain ⟨b, hb, hab⟩ := ha
  exact ⟨b, hb, (hπ.mono ha').trans hab⟩

/-! ## End extension of the sequences -/

variable {γ β : Th} {J : Set Node}

/-- The entry of `projR z` at the stage `β` is the entry of `z`. -/
theorem projR_at (hβγ : β < γ) (z : PB γ J) : (projR hβγ z).val.1 β = z.val.val.1 β :=
  Cond.restrict_of_lt _ (Th.lt_succ β)

/-- In `C_{β+1} * S_β`, a stronger pair keeps the nonblank places of the stage `β`. -/
theorem seq_of_le_PR {x x' : Fac.PR β} (h : x ≤ x') {t : Node} {ξ : Om1}
    {y : PCode} (hy : (x'.val.1 β).seq t ξ = some y) : (x.val.1 β).seq t ξ = some y :=
  Layers.seq_mono ⟨x.mem.1, x'.mem.1, h.1⟩ hy

variable {hβγ : β < γ} {L : Set Node} {ν ν' : Node → Node} {q : Cond}

/-! ## `K^{ν'}` inside `K^ν` -/

section Sub

variable (hβ0 : ¬ β.IsZero)
  (hlist : ∀ t ∈ L, ν t ∈ (q β).listed ∧ ν' t ∈ (q β).listed)
  (hcopy : ∀ t ∈ L, (ν t).pred = (ν' t).pred)
  (hagree : ∀ t ∈ L, ∀ ξ < (q β).height, (q β).seq (ν' t) ξ ≠ none →
    (q β).seq (ν t) ξ = (q β).seq (ν' t) ξ)

include hβ0 hlist hcopy hagree in
/-- Below `q`, at every nonblank place of `ν' t` the sequences of `ν t` and `ν' t` coincide
(below the height of `q` by hypothesis, above it by rule (i) for the copies listed in `q`). -/
theorem seq_agree_below {p : Cond} (hp : Cle γ p q) (hβγ : β < γ) {t : Node} (ht : t ∈ L)
    {ξ : Om1} (hξ : (p β).seq (ν' t) ξ ≠ none) : (p β).seq (ν t) ξ = (p β).seq (ν' t) ξ := by
  obtain ⟨-, -, -, hseq, -, hcop, -⟩ := hp.le_at (Th.coe_lt_coe.2 hβγ) hβ0
  by_cases hξq : ξ < (q β).height
  · have e1 := hseq (ν' t) (hlist t ht).2 ξ hξq
    have e2 := hseq (ν t) (hlist t ht).1 ξ hξq
    rw [e1] at hξ ⊢
    rw [e2]
    exact hagree t ht ξ hξq hξ
  · have hs := (hp.1.1.2 β).2.2.1 (ν' t) ξ hξ
    exact hcop (ν t) (hlist t ht).1 (ν' t) (hlist t ht).2 (hcopy t ht) ξ (not_lt.1 hξq) hs.2

include hβ0 hlist hcopy hagree in
/-- From a condition forcing `q ∈ H` and `ξ ∈ E_{ν' t}`: densely, a pair below `q` at which the
place `ξ` of `ν' t` is nonblank and the sequences of `ν t` and `ν' t` agree there. -/
theorem exists_agree (hπ : L2.IsProj (projR (J := J) hβγ)) {z : PB γ J} {t : Node} (ht : t ∈ L)
    {ξ : Om1} (hz : z ⊩ condIn γ J q ⊓ (Kc hβγ L ν').inE t ξ) :
    ∀ z₁ ≤ z, ∃ z₃ ≤ z₁, Cle γ z₃.val.val.1 q ∧ ∃ y : PCode,
      (z₃.val.val.1 β).seq (ν' t) ξ = some y ∧ (z₃.val.val.1 β).seq (ν t) ξ = some y := by
  intro z₁ hz₁
  obtain ⟨hc, hE⟩ := forces_inf.1 hz
  obtain ⟨z₂, hz₂, hq₂⟩ := forces_condIn.1 hc z₁ hz₁
  have hE' := (forces_Kc_inE hπ).1 (hE.mono (hz₂.trans hz₁))
  rw [BForm.val_meets] at hE'
  obtain ⟨x, hx, a, ha, hxa⟩ := forces_iSup_ι.1 hE' (projR hβγ z₂) le_rfl
  obtain ⟨z₃, hz₃, hz₃x⟩ := hπ.lift z₂ x hx
  have hq₃ : Cle γ z₃.val.val.1 q := (cle_of_le hz₃.1).trans hq₂
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (show (a.val.1 β).seq (ν' t) ξ ≠ none from ha)
  have h1 : (z₃.val.val.1 β).seq (ν' t) ξ = some y := by
    rw [← projR_at hβγ z₃]
    exact seq_of_le_PR (hz₃x.trans hxa) hy
  refine ⟨z₃, hz₃.trans hz₂, hq₃, y, h1, ?_⟩
  rw [seq_agree_below hβ0 hlist hcopy hagree hq₃ hβγ ht (by rw [h1]; exact Option.some_ne_none y),
    h1]

include hβ0 hlist hcopy hagree in
/-- **`K^{ν'} ⊆ K^ν` below `q`** (the setting of (10)): restricting the sets `E_t` and keeping the
values at the retained indices. -/
theorem Kc_subUnder (hDJ : Dlt β ⊆ J) :
    SubUnder (condIn γ J q) (Kc hβγ L ν') (Kc hβγ L ν) := by
  have hπ := projR_isProj (J := J) hβγ hDJ
  refine ⟨rfl, fun t ht ξ => ?_, fun t ht ξ => ?_⟩
  · rw [le_iff_forall_forces]
    intro z hz
    refine forces_of_dense fun z₁ hz₁ => ?_
    obtain ⟨z₃, hz₃, -, y, -, h2⟩ := exists_agree hβ0 hlist hcopy hagree hπ ht hz z₁ hz₁
    refine ⟨z₃, hz₃, (forces_Kc_inE hπ).2 ?_⟩
    rw [BForm.val_meets]
    refine forces_iSup_ι.2 fun x hx => ⟨x, le_rfl, projR hβγ z₃, ?_, hx⟩
    show ((projR hβγ z₃).val.1 β).seq (ν t) ξ ≠ none
    rw [projR_at, h2]
    exact Option.some_ne_none y
  · rw [le_iff_forall_forces]
    intro z hz
    refine forces_of_dense fun z₁ hz₁ => ?_
    obtain ⟨z₃, hz₃, -, y, h1, h2⟩ := exists_agree hβ0 hlist hcopy hagree hπ ht hz z₁ hz₁
    refine ⟨z₃, hz₃, forces_eqF_of_agree (fun n b a ha a' ha' => pre_down hπ ha ha')
      (fun n b a ha a' ha' => pre_down hπ ha ha') fun n b a ha => ?_⟩
    -- below `z₃` the places `ξ` of `ν' t` and `ν t` carry the same code
    have hsame : ∀ r ∈ ({ν t, ν' t} : Set Node), (a.val.val.1 β).seq r ξ = some y := by
      rintro r (rfl | rfl)
      · exact Layers.seq_mono (cle_of_le ha.1) h2
      · exact Layers.seq_mono (cle_of_le ha.1) h1
    have key : ∀ r r' : Node, r ∈ ({ν t, ν' t} : Set Node) → r' ∈ ({ν t, ν' t} : Set Node) →
        a ∈ L2.pre (projR hβγ) (slotBits β r ξ n b : Set (Fac.PR β)) →
        a ∈ L2.pre (projR hβγ) (slotBits β r' ξ n b : Set (Fac.PR β)) := by
      rintro r r' hr hr' ⟨x, ⟨y', hy', w, hw, hxw⟩, hax⟩
      refine ⟨projR hβγ a, ⟨y', ?_, w, hw, hax.2.trans hxw⟩, le_rfl⟩
      have e1 := seq_of_le_PR hax hy'
      rw [projR_at] at e1 ⊢
      rw [hsame r' hr', ← hsame r hr, e1]
    exact ⟨key (ν' t) (ν t) (Or.inr rfl) (Or.inl rfl), key (ν t) (ν' t) (Or.inl rfl) (Or.inr rfl)⟩

end Sub

/-! ## Omitting an interval -/

/-- **`K^{ν'}` omits `[η, τ)` below `q`**: if every `ν' t` is listed in `q` and blank there on
`[η, ζ)` (`ζ` at most the height of `q`), no condition of `K^{ν'}` uses an index in `[η, τ)` for
`τ ≤ ζ`. -/
theorem Kc_omit (hDJ : Dlt β ⊆ J) (hβ0 : ¬ β.IsZero) {η ζ τ : Om1} (hτ : τ ≤ ζ)
    (hζ : ζ ≤ (q β).height) (hlist : ∀ t ∈ L, ν' t ∈ (q β).listed)
    (hblank : ∀ t ∈ L, ∀ ξ, η ≤ ξ → ξ < ζ → (q β).seq (ν' t) ξ = none) (a : KC) :
    condIn γ J q ⊓ (Kc hβγ L ν').inK a ≤ RO.ofProp (¬ UsesIn η τ a) := by
  have hπ := projR_isProj (J := J) hβγ hDJ
  rw [le_iff_forall_forces]
  intro z hz
  refine forces_ofProp.2 fun ⟨⟨t, ξ⟩, hτ', hηξ, hξτ⟩ => ?_
  obtain ⟨hc, hK⟩ := forces_inf.1 hz
  obtain ⟨hok, hK'⟩ := KData.forces_inK.1 hK
  have hξa : ξ ∈ a.fin t := hτ'
  have ht : t ∈ L := hok.2 (Finset.ne_empty_of_mem hξa)
  have hE := (hK' t ξ hξa).1
  obtain ⟨z₂, hz₂, hq₂⟩ := forces_condIn.1 hc z le_rfl
  have hE' := (forces_Kc_inE hπ).1 (hE.mono hz₂)
  rw [BForm.val_meets] at hE'
  obtain ⟨x, hx, b, hb, hxb⟩ := forces_iSup_ι.1 hE' (projR hβγ z₂) le_rfl
  obtain ⟨z₃, hz₃, hz₃x⟩ := hπ.lift z₂ x hx
  have hq₃ : Cle γ z₃.val.val.1 q := (cle_of_le hz₃.1).trans hq₂
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (show (b.val.1 β).seq (ν' t) ξ ≠ none from hb)
  have h1 : (z₃.val.val.1 β).seq (ν' t) ξ = some y := by
    rw [← projR_at hβγ z₃]
    exact seq_of_le_PR (hz₃x.trans hxb) hy
  obtain ⟨-, -, -, hseq, -⟩ := hq₃.le_at (Th.coe_lt_coe.2 hβγ) hβ0
  have hξq : ξ < (q β).height := lt_of_lt_of_le hξτ (hτ.trans hζ)
  rw [hseq (ν' t) (hlist t ht) ξ hξq, hblank t ht ξ hηξ (lt_of_lt_of_le hξτ hτ)] at h1
  exact absurd h1.symm (Option.some_ne_none y)

end Pair

end

end OCA
