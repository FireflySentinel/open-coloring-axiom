import OCA.CCC.Words

/-!
# (5): `⋂ₙ E_{tₙ} ⊆ ⋃ₙ U_{tₙ}`

For distinct nodes `t n` of a positive stage `κ` and an index `η` that a condition `(p, s)` of
`ℙ = C_θ * S_θ` makes nonblank at every `t n`, it is dense to put `η` at a coordinate `t n` outside
the finite support of `s`: the letter `{η}` at `t n` is a clique, and the letters of `s` keep their
clique statements.
-/

namespace OCA

noncomputable section

open Classical

namespace L2

/-- Adding the letter `{η}` at a coordinate `t` outside the support. -/
def addLetter (s : Word) (t : Node) (η : Om1) : Word := ⟨s.str, Function.update s.fin t {η}⟩

theorem addLetter_fin_self (s : Word) (t : Node) (η : Om1) : (addLetter s t η).fin t = {η} :=
  Function.update_self _ _ _

theorem addLetter_fin_ne (s : Word) {t r : Node} (η : Om1) (h : r ≠ t) :
    (addLetter s t η).fin r = s.fin r :=
  Function.update_of_ne h _ _

theorem addLetter_le {s : Word} {t : Node} (η : Om1) (ht : s.fin t = ∅) : addLetter s t η ≤ s := by
  refine ⟨fun i => List.prefix_refl _, fun r => ?_⟩
  by_cases hr : r = t
  · rw [hr, ht]
    exact Finset.empty_subset _
  · intro x hx
    rw [addLetter_fin_ne s η hr]
    exact hx

/-- The letter `{η}` at a node `t` of the positive stage `κ` whose place `η` is nonblank keeps a
legal word legal. -/
theorem addLetter_legal {κ : Th} (hκ : ¬ κ.IsZero) {t : Node} (ht : t ∈ D κ) {η : Om1} {p : Cond}
    (hp : p ∈ Cs ⊤) {s : Word} (hs : p ∈ Sok ⊤ s) (hst : s.fin t = ∅)
    (hfill : (p κ).seq t η ≠ none) : p ∈ Sok ⊤ (addLetter s t η) := by
  have hle := addLetter_le η hst (s := s)
  have hlay : t.layer = κ := I.layer_of_mem_spec_nodes ht
  have hfin_ne : ∀ r, r ≠ t → (addLetter s t η).fin r = s.fin r := fun r hr =>
    addLetter_fin_ne s η hr
  obtain ⟨h1, h2, h0, h3⟩ := (Sok_iff le_rfl hp).1 hs
  have hF : (addLetter s t η).Fin := by
    refine ⟨h1.1, (h1.2.insert t).subset fun r hr => ?_⟩
    by_cases hrt : r = t
    · exact Set.mem_insert_iff.2 (Or.inl hrt)
    · refine Set.mem_insert_of_mem _ ?_
      show s.fin r ≠ ∅
      rw [← hfin_ne r hrt]
      exact hr
  have hS : (addLetter s t η).supp ⊆ Dlt ⊤ := by
    rintro n (⟨i, rfl, hi⟩ | hn)
    · exact h2 (Or.inl ⟨i, rfl, hi⟩)
    · by_cases hnt : n = t
      · rw [hnt]
        exact ⟨κ, WithTop.coe_lt_top κ, ht⟩
      · exact h2 (Or.inr (by show s.fin n ≠ ∅; rw [← hfin_ne n hnt]; exact hn))
  have hO : OnNode (addLetter s t η) := by
    intro r hr
    by_cases hrt : r = t
    · rw [hrt]
      exact isNode_of_mem hκ ht
    · exact h0 r (by rw [← hfin_ne r hrt]; exact hr)
  refine (Sok_iff le_rfl hp).2 ⟨hF, hS, hO, fun ρ hR hρ hne h => ?_⟩
  have hρ0 : ρ ≠ Th.zero := hR
  -- the clique statement of `s` at `ρ`, below the pair of the new word
  have hs_at : s.atLayer ρ ≠ Word.empty → (⟨_, h⟩ : Pt ρ.succ ρ) ⊩ (clqF ρ s : RO (Pt ρ.succ ρ)) := by
    intro hne'
    have hq := ((mem_cliqueVal hR).1 ((Sok_def.1 hs).2.2.2 ρ hR hρ hne')).1
    exact (h3 ρ hR hρ hne' hq).mono ⟨le_rfl, W.below_mono hle ρ⟩
  by_cases hρκ : ρ = κ
  · rw [← hρκ] at hfill
    rw [cliqueRO_eq_clqF]
    refine clqF_intro (fun r hr ξ hξ => ?_) (fun r hr ξ hξ ξ' hξ' hne => ?_)
    · by_cases hrt : r = t
      · rw [hrt, addLetter_fin_self, Finset.mem_singleton] at hξ
        rw [hrt, hξ]
        have hz : (⟨_, h⟩ : Pt ρ.succ ρ) ∈ (filledAtom ρ t η : Set (Pt ρ.succ ρ)) := by
          show ((p.restrict ρ.succ) ρ).seq t η ≠ none
          rw [Cond.restrict_lt' p (I.Th_lt_succ ρ)]
          exact hfill
        rw [BForm.val_meets]
        exact forces_iSup_ι.2 fun q hq => ⟨q, le_rfl, _, hz, hq⟩
      · rw [hfin_ne r hrt] at hξ
        have hne' : s.atLayer ρ ≠ Word.empty :=
          (W.atLayer_ne_empty hρ0).2 ⟨r, hr, Finset.ne_empty_of_mem hξ⟩
        exact clqF_mem (hs_at hne') hr hξ
    · by_cases hrt : r = t
      · rw [hrt, addLetter_fin_self, Finset.mem_singleton] at hξ hξ'
        exact absurd (hξ.trans hξ'.symm) hne
      · rw [hfin_ne r hrt] at hξ hξ'
        have hne' : s.atLayer ρ ≠ Word.empty :=
          (W.atLayer_ne_empty hρ0).2 ⟨r, hr, Finset.ne_empty_of_mem hξ⟩
        exact clqF_adj (hs_at hne') hr hξ hξ' hne
  · have hfρ : ∀ r, r.layer = ρ → (addLetter s t η).fin r = s.fin r := fun r hr =>
      hfin_ne r fun hrt => hρκ (by rw [← hr, hrt, hlay])
    have hne' : s.atLayer ρ ≠ Word.empty := by
      obtain ⟨r, hr, hrn⟩ := (W.atLayer_ne_empty hρ0).1 hne
      exact (W.atLayer_ne_empty hρ0).2 ⟨r, hr, by rw [← hfρ r hr]; exact hrn⟩
    rw [cliqueRO_congr hfρ]
    exact hs_at hne'

end L2

/-- (5): if the nodes `t n` of the positive stage `κ` are distinct and the condition `c` of
`ℙ = C_θ * S_θ` makes the place `η` nonblank at every `t n`, some extension of `c` puts `η` into the
generic clique at some `t n`. -/
theorem cover_five {κ : Th} (hκ : ¬ κ.IsZero) {t : ℕ → Node} (htinj : Function.Injective t)
    (ht : ∀ n, t n ∈ D κ) {η : Om1} (c : PP) (hfill : ∀ n, (c.val.1 κ).seq (t n) η ≠ none) :
    ∃ c' ≤ c, ∃ n, η ∈ c'.val.2.fin (t n) := by
  have hfin : {r : Node | c.val.2.fin r ≠ ∅}.Finite := (L2.Sok.Fin c.mem.2).2
  obtain ⟨n, hn⟩ := (hfin.preimage htinj.injOn).exists_notMem
  have hst : c.val.2.fin (t n) = ∅ := by
    by_contra h
    exact hn h
  have hleg := L2.addLetter_legal hκ (ht n) c.mem.1 c.mem.2 hst (hfill n)
  refine ⟨L2.Pt.mk' c.val.1 (L2.addLetter c.val.2 (t n) η) c.mem.1 hleg,
    L2.Pt.le_iff.2 ⟨L2.cle_refl c.mem.1, L2.addLetter_le η hst⟩, n, ?_⟩
  show η ∈ (L2.addLetter c.val.2 (t n) η).fin (t n)
  rw [L2.addLetter_fin_self]
  exact Finset.mem_singleton_self η

end

end OCA
