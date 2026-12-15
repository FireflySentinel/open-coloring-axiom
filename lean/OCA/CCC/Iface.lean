import OCA.Construction.API
import OCA.Construction.Unfold
import OCA.Construction.Order
import OCA.Construction.Layers
import OCA.Codes.Eval

/-!
# Facts of §3 used by Proposition 4.2

The facts of §3 of the paper in the form used by the proof of Proposition 4.2, collected under
`OCA.L2.I`; they are the lemmas of `OCA/Construction/Unfold.lean`, `Order.lean` and `Layers.lean`.
-/

namespace OCA

noncomputable section

open Classical

namespace L2

namespace I

/-! ## Stages -/

theorem Th_lt_succ (γ : Th) : γ < γ.succ := Th.lt_succ γ

theorem Th_lt_succ_iff {η γ : Th} : η < γ.succ ↔ η ≤ γ := Th.lt_succ_iff

theorem Th_zero_le (ξ : Th) : Th.zero ≤ ξ := Th.zero_le ξ

theorem Th_succ_ne_zero (γ : Th) : γ.succ ≠ Th.zero := Th.succ_ne_zero γ

/-- A stage is `0`, a successor or a limit. -/
theorem Th_cases (η : Th) : η = Th.zero ∨ (∃ ρ : Th, η = ρ.succ) ∨ Order.IsSuccLimit η.rank := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit η.rank with h | ⟨o, ho⟩ | h
  · left
    apply Th.rank_injective
    rw [h, Th.rank_zero]
  · right
    left
    have hlt : o < θc.ord := by
      have h1 : o < Order.succ o := Order.lt_succ o
      rw [ho] at h1
      have h2 := Ordinal.typein_lt_type (α := θc.ord.ToType) (· < ·) η
      rw [Ordinal.type_toType] at h2
      exact h1.trans h2
    refine ⟨Th.ofRank o hlt, Th.rank_injective ?_⟩
    rw [Th.rank_succ, Th.rank_ofRank, ho]
  · right
    right
    exact h

/-- Below a limit stage the successors stay below. -/
theorem Th_succ_lt_of_limit {η ρ : Th} (h : Order.IsSuccLimit η.rank) (hρ : ρ < η) :
    ρ.succ < η := by
  rw [← Th.rank_lt_rank, Th.rank_succ]
  exact h.succ_lt (Th.rank_lt_rank.2 hρ)

/-! ## Unfolding the recursion -/

theorem layer_of_mem_spec_nodes {ξ : Th} {n : Node} (h : n ∈ (spec ξ).nodes) : n.layer = ξ :=
  OCA.layer_of_mem_spec_nodes h

theorem spec_nodes_zero : (spec Th.zero).nodes = {n | ∃ i, n = Node.cohen i} :=
  OCA.spec_nodes_zero

theorem spec_nodes_pos {ξ : Th} (h : ¬ ξ.IsZero) :
    (spec ξ).nodes = {n | ∃ j i, n = Node.node ξ j i ∧ j ∈ Set.range predEnc ∧
      predDec j ⊆ Dlt (ξ : WithTop Th) ∧ DownClosed (predDec j)} :=
  OCA.spec_nodes_pos h

theorem spec_legal_pos {ξ : Th} (h : ¬ ξ.IsZero) (x : Datum) :
    (spec ξ).legal x = posLegal spec ξ (spec ξ).nodes x :=
  OCA.spec_legal_pos h x

theorem spec_le_pos {ξ : Th} (h : ¬ ξ.IsZero) (x' x : Datum) :
    (spec ξ).le x' x = posLe spec ξ x' x :=
  OCA.spec_le_pos h x' x

theorem cliqueVal_spec (ρ : Th) (w : Word) :
    cliqueVal spec ρ w =
      if ρ.IsZero then Set.univ else PT.val '' (cliqueRO spec (cliqueVal spec) ρ w).carrier :=
  OCA.cliqueVal_spec ρ w

/-! ## The order of `C_α` -/

theorem restrict_mem_Cset {α : WithTop Th} {β : Th} {p : Cond} (hp : p ∈ Cs α)
    (hβ : (β : WithTop Th) ≤ α) : p.restrict β ∈ Cs β :=
  OCA.restrict_mem_Cset hp hβ

theorem CLe_restrict {α : WithTop Th} {β : Th} (hβ : (β : WithTop Th) ≤ α) {p q : Cond}
    (h : Cle α p q) : Cle β (p.restrict β) (q.restrict β) :=
  OCA.CLe.restrict hβ h

/-- Initial segments are complete: a strengthening of the prefix can be substituted. -/
theorem Cle_splice {α : WithTop Th} {η : Th} (hη : (η : WithTop Th) ≤ α) {p q : Cond}
    (hp : p ∈ Cs α) (hq : Cle η q (p.restrict η)) :
    Cle α (Cond.splice q p η) p ∧ Cle η ((Cond.splice q p η).restrict η) q := by
  refine ⟨(OCA.splice_mem hη hp hq).2, ?_⟩
  rw [OCA.splice_restrict_eq hq.1]
  exact OCA.CLe.refl hq.1

theorem countablyClosed_C (α : WithTop Th) : CountablyClosed (C α) := OCA.countablyClosed_C α

end I

end L2

end

end OCA
