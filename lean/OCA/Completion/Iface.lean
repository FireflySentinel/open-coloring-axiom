import OCA.Construction.Order
import OCA.Construction.Layers

/-!
# Facts from the other parts of §3 used by the completion lemma

Short forms of the lemmas of `OCA/Construction/Unfold.lean`, `Order.lean` and `Layers.lean` in the
shape used by the completion argument.
-/

namespace OCA

namespace Comp

open Classical

noncomputable section

/-! ## Unfolding -/

theorem spec_legal_zero' {ξ : Th} (h : ξ.IsZero) (x : Datum) :
    (spec ξ).legal x = {p | p ∈ Cs ξ ∧ x = Datum.empty} := by
  rw [Th.isZero_iff] at h
  subst h
  exact spec_legal_zero x

theorem spec_le_zero' {ξ : Th} (h : ξ.IsZero) (x' x : Datum) : (spec ξ).le x' x = Cs ξ := by
  rw [Th.isZero_iff] at h
  subst h
  exact spec_le_zero x' x

/-! ## The order -/

/-- A stronger prefix may be substituted. -/
theorem cle_splice {α : WithTop Th} {β : Th} {p q : Cond} (hp : p ∈ Cs α)
    (hβ : (β : WithTop Th) ≤ α) (hq : Cle β q (p.restrict β)) : Cle α (q.splice p β) p :=
  (splice_mem hβ hp hq).2

end

end Comp

end OCA
