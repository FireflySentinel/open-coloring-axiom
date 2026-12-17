import OCA.Pair.Iso
import OCA.CCC

/-!
# The chain conditions used in §5 and §6, from Proposition 4.2

`S_γ` is ccc in `V[H_γ]` (Proposition 4.2), hence so is `S[J]` (Lemma 4.1 (ii)), and the clique
product `Kc` is ccc in the `S[J]`-extension.

Also Lemma 4.1 (ii) for membership of points in colors: `(p, s) ↦ (p, s|J)` is a projection of
`C_γ * S_γ` onto `C_γ * S[J]`, and a statement `x ∈ F` about codes on `J` is forced by `(p, s)` iff
it is forced by `(p, s|J)` in `C_γ * S[J]`.
-/

namespace OCA

noncomputable section

namespace Pair

open Classical

attribute [local instance] wordTop

variable {γ β : Th} {J : Set Node}

/-- Proposition 4.2: `S_γ` is ccc in `V[H_γ]`. -/
theorem LS_iccc (γ : Th) : (LS γ).ICCC := prop_ccc (γ : WithTop Th)

/-- `S[J]` is ccc in `V[H_γ]`. -/
theorem LJ_iccc' (hJd : DownClosed J) : (LJ γ J).ICCC := LJ_iccc (LS_iccc γ) hJd

/-- `Kc` is ccc in the `S[J]`-extension. -/
theorem Kc_iccc' {hβγ : β < γ} {L : Set Node} {ν : Node → Node} (hβ0 : ¬ β.IsZero)
    (hJd : DownClosed J) (hDJ : Dlt β ⊆ J) (hν : Set.InjOn ν L) (hLD : ν '' L ⊆ D β)
    (hdisj : Disjoint J (ν '' L)) : (Kc (J := J) hβγ L ν).toData.ICCC :=
  Kc_iccc (LS_iccc γ) hβ0 hJd hDJ hν hLD hdisj (factor_downClosed_union hDJ hJd hLD)

end Pair

end

end OCA
