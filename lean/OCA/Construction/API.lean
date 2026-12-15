import OCA.Construction.Stage

/-!
# Short names for the objects of the construction
-/

namespace OCA

noncomputable section

/-- `D(ξ)`. -/
abbrev D (ξ : Th) : Set Node := (spec ξ).nodes

/-- `D_{<α}`. -/
abbrev Dlt (α : WithTop Th) : Set Node := nodesBelow spec α

/-- The conditions of `C_α`. -/
abbrev Cs (α : WithTop Th) : Set Cond := Cset spec α

/-- `C_α`. -/
abbrev C (α : WithTop Th) : Type := CT spec α

/-- The order of `C_α` on raw conditions. -/
abbrev Cle (α : WithTop Th) (p q : Cond) : Prop := CLe spec α p q

/-- `p ⊩ w ∈ S_β`. -/
abbrev Sok (β : WithTop Th) (w : Word) : Set Cond := inS spec β w

/-- `C_α * S_β`. -/
abbrev Pt (α β : WithTop Th) : Type := PTm spec α β

/-- Words supported by a set of nodes. -/
def WordsOn (J : Set Node) : Set Word := {w | w.Fin ∧ w.supp ⊆ J}

/-- The final forcing `ℙ = C_θ * S_θ`. -/
abbrev PP : Type := Pt ⊤ ⊤

end

end OCA
