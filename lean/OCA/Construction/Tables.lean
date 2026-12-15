import OCA.Construction.API

/-!
# Sets of points of `Z` in the final extension given by tables

A table `𝒳` is a set of pairs (condition of `ℙ`, point code); `X(𝒳) = {y[G] | (c, y) ∈ 𝒳, c ∈ G}`.
-/

namespace OCA

noncomputable section

/-- `[x ∈ X(𝒳)]` in `ℙ`. -/
def tableMem (𝒳 : Set (PP × PCode)) (x : Bits PP) : RO PP :=
  ⨆ e ∈ 𝒳, ι e.1 ⊓ (eqF x (codeBits e.2)).val

/-- Unary color codes over the words of `ℙ` (one coordinate). -/
def UnaryColor (E : CCode) : Prop := (∃ i, E.dim = {i}) ∧ E.Ctbl ∧ ∀ w ∈ E.words, w.Fin

end

end OCA
