import OCA.One.Main

/-!
# The ground form of Theorem 1.2

A set of points of `Z` in the final extension is given by a table `𝒳` of pairs (condition of `ℙ`,
point code): `X(𝒳) = {y[G] | (c, y) ∈ 𝒳, c ∈ G}` (`tableMem`, `OCA/Construction/Tables.lean`).  If
`ℙ` forces that `X(𝒳)` cannot be covered by countably many colors (closed `G`-independent sets; it
suffices to test ground color codes on one coordinate), then below every condition there is an
uncountable `G`-clique inside `X(𝒳)`, given by names `(y_ξ)_{ξ<ω₁}` and a name `Q` for an unbounded
subset of `ω₁` (Proposition 7.1 and (5)).

`main_ground_local`: the same below a condition `c₁` when only `c₁` forces that `X(𝒳)` cannot be
countably colored.
-/

namespace OCA

open Cardinal

noncomputable section

/-- The main theorem in ground form, below a condition `c₁` forcing that `X(𝒳)` cannot be countably
colored. -/
theorem main_ground_local (𝒳 : One.Table) (c₁ : PP) (hX : One.UncolorableBelow 𝒳 c₁) :
    ∀ c₀ ≤ c₁, ∃ c ≤ c₀, ∃ (y : Om1 → Bits PP) (Q : SName Om1 PP),
      c ⊩ (⨅ β : Om1, ⨆ (ξ : Om1) (_ : β < ξ), Q ξ) ∧
      (∀ ξ, Q ξ ≤ tableMem 𝒳 (y ξ)) ∧
      ∀ ξ ξ', ξ ≠ ξ' → Q ξ ⊓ Q ξ' ≤ (adjF (y ξ) (y ξ')).val := by
  have hs : #({𝒳} : Set One.Table) ≤ μc :=
    (mk_singleton 𝒳).le.trans (one_le_aleph0.trans aleph0_le_μc)
  obtain ⟨κ, t, -, -, -, -, hadj, hfamily⟩ := One.cliques_for_family {𝒳} hs
  intro c₀ hc₀
  obtain ⟨c, hc, n, hQ⟩ := hfamily 𝒳 (Set.mem_singleton 𝒳) c₀ fun q hq =>
    hX q (hq.trans hc₀)
  refine ⟨c, hc, fun ξ => slotBits κ (t n) ξ, One.hits κ (t n) 𝒳, hQ, fun _ => inf_le_right,
    fun ξ ξ' h => ?_⟩
  exact (inf_le_inf inf_le_left inf_le_left).trans (hadj n ξ ξ' h)

/-- The main theorem in ground form. -/
theorem main_ground (𝒳 : One.Table) (hX : One.Uncolorable 𝒳) :
    ∀ c₀ : PP, ∃ c ≤ c₀, ∃ (y : Om1 → Bits PP) (Q : SName Om1 PP),
      c ⊩ (⨅ β : Om1, ⨆ (ξ : Om1) (_ : β < ξ), Q ξ) ∧
      (∀ ξ, Q ξ ≤ tableMem 𝒳 (y ξ)) ∧
      ∀ ξ ξ', ξ ≠ ξ' → Q ξ ⊓ Q ξ' ≤ (adjF (y ξ) (y ξ')).val := by
  intro c₀
  exact main_ground_local 𝒳 c₀ (fun c _ => hX c) c₀ le_rfl

end

end OCA
