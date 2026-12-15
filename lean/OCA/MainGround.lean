import OCA.Sec7.Link

/-!
# The ground form of the main theorem (PROOF.md §7)

A set of points of `Z` in the final extension is given by a table `𝒳` of pairs (condition of `ℙ`,
point code): `X(𝒳) = {y[G] | (c, y) ∈ 𝒳, c ∈ G}` (`tableMem`, `OCA.Sec7.Defs`).  If `ℙ` forces that
`X(𝒳)` cannot be covered by countably many colors (closed `G`-independent sets; it suffices to test
ground color codes on one coordinate), then below every condition there is an uncountable
`G`-clique inside `X(𝒳)`, given by names `(y_ξ)_{ξ<ω₁}` and a name `Q` for an unbounded subset of
`ω₁`.  The proof is `OCA/Sec7/` (reflection to a set `W` of size `μ`, Lemma 8, Lemmas 7 and 2).

`main_ground_local`: the same below a condition `c₁` when only `c₁` forces that `X(𝒳)` cannot be
countably colored; the remaining case uses that `Z` cannot be countably colored (`hZ`).
-/

namespace OCA

noncomputable section

/-- The main theorem in ground form. -/
theorem main_ground (𝒳 : Set (PP × PCode)) (h𝒳 : ∀ e ∈ 𝒳, e.2.Ctbl ∧ ∀ w ∈ e.2.words, w.Fin)
    (hX : ∀ c₀ : PP, ∀ E : ℕ → CCode, (∀ j, UnaryColor (E j)) →
      ∃ c ≤ c₀, ∃ e ∈ 𝒳, c ≤ e.1 ∧
        c ⊩ ⨅ j, (memF wordAtom (E j) (fun _ => codeBits e.2)).valᶜ) :
    ∀ c₀ : PP, ∃ c ≤ c₀, ∃ (y : Om1 → Bits PP) (Q : SName Om1 PP),
      c ⊩ (⨅ β : Om1, ⨆ (ξ : Om1) (_ : β < ξ), Q ξ) ∧
      (∀ ξ, Q ξ ≤ tableMem 𝒳 (y ξ)) ∧
      ∀ ξ ξ', ξ ≠ ξ' → Q ξ ⊓ Q ξ' ≤ (adjF (y ξ) (y ξ')).val :=
  Sec7.main_ground_of Sec7.inputs 𝒳 h𝒳 hX

/-- The main theorem in ground form, below a condition `c₁` forcing that `X(𝒳)` cannot be countably
colored; `hZ`: `Z` cannot be countably colored. -/
theorem main_ground_local (𝒳 : Set (PP × PCode))
    (h𝒳 : ∀ e ∈ 𝒳, e.2.Ctbl ∧ ∀ w ∈ e.2.words, w.Fin) (c₁ : PP)
    (hX : ∀ c₀ ≤ c₁, ∀ E : ℕ → CCode, (∀ j, UnaryColor (E j)) →
      ∃ c ≤ c₀, ∃ e ∈ 𝒳, c ≤ e.1 ∧
        c ⊩ ⨅ j, (memF wordAtom (E j) (fun _ => (codeBits e.2 : Bits PP))).valᶜ)
    (hZ : ∀ c₀ : PP, ∀ E : ℕ → CCode, (∀ j, UnaryColor (E j)) →
      ∃ c ≤ c₀, ∃ y : PCode, y.Ctbl ∧ (∀ w ∈ y.words, w.Fin) ∧
        c ⊩ ⨅ j, (memF wordAtom (E j) (fun _ => (codeBits y : Bits PP))).valᶜ) :
    ∀ c₀ ≤ c₁, ∃ c ≤ c₀, ∃ (y : Om1 → Bits PP) (Q : SName Om1 PP),
      c ⊩ (⨅ β : Om1, ⨆ (ξ : Om1) (_ : β < ξ), Q ξ) ∧
      (∀ ξ, Q ξ ≤ tableMem 𝒳 (y ξ)) ∧
      ∀ ξ ξ', ξ ≠ ξ' → Q ξ ⊓ Q ξ' ≤ (adjF (y ξ) (y ξ')).val :=
  Sec7.main_ground_local_of Sec7.inputs 𝒳 h𝒳 c₁ hX hZ

end

end OCA
