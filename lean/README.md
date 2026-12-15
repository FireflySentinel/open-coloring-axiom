# Lean formalization: OCA is consistent with 2^ℵ₀ > ℵ₂

This directory contains a complete Lean 4 formalization of the theorem that the Open Coloring Axiom is consistent with `2^ℵ₀ > ℵ₂` relative to ZF.

## Main theorem

```lean
theorem OCA.main_consistency :
    OAI.PartitionConsistency.Consistent OAI.PartitionConsistency.SetLanguage.ZF →
      OAI.PartitionConsistency.Consistent OCA.finalTheory

def OCA.finalTheory : OAI.PartitionConsistency.Theory :=
  SetLanguage.ZF ∪ {SetLanguage.AC, OCA.Sent.OCA, OCA.Sent.contGtAleph2}
```

`Consistent T` means that there is no finite first-order derivation of a contradiction from `T` in the pure language of `=` and `∈`. `SetLanguage.ZF` is full ZF (all instances of Separation and Replacement) and `SetLanguage.AC` is the axiom of choice.

`#print axioms OCA.main_consistency` gives `[propext, Classical.choice, Quot.sound]`. The development contains no `sorry`, no `axiom` declarations and no `native_decide`.

### The two sentences (`OCA/Final/Sentences.lean`)

* `Sent.contGtAleph2`: there are `x, y` with `ω ≺ x ≺ y ≺ 𝒫(ω)`, where `a ≺ b` means that `a` injects into `b` and `b` does not inject into `a`. In ZFC this is `2^ℵ₀ > ℵ₂`.
* `Sent.OCA`: for every dense linear order `R` without endpoints on `ω` (so `(ω, R) ≅ (ℚ, <)`), let the reals be the Dedekind cuts of `(ω, R)` with the topology whose basic open sets are the intervals with endpoints in `ω`. For every set `X` of reals and every open `U ⊆ [X]²`, either `X` contains an uncountable `U`-clique (uncountable meaning that it does not inject into `ω`), or `X` is the union of countably many `U`-independent sets.

## Structure

* `OCA/Forcing`: the regular open algebra of a preorder and the forcing relation; Borel statements and the truth lemma for filters meeting countably many dense sets; names for subsets and elements of ground sets in an extension (countability, Δ-systems, maximal antichains); two-step iterations with a countably closed first step (ccc, codes for real names, preservation of ω₁).
* `OCA/Space`, `OCA/Codes`, `OCA/Combinatorics`: the space `Z = 3^ω` with the open graph `G`, colors (closed independent sets), the projection operation and sections; point codes and color codes with their Boolean values; the Δ-system lemma.
* `OCA/Construction`: nodes, words, codes and preparation conditions; the recursion over the layers below `θ` defining `C_α` and `S_α`; transitivity, countable closure and completeness of initial segments; the automorphisms given by permutations of nodes.
* `OCA/Layers`: properties of the `T` layers (filling slots, side items, the genericity criterion) and of the `R` layers (copies of retained sets, covering of finite cliques).
* `OCA/Lemma1.lean`, `OCA/Lemma2.lean` with `OCA/L2`, `OCA/Lemma3.lean`: complete suborders and the product decomposition; the countable chain condition of `S_α` in `V[H_α]` and the uncountable cliques; the `θ`-chain condition of `C_θ`.
* `OCA/Sec4.lean`: projection of closed sets with two conditions (the lemmas on countable forbidden sets and on shrinking retained sets).
* `OCA/Sec5`: the countable model `M`, the descending sequence meeting its dense sets, the restrictions `h^λ` and their completion (Lemma 6).
* `OCA/Lemma7.lean` with `OCA/Sec6`: the selection property from uncountable chromatic number of old vertices.
* `OCA/Sec7` and `OCA/MainGround.lean`: reflection of an arbitrary set of vertices to a layer below `θ` and the ground form of the main theorem.
* `OCA/Final` and `OCA/Main.lean`: the final forcing `ℙ = C_θ * S_θ` as a forcing over the whole universe, the forcing of ZF, AC, `2^ℵ₀ > ℵ₂` (chain conditions, preservation of ω₁, distinct Cohen reals) and OCA (reduction of an arbitrary open coloring of a set of reals to `Z` and `G`), and the consistency theorem.

`OAI/` contains the files `lean/OAI/SetTheory/PartitionConsistency/Logic/*.lean` and the general forcing files of `lean/OAI/SetTheory/PartitionConsistency/Forcing/` from https://github.com/openai/math (commit d8a83e95f2784780115951f4e26343f0de305676), unchanged: first-order syntax and proofs in the language of set theory, names as sets of pairs, the forcing relation for formulas, symmetric systems, the forcing of ZF and the consistency theorem for forcing interpretations. The final model uses the symmetric system with the trivial group, i.e. the full forcing extension. These files are distributed under the Apache License 2.0 (`LICENSE-OAI`).

## Building

Lean `v4.36.0` and Mathlib `v4.36.0` are pinned in `lean-toolchain` and `lakefile.toml`.

```sh
lake exe cache get
lake build
```
