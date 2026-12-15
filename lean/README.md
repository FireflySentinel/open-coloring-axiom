# The Open Coloring Axiom and the size of the continuum

The Lean formalization proves that there is a set forcing which forces the Open Coloring Axiom together with `2^ℵ₀ > ℵ₂`. The proof uses a countably closed preparation followed by a ccc forcing.

## Statements

[Theorem 1.2](OCA.lean) is a forcing assertion about a single first-order sentence. Here `PO` consists of the nonzero elements of the regular open algebra of the two-step forcing.

```lean
theorem OCA.main_forcing (p : OCA.PO) :
    OCA.sys.Forces Fin.elim0 p (OCA.Sent.OCA.conj OCA.Sent.contGtAleph2)
```

[The consistency theorem](OCA/Main.lean) uses the first-order language with equality and membership.

```lean
theorem OCA.main_consistency :
    OAI.PartitionConsistency.Consistent OAI.PartitionConsistency.SetLanguage.ZF →
      OAI.PartitionConsistency.Consistent OCA.finalTheory
```

The theory `OCA.finalTheory` is ZF with choice and the two [sentences](OCA/Final/Sentences.lean) below. Consistency means the absence of a finite formal derivation of a contradiction.

* `Sent.OCA` represents the reals by Dedekind cuts of a countable dense linear order without endpoints. For every set of reals and every open graph on it, there is an uncountable clique or a cover by countably many independent sets.
* `Sent.contGtAleph2` asserts that there are sets `x, y` with `ω ≺ x ≺ y ≺ 𝒫(ω)`, where `a ≺ b` means that `a` injects into `b` and `b` does not inject into `a`.

## Proof

The graph on `3^ω` joins two points if some coordinate takes the values 0 and 1 on them. The construction prepares sequences of point names. A positive-stage node `(γ, A, i)` specifies a stage, a set of earlier coordinates and a copy index. A new position is determined by `(A, ξ)`. Writing the same point at index `ξ` in every listed copy over `A` creates just one position, so only unary colors have to be avoided.

| Paper | Lean | Result |
| --- | --- | --- |
| §2 | [Space](OCA/Space/Basic.lean), [Codes](OCA/Codes/Eval.lean), [Projection](OCA/Codes/Proj.lean) | Closed independent sets, sections and the projection in (1). |
| §3 | [Stage](OCA/Construction/Stage.lean), [Layers](OCA/Construction/Layers.lean), [Tail](OCA/Construction/Tail.lean), [Cover](OCA/CCC/Cover.lean) | The preparation, the tail property (3), finite cliques and the covering property (5). |
| §4 | [Factor](OCA/Factor.lean), [CCC](OCA/CCC.lean), [ThetaCC](OCA/ThetaCC.lean), [Permutations](OCA/Construction/Perm.lean) | Complete suborders, the product decomposition, the two chain conditions and permutations of copies. |
| §5 | [Pair](OCA/Pair/Basic.lean) | Lemma 5.1 bounds the interval of indices to be omitted. The comparison in (10) transfers the conclusion to a second product. |
| §6 | [Successor step](OCA/Completion/Succ.lean), [Completion](OCA/Completion.lean) | At a clique stage, fresh copies are blank on the omitted interval. Lemma 6.1 completes a restriction up to a permutation fixing the retained coordinates. |
| §7 | [Closure](OCA/One/Closure.lean), [Proposition 7.1](OCA/One/Prop.lean), [Cliques](OCA/One/Main.lean) | One family of copies works simultaneously for all the given names. |
| Theorem 1.2 | [Ground form](OCA/MainGround.lean), [OCA](OCA/Final/OCAForced.lean), [Continuum](OCA/Final/Continuum.lean), [Consistency](OCA/Main.lean) | The dichotomy for the fixed graph implies OCA. The chain conditions and distinct Cohen reals give the strict continuum inequality. |

In §7 a table represents a name for a set of vertices by pairs of a condition and a point code. Given a family of tables of size at most the ground-model continuum `μ`, `OCA.One.cliques_for_family` first fixes countably many copies with the same predecessor set. For each table and each condition forcing uncountable chromatic number, some stronger condition forces one of those cliques to meet the named set at unboundedly many indices below `ω₁`. The bound is on the number of tables. Each table may use all the coordinates of the forcing.

## Building and checking

The toolchain and Mathlib are pinned to version 4.36.0. Run the following commands in this directory.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

[Check.lean](Check.lean) prints the two statements and the axiom dependencies of the main results. The proofs use `propext`, `Classical.choice` and `Quot.sound`.

The [OAI](OAI/SOURCE.md) files come from [OpenAI's PartitionConsistency library](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/SetTheory/PartitionConsistency) under [Apache 2.0](LICENSE-OAI). They supply the first-order calculus and the forcing interpretation. The [system](OCA/Final/System.lean) uses the trivial group, giving the full forcing extension.
