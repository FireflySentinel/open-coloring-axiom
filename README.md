# Todorčević's Open Coloring Axiom is consistent with a large continuum

[![Lean](https://github.com/FireflySentinel/open-coloring-axiom/actions/workflows/lean.yml/badge.svg)](https://github.com/FireflySentinel/open-coloring-axiom/actions/workflows/lean.yml)

Qiyuan (Alex) Gu

We prove in ZFC that Todorčević's Open Coloring Axiom is consistent with an arbitrarily large continuum. A countably closed forcing prepares sequences of names for vertices. A ccc forcing then adds cliques on these sequences.

[Paper](paper/oca.pdf) · [LaTeX source](paper/oca.tex) · [Zenodo](https://doi.org/10.5281/zenodo.25229146)

## Lean formalization

[OCA.main_forcing](lean/OCA.lean) proves that every condition forces both the Open Coloring Axiom and $2^{\aleph_0}>\aleph_2$. [OCA.main_consistency](lean/OCA/Main.lean) gives the corresponding relative consistency result over ZF. The [guide to the formalization](lean/README.md) matches the arguments in Sections 2–7 with the Lean files.

```sh
cd lean
lake exe cache get
lake build
lake env lean Check.lean
```
