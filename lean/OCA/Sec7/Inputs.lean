import OCA.Sec7.Closure
import OCA.Construction.Perm.Action
import OCA.Lemma7

/-!
# PROOF.md §7: the facts proved elsewhere that the proof of §7 uses

`Inputs Aut` collects the statements about the construction (unfolding of `spec`, restriction and
splicing of conditions, Lemma 1, the action of admissible permutations `Aut`, Lemma 6) that are
proved in other files.  The files of §7 are written against this structure; `OCA.Sec7.Link`
instantiates it.
-/

namespace OCA

open Cardinal

noncomputable section

namespace Sec7

/-- The statements used by §7, proved in other files. -/
structure Inputs (Aut : NodeEquiv → Prop) : Prop where
  /-- The nodes of `D(ξ)` lie at the layer `ξ`. -/
  mem_D_layer : ∀ {ξ : Th} {n : Node}, n ∈ D ξ → n.layer = ξ
  /-- Layer `0` consists of the Cohen nodes. -/
  D_cohen : ∀ i : Dl, Node.cohen i ∈ D Th.zero
  /-- Every included type at a `T` layer has its parent nodes. -/
  D_parent : ∀ {γ : Th} {j : Dl} {τ : TypeData}, γ.IsT → typeDec j = some τ →
    Included spec γ τ → ∀ i, Node.parent γ j i ∈ D γ
  /-- Every parent node has its `R` children. -/
  D_rnode : ∀ {γ : Th} {j i : Dl}, γ.IsT → Node.parent γ j i ∈ D γ →
    ∀ k, Node.rnode γ j i k ∈ D γ.succ
  /-- The predecessors of a node are nodes. -/
  pred_D : ∀ {ξ : Th} {n : Node}, n ∈ D ξ → n.pred ⊆ Dlt ⊤
  /-- The nodes written in a condition are nodes. -/
  nodes_actual : ∀ {p : Cond}, p ∈ Cs ⊤ → p.nodes ⊆ Dlt ⊤
  /-- `C_κ ⊆ C_θ`. -/
  Cs_top : ∀ {κ : Th} {p : Cond}, p ∈ Cs κ → p ∈ Cs ⊤
  /-- The order of `C_κ` is the restriction of that of `C_θ`. -/
  Cle_top : ∀ {κ : Th} {q p : Cond}, Cle κ q p → Cle ⊤ q p
  /-- Restriction maps `C_θ` into `C_κ`. -/
  restrict_mem : ∀ {κ : Th} {p : Cond}, p ∈ Cs ⊤ → p.restrict κ ∈ Cs κ
  /-- Restriction is monotone. -/
  restrict_mono : ∀ {κ : Th} {q p : Cond}, Cle ⊤ q p → Cle κ (q.restrict κ) (p.restrict κ)
  /-- A condition is stronger than its restriction. -/
  le_restrict : ∀ {κ : Th} {p : Cond}, p ∈ Cs ⊤ → Cle ⊤ p (p.restrict κ)
  /-- Initial segments are complete: a strengthening of the prefix can replace it. -/
  splice : ∀ {κ : Th} {q p : Cond}, p ∈ Cs ⊤ → Cle κ q (p.restrict κ) →
    Cle ⊤ (q.splice p κ) q ∧ Cle ⊤ (q.splice p κ) p
  /-- A stronger condition forces more words legal. -/
  Sok_mono : ∀ {α : WithTop Th} {q p : Cond} {s : Word}, Cle α q p → p ∈ Sok α s → q ∈ Sok α s
  /-- Lemma 1, first part. -/
  lemma1_restrict : ∀ {α : WithTop Th} {J : Set Node}, J ⊆ Dlt α → DownClosed J →
    ∀ {p : Cond}, p ∈ Cs α → ∀ {w : Word}, p ∈ Sok α w → p ∈ Sok α (w.restrict J)
  /-- Lemma 1, the reduction. -/
  lemma1_reduction : ∀ {α : WithTop Th} {J : Set Node}, J ⊆ Dlt α → DownClosed J →
    ∀ {p : Cond}, p ∈ Cs α → ∀ {w v : Word}, p ∈ Sok α w → p ∈ Sok α v → v.supp ⊆ J →
      v ≤ w.restrict J → p ∈ Sok α (v.merge w) ∧ v.merge w ≤ v ∧ v.merge w ≤ w
  /-- A permutation fixing the nodes of a condition fixes the condition. -/
  cond_map_eq_self : ∀ {π : NodeEquiv} {p : Cond}, p.Small → (∀ n ∈ p.nodes, π.toEquiv n = n) →
    p.map π = p
  /-- Admissible permutations are closed under inverses. -/
  aut_symm : ∀ {π : NodeEquiv}, Aut π → Aut π.symm
  /-- An admissible permutation acts on `C_α * S_α` by an order automorphism. -/
  aut_PG : ∀ {π : NodeEquiv}, Aut π → ∀ α : Th,
    ∃ f : PG spec α ≃o PG spec α, ∀ x, (f x).val = (x.val.1.map π, x.val.2.map π)
  /-- Lemma 6 for the cut `0` (ground form): below `h^0` every condition is compatible with the
  image of the starting condition under an admissible permutation fixing `I`. -/
  lemma6 : ∀ {α : Th} {I : Set Node}, I ⊆ Dlt α → DownClosed I → #I ≤ μc →
    ∀ {p : Cond}, p ∈ Cs α → ∃ h0 ∈ Cs α, h0.nodes ⊆ I ∧ ∀ q, Cle α q h0 →
      ∃ π, Aut π ∧ (∀ n ∈ I, π.toEquiv n = n) ∧ ∃ r, Cle α r q ∧ Cle α r (p.map π)

end Sec7

end

end OCA
