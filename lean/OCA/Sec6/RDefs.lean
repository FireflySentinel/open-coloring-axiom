import OCA.Sec6.RKer
import OCA.Sec6.Codes

/-!
# Definitions for the witnesses of the second and third kinds (PROOF.md §5 「证明的准备」)

The side conditions `Good2`, the finite free parts `LowLe` and the validity `GProp` of a code of
a color (9).  The question families themselves (`OCA.Sec5.qAntiS`, `OCA.Sec5.qGamS`) are part of
the questions `kinds5` of the setting (`OCA/Sec5/Setting.lean`).
-/

namespace OCA

open Classical Transport

noncomputable section

namespace Sec6

attribute [local instance] wordOrderTop

/-- The side conditions of the second kind: `J ∪ L` is a downward closed part of `D_{<γ}`. -/
def Good2 (γ : Th) (J : Set Node) (G : CCode) : Prop :=
  J ∪ RK.nw J G ⊆ Dlt (γ : WithTop Th) ∧ DownClosed (J ∪ RK.nw J G)

theorem nodes_sub_Jnw (J : Set Node) (G : CCode) : G.nodes ⊆ J ∪ RK.nw J G := fun n hn => by
  by_cases h : n ∈ J
  · exact Or.inl h
  · exact Or.inr ⟨hn, h⟩

/-- Finite free parts with all slots `≤ ζ`. -/
def LowLe (free : Set Node) (ζ : Om1) (p : Sec4.KC) : Prop :=
  p.Fin ∧ p.supp ⊆ free ∧ ∀ τ ∈ p.trip, τ.2.2 ≤ ζ

/-- The property of a `J`-code `W` of the color (9) `Γ(p, F)_j`, below `q`. -/
def GProp {γ β : Th} {J I : Set Node} {G : CCode} (h : RK.Good γ β J I G) (p : Sec4.KC)
    (j : Sec4.Spec (RK.freeN I J G)) (W : CCode) (q : Cond) : Prop :=
  W.dim = G.dim ∧ W.Ctbl ∧ (∀ w ∈ W.words, w.Fin) ∧ W.nodes ⊆ J ∧
  ∀ b : PB γ J, Cle (γ : WithTop Th) b.val.val.1 q → ∀ x : ℕ → PCode, (∀ i, (x i).nodes ⊆ J) →
    b ⊩ (⨅ m : ℕ, ⨆ ρ : LevelStem G.dim m,
      (tupleStemF (fun i => (x i).bits (repB (l := γ) (K := J)).atom) G.dim m ρ).val ⊓
        RK.Gam h p j ρ.toStem) →
    (b.val : PG spec γ) ⊩ (memF wordAtom W (fun i => codeBits (x i))).val

theorem GProp.mono {γ β : Th} {J I : Set Node} {G : CCode} {h : RK.Good γ β J I G}
    {p : Sec4.KC} {j : Sec4.Spec (RK.freeN I J G)} {W : CCode} {q q' : Cond}
    (hW : GProp h p j W q) (hq : Cle (γ : WithTop Th) q' q) : GProp h p j W q' :=
  ⟨hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1, fun b hb => hW.2.2.2.2 b (CLe.trans hb hq)⟩

end Sec6

end

end OCA
