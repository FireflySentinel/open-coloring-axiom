import OCA.Construction.Perm

/-!
# Permutations used by the completion lemma

`Fixes`, `AgreeOn`, and the gluing of permutations along an increasing sequence of cuts (§6.2,
limit cuts; `OCA/Construction/Perm/Extend.lean`).
-/

namespace OCA

namespace Comp

open Classical

noncomputable section

/-- `π` fixes every node of `J`. -/
def Fixes (π : NodeEquiv) (J : Set Node) : Prop := ∀ n ∈ J, π.toEquiv n = n

/-- `π` and `σ` agree on `J`. -/
def AgreeOn (π σ : NodeEquiv) (J : Set Node) : Prop := ∀ n ∈ J, π.toEquiv n = σ.toEquiv n

theorem AgreeOn.mono {π σ : NodeEquiv} {J K : Set Node} (h : AgreeOn π σ K) (hJK : J ⊆ K) :
    AgreeOn π σ J := fun n hn => h n (hJK hn)

theorem AgreeOn.trans {π σ τ : NodeEquiv} {J : Set Node} (h1 : AgreeOn π σ J)
    (h2 : AgreeOn σ τ J) : AgreeOn π τ J := fun n hn => (h1 n hn).trans (h2 n hn)

theorem fixes_refl (J : Set Node) : Fixes NodeEquiv.refl J := fun _ _ => rfl

theorem Fixes.symm {π : NodeEquiv} {J : Set Node} (h : Fixes π J) : Fixes π.symm J := by
  intro n hn
  show π.toEquiv.symm n = n
  rw [Equiv.symm_apply_eq, h n hn]

theorem relab_cle {π : NodeEquiv} (hπ : Relab π) {α : WithTop Th} {p q : Cond} :
    Cle α (p.map π) (q.map π) ↔ Cle α p q :=
  hπ.Cle_iff le_top p q

/-- Gluing admissible permutations along an increasing sequence of cuts (§6.2, limit cuts). -/
theorem relab_glue {I : Set Node} (hI : DownClosed I) (ξ : ℕ → WithTop Th)
    (π : ℕ → NodeEquiv) (hπ : ∀ j, Relab (π j)) (hπI : ∀ j, Fixes (π j) I)
    (hag : ∀ j k, j ≤ k → AgreeOn (π k) (π j) (I ∪ Dlt (ξ j))) :
    ∃ π' : NodeEquiv, Relab π' ∧ Fixes π' I ∧ ∀ j, AgreeOn π' (π j) (I ∪ Dlt (ξ j)) :=
  relab_glue_seq hI ξ π hπ hπI hag

end

end Comp

end OCA
