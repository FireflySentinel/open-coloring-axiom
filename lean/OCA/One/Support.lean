import OCA.One.Closure
import OCA.Construction.Layers

/-!
# §7. Supports of preparation conditions and closure under copies
-/

namespace OCA

open Cardinal

noncomputable section

namespace One

/-- Sets of nodes containing all copies of their positive-stage nodes. -/
def CopyClosed (J : Set Node) : Prop :=
  ∀ (γ : Th) (j : Dl) (i i' : Om1), Node.node γ j i ∈ J → Node.node γ j i' ∈ J

/-! ## Elementary facts -/

theorem cle_trans {α : WithTop Th} {a b c : Cond} (h1 : Cle α a b) (h2 : Cle α b c) :
    Cle α a c := CLe.trans h1 h2

theorem cle_refl {α : WithTop Th} {a : Cond} (ha : a ∈ Cs α) : Cle α a a := CLe.refl ha

theorem cle_mem_left {α : WithTop Th} {a b : Cond} (h : Cle α a b) : a ∈ Cs α := h.1

theorem cle_mem_right {α : WithTop Th} {a b : Cond} (h : Cle α a b) : b ∈ Cs α := h.2.1

theorem cle_of_le {α : WithTop Th} {a b : C α} (h : a ≤ b) : Cle α a.val b.val :=
  ⟨a.mem, b.mem, h⟩

theorem le_of_cle {α : WithTop Th} {a b : C α} (h : Cle α a.val b.val) : a ≤ b := by
  have e1 : (⟨a.val, h.1⟩ : C α) = a := rfl
  have e2 : (⟨b.val, h.2.1⟩ : C α) = b := rfl
  have := h.2.2
  rwa [e1, e2] at this

theorem restrict_of_lt' {p : Cond} {α ξ : Th} (h : ξ < α) : p.restrict α ξ = p ξ := ite_eq_left h

theorem restrict_of_not_lt' {p : Cond} {α ξ : Th} (h : ¬ ξ < α) :
    p.restrict α ξ = Datum.empty := ite_eq_right h

theorem restrict_eq_self_of_supp {α : Th} {p : Cond} (hp : p.supp ⊆ Set.Iio α) :
    p.restrict α = p := by
  funext ξ
  by_cases h : ξ < α
  · exact restrict_of_lt' h
  · rw [restrict_of_not_lt' h]
    by_contra hne
    exact h (hp (Ne.symm hne))

theorem Dlt_mono' {β α : WithTop Th} (h : β ≤ α) : Dlt β ⊆ Dlt α := by
  rintro n ⟨η, hη, hn⟩
  exact ⟨η, lt_of_lt_of_le hη h, hn⟩

theorem mem_D_layer {ξ : Th} {n : Node} (hn : n ∈ D ξ) : n.layer = ξ :=
  layer_of_mem_spec_nodes hn

theorem mem_D_pred {ξ : Th} {n : Node} (hn : n ∈ D ξ) : n.pred ⊆ Dlt ξ :=
  pred_subset_of_mem_spec_nodes hn

theorem mem_D_copy {ξ γ : Th} {j : Dl} {i i' : Om1} (hn : Node.node γ j i ∈ D ξ) :
    Node.node γ j i' ∈ D ξ := by
  show Node.node γ j i' ∈ (spec ξ).nodes
  have hn' : Node.node γ j i ∈ (spec ξ).nodes := hn
  rw [spec_nodes, layerNodes] at hn' ⊢
  split_ifs at hn' ⊢ with hξ
  · obtain ⟨k, hk⟩ := hn'
    cases hk
  · obtain ⟨j', i'', h, hj⟩ := hn'
    cases h
    exact ⟨j, i', rfl, hj⟩

theorem mem_D_node {ξ : Th} (hξ : ¬ ξ.IsZero) {A : Set Node} (hAD : A ⊆ Dlt ξ)
    (hAd : DownClosed A) (hA : #A ≤ μc) (i : Om1) :
    Node.node ξ (predEnc ⟨A, hA⟩) i ∈ D ξ := by
  show _ ∈ (spec ξ).nodes
  rw [spec_nodes, layerNodes, ite_eq_right hξ]
  exact ⟨predEnc ⟨A, hA⟩, i, rfl, ⟨_, rfl⟩, by rw [predDec_predEnc]; exact hAD,
    by rw [predDec_predEnc]; exact hAd⟩

theorem pred_node_enc {ξ : Th} {A : Set Node} (hA : #A ≤ μc) (i : Om1) :
    (Node.node ξ (predEnc ⟨A, hA⟩) i).pred = A := predDec_predEnc ⟨A, hA⟩

theorem Dlt_layer {α : WithTop Th} {n : Node} (hn : n ∈ Dlt α) : (n.layer : WithTop Th) < α := by
  obtain ⟨η, hη, hnη⟩ := hn
  rw [mem_D_layer hnη]
  exact hη

theorem mem_D_of_Dlt {α : WithTop Th} {n : Node} (hn : n ∈ Dlt α) : n ∈ D n.layer := by
  obtain ⟨η, -, hnη⟩ := hn
  rw [mem_D_layer hnη]
  exact hnη

/-- The nodes of the entry of a condition at the stage `ξ` lie in `D_{≤ξ}`. -/
theorem datum_nodes_sub {α : WithTop Th} {p : Cond} (hp : p ∈ Cs α) (ξ : Th) :
    (p ξ).nodes ⊆ D ξ ∪ Dlt ξ := by
  by_cases hξ : ξ.IsZero
  · rw [Cset.eq_empty_of_isZero hp hξ, datum_nodes_empty]
    exact Set.empty_subset _
  by_cases hξα : (ξ : WithTop Th) < α
  · obtain ⟨hlist, hseq, hcol⟩ := Cset.nodes_pos hp hξα hξ
    rintro n ((hn | hn) | hn)
    · exact Or.inl (hlist hn)
    · obtain ⟨y, ⟨t, ζ, hy⟩, hny⟩ := Set.mem_iUnion₂.1 hn
      exact Or.inr ((hseq t ζ y hy).2.2.2 hny)
    · obtain ⟨F, hF, hnF⟩ := Set.mem_iUnion₂.1 hn
      exact Or.inr ((hcol F hF).2 hnF)
  · rw [hp.2.1 ξ hξα, datum_nodes_empty]
    exact Set.empty_subset _

/-- The nodes of a condition of `C_α` lie in `D_{<α}`. -/
theorem cond_nodes_sub {α : WithTop Th} {p : Cond} (hp : p ∈ Cs α) : p.nodes ⊆ Dlt α := by
  intro n hn
  obtain ⟨ξ, hξ⟩ := Set.mem_iUnion.1 hn
  by_cases hξα : (ξ : WithTop Th) < α
  · rcases datum_nodes_sub hp ξ hξ with h | h
    · exact ⟨ξ, hξα, h⟩
    · exact Dlt_mono' hξα.le h
  · rw [hp.2.1 ξ hξα, datum_nodes_empty] at hξ
    exact hξ.elim

/-- The support of a condition of `C_α` lies below `α`. -/
theorem cond_supp_sub {α : Th} {p : Cond} (hp : p ∈ Cs α) : p.supp ⊆ Set.Iio α := by
  intro ξ hξ
  by_contra h
  exact hξ (hp.2.1 ξ fun h' => h (WithTop.coe_lt_coe.1 h'))

/-- A condition of `C_θ` with support below `κ` is a condition of `C_κ`. -/
theorem mem_Cs_of_supp {κ : Th} {p : Cond} (hp : p ∈ Cs ⊤) (hs : p.supp ⊆ Set.Iio κ) :
    p ∈ Cs κ := by
  have h := restrict_mem_Cset (β := κ) hp le_top
  rwa [restrict_eq_self_of_supp hs] at h

end One

end

end OCA
