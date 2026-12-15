import OCA.Sec5.Legal
import OCA.Sec5.Merge
import OCA.Sec5.Clean

/-!
# Facts about the cuts `h^ℓ` used by the steps of §5

* the data of `h^ℓ` at a layer are the cuts of the data of `h`;
* the nodes of `M` in side items: items of `M` are allowed, their cleaned and normalized versions
  lie in `M`;
* a condition below `u` satisfies rule 1 for the side items of `u` (`rule1_of_cle`);
* permutations fixing the nodes of a datum fix it.
-/

namespace OCA

open Classical Cardinal

noncomputable section

namespace Sec5

/-! ## Forcing statements -/

theorem mem_forcedOne_of_forces {γ : Th} {φ : RO (PG (Layers.Hs γ) γ)} {c : Cond}
    (hc : c ∈ Cset (Layers.Hs γ) γ)
    (h : (⟨c, hc⟩ : CT (Layers.Hs γ) γ) ⊩ forcedOneRO (Layers.Hs γ) γ φ) :
    c ∈ forcedOne (Layers.Hs γ) γ φ := by
  refine forcedOne_of_dense hc fun c' hc' => ?_
  obtain ⟨c'', hc''c', t, ht, hc''t⟩ := h ⟨c', hc'.1⟩ hc'.2.2
  exact ⟨c''.val, ⟨c''.mem, hc'.1, hc''c'⟩, Layers.forcedOne_mono c''.mem t.mem hc''t ht⟩

theorem forcedOne_of_cle {γ : Th} {φ : RO (PG (Layers.Hs γ) γ)} {c d : Cond} (h : Cle γ c d)
    (hd : d ∈ forcedOne (Layers.Hs γ) γ φ) : c ∈ forcedOne (Layers.Hs γ) γ φ := by
  obtain ⟨hc, hd', hle⟩ := (CLe_congr (agree_Hs γ) c d).2 h
  exact Layers.forcedOne_mono hc hd' hle hd

/-- Rule 1 for the side items of `u` holds below every `q ≤ u`. -/
theorem rule1_of_cle {α : WithTop Th} {q u : Cond} (h : Cle α q u) {γ : Th} (hγ : γ.IsT)
    (hγα : (γ : WithTop Th) < α) {s : SideItem} (hs : s ∈ (u γ).t.side) {ξs : ℕ → Om1}
    (hN : NewSlots (q γ).t (u γ).t s.d s.par ξs) :
    q.restrict γ ∈ forcedOne (Layers.Hs γ) γ
      (memF wordAtom s.F (fun i => codeBits (tupleCodes (q γ).t s.par ξs i))).valᶜ :=
  mem_forcedOne_of_forces _ (Layers.T.avoid hγ hγα h.1 (Rle_of_CLe h) hs hN)

/-! ## Nodes of conditions -/

theorem nodes_subset_Dlt {α : WithTop Th} {p : Cond} (hp : p ∈ Cs α) : p.nodes ⊆ Dlt α := by
  have h := cut_nodes hp (Dlt_downClosed α)
  rwa [cut_eq_self hp subset_rfl] at h

theorem map_eq_self_of_mem {α : WithTop Th} {p : Cond} (hp : p ∈ Cs α) {π : NodeEquiv}
    {J : Set Node} (hJ : Dlt α ⊆ J) (hπ : Fixes π J) : p.map π = p :=
  Cond.map_eq_self hp.1 fun n hn => hπ n (hJ (nodes_subset_Dlt hp hn))

/-- The parents of a `T` layer are parent nodes. -/
theorem isParent_of_mem_D_T {β : Th} (hβ : β.IsT) {t : Node} (ht : t ∈ D β) : t.IsParent := by
  obtain ⟨j, i, τ, rfl, -, -⟩ := Layers.mem_D_T hβ ht
  trivial

theorem not_isR_of_isParent {n : Node} (h : n.IsParent) : ¬ n.IsRNode := by
  cases n <;> simp_all [Node.IsParent, Node.IsRNode]

theorem not_isCohen_of_isParent {n : Node} (h : n.IsParent) : ¬ n.IsCohen := by
  cases n <;> simp_all [Node.IsParent, Node.IsCohen]

theorem dopItems_countable' (s : SideItem) : (dopItems s).Countable := by
  refine (Set.countable_iUnion fun e : Finset ℕ =>
    Set.countable_range fun στ : FStem (s.d \ e) × FStem (s.d \ e) =>
      (⟨e, s.par, .dop s.F e στ.1.toStem στ.2.toStem⟩ : SideItem)).mono ?_
  rintro s' ⟨e, σ, τ, rfl⟩
  exact Set.mem_iUnion.2 ⟨e, ⟨(σ, τ), rfl⟩⟩

theorem itemObjs_countable (s : SideItem) : (itemObjs s).Countable :=
  (((Set.countable_range _).union (Set.countable_singleton _)).union
    ((dopItems_countable' s).image _)).union ((Set.countable_singleton _).insert _)

namespace Setting

variable {𝒬 : Set QFam} (S : Setting 𝒬)

/-! ## The data of `h^ℓ` -/

theorem hc_t (ℓ : WithTop Th) (ξ : Th) : (S.hc ℓ ξ).t = (S.h ξ).t.cut (S.J ℓ) := by
  show (Cond.cut S.h (S.J ℓ) ξ).t = _
  by_cases he : S.h ξ = LDatum.empty
  · simp only [Cond.cut, if_pos he]
    rw [he]
    exact TData.ext' (by simp [TData.cut, LDatum.empty, TData.empty]) rfl
      (fun _ _ => by simp [TData.cut, LDatum.empty, TData.empty])
      (by ext s; simp [TData.cut, LDatum.empty, TData.empty])
  · simp only [Cond.cut, if_neg he]

theorem hc_r (ℓ : WithTop Th) (ξ : Th) : (S.hc ℓ ξ).r = (S.h ξ).r.cut (S.J ℓ) := by
  show (Cond.cut S.h (S.J ℓ) ξ).r = _
  by_cases he : S.h ξ = LDatum.empty
  · simp only [Cond.cut, if_pos he]
    rw [he]
    exact RData.ext' (by simp [RData.cut, LDatum.empty, RData.empty]) rfl
      (fun _ _ => by simp [RData.cut, LDatum.empty, RData.empty])
  · simp only [Cond.cut, if_neg he]

/-- `J_{β+1}` and `J_β` agree outside `D(β)`. -/
theorem J_succ_iff {β ξ : Th} (hξ : ξ ≠ β) {n : Node} (hn : n ∈ D ξ) :
    n ∈ S.J (β.succ : WithTop Th) ↔ n ∈ S.J β := by
  constructor
  · rintro (h | ⟨η, hη, hnη⟩)
    · exact Or.inl h
    · right
      have h1 := layer_of_mem_D hnη
      have h2 := layer_of_mem_D hn
      have hηξ : η = ξ := h1.symm.trans h2
      subst hηξ
      refine ⟨η, ?_, hnη⟩
      have := Th.lt_succ_iff.1 (Th.coe_lt_coe.1 hη)
      exact Th.coe_lt_coe.2 (lt_of_le_of_ne this hξ)
  · intro h
    exact S.J_mono (Th.coe_le_coe.2 (Th.lt_succ β).le) h

/-! ## Side items of `M` -/

theorem item_mem_of_h {ξ : Th} {s : SideItem} (hs : s ∈ (S.h ξ).t.side) : s ∈ S.M.items := by
  have hne : S.h ξ ≠ LDatum.empty := by
    intro he
    rw [he] at hs
    exact hs
  have hξα := (S.h_supp hne).2
  by_cases hT : ξ.IsT
  · rw [(S.h_T hT hξα (S.h_supp hne).1).2.2.1] at hs
    exact hs.1
  · exfalso
    have hl := S.h_mem.2.2 ξ hξα
    by_cases hR : ξ.IsR
    · rw [Layers.spec_legal_R hR] at hl
      rw [hl.2.1] at hs
      exact hs
    · rw [Layers.spec_legal, if_neg hT, if_neg hR] at hl
      rw [hl.2] at hs
      exact hs

theorem item_objs_mem {s : SideItem} (hs : s ∈ S.M.items) {o : Obj} (ho : o ∈ itemObjs s) :
    o ∈ S.M.carrier :=
  S.M.mem_of_sk (f := skSyntax) (mem_allSk_basic (by simp [basicSk])) (xs := [Obj.item s])
    (S.M.mem1 hs) (by simp only [skSyntax]; exact ctblPart_countable _)
    (by simp only [skSyntax, ctblPart_eq (itemObjs_countable s)]; exact ho)

theorem cleanItem_mem {s : SideItem} (hs : s ∈ S.M.items) : cleanItem s ∈ S.M.items :=
  S.item_objs_mem hs (Or.inr (Set.mem_insert _ _))

theorem normItem_mem {s : SideItem} (hs : s ∈ S.M.items) : normItem s ∈ S.M.items :=
  S.item_objs_mem hs (Or.inr (Set.mem_insert_of_mem _ rfl))

end Setting

end Sec5

end

end OCA
