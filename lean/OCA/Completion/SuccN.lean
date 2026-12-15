import OCA.Completion.SuccGam

/-!
# §6.4: the questions of the second model `N`, and the bound (17)

`k ≤ h^β` is the limit of a sequence in a second countable model `N ∋ M, h, p_β, …` (`stepAt` in
`OCA/Completion/Succ.lean`).  At a later stage `γ` with `J = J^γ_β`, `L = F.nodes ∖ J`:

* `refQ`: the question giving the comparison map `u` fixing `J` with `k|γ ≤ u(h|γ)` (16); it is
  dense by (11) (`ref_dense`);
* `avoid_at`: the tuple `z` of `k` avoids all members of `Γ(p, uF)` for the `p` below `η`, since
  the `B`-codes chosen in `M` name them (`gam_codes`, `Pair.names_Gamma_map`) and are colors of
  `h^β ≥ k`; this is the hypothesis of Lemma 5.1;
* `Bnd τ` is the statement (17) for `τ`; Lemma 5.1 gives some `τ > η` below a strengthening of
  `k|γ` (`exists_bound`), and `tauQ` is the question deciding such a `τ` (`tau_dense`).
-/

namespace OCA

namespace Succ

open Classical Transport

noncomputable section

attribute [local instance] Pair.wordTop

/-! ## The bound (17) -/

section Bound

variable {γ β : Th} {J L : Set Node}

/-- (17) for `τ`: `1_B` forces that every `a ∈ K^u` with `z ∈ P_a^{K^u}(uF)` uses an index in
`[η, τ)`. -/
def Bnd (hβγ : β < γ) (hβ0 : ¬ β.IsZero) (hJd : DownClosed J) (hDJ : Dlt β ⊆ J) (hL : L ⊆ D β)
    (hJL : Disjoint J L) {u : NodeEquiv} (hu : Moves J u) (F : CCode) (z : ℕ → PCode)
    (η τ : Om1) : RO (Pair.PB γ J) :=
  ⨅ a : Pair.KC, ((Pair.Kc (J := J) hβγ L u.toEquiv).inK a ⊓
    Pair.inPa (Pair.Kc (J := J) hβγ L u.toEquiv) F.dim (MvN hβγ hβ0 hJd hDJ hL hJL hu F) a
      (fun i => (z i).bits Pair.pjAtom) ⇨ RO.ofProp (Pair.UsesIn η τ a))

/-- The pair `(q, ∅)`. -/
def pairE {q : Cond} (hq : q ∈ Cs (γ : WithTop Th)) : Pair.PB γ J :=
  ⟨⟨(q, Word.empty), ⟨hq, mem_inS_empty _⟩⟩, by
    show Word.empty.supp ⊆ J
    rw [Word.supp_empty]
    exact Set.empty_subset _⟩

/-- **Lemma 5.1 at `(q, 1_B)`**: if `(q, ∅)` forces the hypothesis of Lemma 5.1, a strengthening of
`q` forces (17) for some `τ > η`. -/
theorem exists_bound {hβγ : β < γ} {hβ0 : ¬ β.IsZero} {hJd : DownClosed J} {hDJ : Dlt β ⊆ J}
    {hL : L ⊆ D β} {hJL : Disjoint J L} {u : NodeEquiv} {hu : Moves J u} {F : CCode}
    {z : ℕ → PCode} (hLc : L.Countable) {q : Cond} (hq : q ∈ Cs (γ : WithTop Th)) {η : Om1}
    (hav : (pairE (J := J) hq) ⊩ Pair.avoidGamma (Pair.Kc (J := J) hβγ L u.toEquiv) F.dim
      (MvN hβγ hβ0 hJd hDJ hL hJL hu F) η (fun i => (z i).bits Pair.pjAtom)) :
    ∃ q', Cle (γ : WithTop Th) q' q ∧ ∃ τ, η < τ ∧
      Pair.condIn γ J q' ≤ Bnd hβγ hβ0 hJd hDJ hL hJL hu F z η τ := by
  obtain ⟨c', hc', τ, hτ, hall⟩ := Pair.lemma_pair_ground (Pair.repB γ J)
    (countablyClosed_C (γ : WithTop Th)) (Pair.LJ_iccc' hJd) hLc
    (Pair.Kc_iccc' hβ0 hJd hDJ u.toEquiv.injective.injOn (hu.LD hL) (hu.disj hJL)) η _ _ hav
  have hc'' : c' ≤ (⟨q, hq⟩ : C γ) := hc'
  refine ⟨c'.val, ⟨c'.mem, hq, hc''⟩, τ, hτ, ?_⟩
  rw [le_iff_forall_forces]
  intro y hy
  refine forces_iInf.2 fun a => ?_
  by_cases ha : Pair.UsesIn η τ a
  · rw [RO.ofProp_pos ha, himp_top]
    exact forces_top _
  · refine forces_himp.2 fun y' hy' hya => ?_
    exfalso
    obtain ⟨y'', hy'', hq''⟩ := Pair.forces_condIn.1 hy y' hy'
    have h1 := hall a ha y'' hq''.2.2 le_top
    exact (hya.mono hy'').not_compl h1

theorem Bnd_mono {hβγ : β < γ} {hβ0 : ¬ β.IsZero} {hJd : DownClosed J} {hDJ : Dlt β ⊆ J}
    {hL : L ⊆ D β} {hJL : Disjoint J L} {u : NodeEquiv} {hu : Moves J u} {F : CCode}
    {z : ℕ → PCode} {η τ : Om1} {q q' : Cond} (hq : Cle (γ : WithTop Th) q' q)
    (h : Pair.condIn γ J q ≤ Bnd hβγ hβ0 hJd hDJ hL hJL hu F z η τ) :
    Pair.condIn γ J q' ≤ Bnd hβγ hβ0 hJd hDJ hL hJL hu F z η τ :=
  (condIn_mono hq).trans h

end Bound

/-! ## Coding tuples and maps by objects -/

/-- The point code of an object. -/
def asP : Comp.Obj → PCode
  | .pcode y => y
  | _ => ⟨∅⟩

/-- The tuple of point codes coded by a list of objects. -/
def tupOf (l : List Comp.Obj) : ℕ → PCode := fun i => asP (l.getD i (Comp.Obj.pcode ⟨∅⟩))

/-- The list coding a tuple of point codes vanishing from `n` on. -/
def tupList (z : ℕ → PCode) (n : ℕ) : List Comp.Obj :=
  (List.range n).map fun i => Comp.Obj.pcode (z i)

theorem tupOf_tupList {z : ℕ → PCode} {n : ℕ} (hz : ∀ i, n ≤ i → z i = ⟨∅⟩) :
    tupOf (tupList z n) = z := by
  funext i
  unfold tupOf tupList
  by_cases hi : i < n
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
    rfl
  · rw [List.getD_eq_default _ _ (by simpa using hi), hz i (not_lt.1 hi)]
    rfl

/-- The permutation coded by an object. -/
def asNE : Comp.Obj → NodeEquiv
  | .any (T := T) x => if h : T = NodeEquiv then cast h x else NodeEquiv.refl
  | _ => NodeEquiv.refl

theorem asNE_any (u : NodeEquiv) : asNE (Comp.Obj.any u) = u := by
  simp [asNE]

/-! ## The question for the comparison map -/

/-- A permutation `u` fixing `J` with `q ≤ u hγ`, unless `q` is incompatible with `hβ`. -/
def refQ (γ : Th) (hγ hβ : Cond) (J : Set Node) : Comp.Question where
  lev := (γ : WithTop Th)
  W := NodeEquiv
  objs u := {Comp.Obj.any u}
  good u := {q | q ∈ Cs (γ : WithTop Th) ∧ ((∀ s, Cle (γ : WithTop Th) s q →
    ¬ Cle (γ : WithTop Th) s hβ) ∨ (Moves J u ∧ Cle (γ : WithTop Th) q (hγ.map u)))}

/-- The family of these questions. -/
def qRef : Comp.QFam
  | [Comp.Obj.lay ℓ, Comp.Obj.cond hγ, Comp.Obj.cond hβ, Comp.Obj.nset J] =>
      WithTop.recTopCoe (Comp.unitQ ⊤ ∅) (fun γ => refQ γ hγ hβ J) ℓ
  | _ => Comp.unitQ ⊤ ∅

section Setting

variable {𝒬 : Set Comp.QFam} (S : Comp.Setting 𝒬)

/-- Below `h^β|γ` there are densely conditions below some `u(h|γ)`, `u` fixing `J^γ_β` (16). -/
theorem ref_dense (hS : S.Shorter) {γ β : Th} (hγM : γ ∈ S.M.lay) (hγα : (γ : WithTop Th) < S.α)
    (hβ : S.IsCut (β : WithTop Th)) :
    (refQ γ (S.h.restrict γ) ((S.hc β).restrict γ) (S.J β ∩ Dlt γ)).Dense := by
  intro q hq
  by_cases hex : ∃ s, Cle (γ : WithTop Th) s q ∧ Cle (γ : WithTop Th) s ((S.hc β).restrict γ)
  · obtain ⟨s, hsq, hsβ⟩ := hex
    have hsβ' : Cle (γ : WithTop Th) s (((S.hc β).restrict γ).map NodeEquiv.refl) := by
      rw [Cond.map_refl]; exact hsβ
    obtain ⟨σ, hσ, hag, r, hrs, hrh⟩ := S.prefix_real hS hγM hγα hβ Relab.refl hsβ'
    exact ⟨r, σ, cleT hrs hsq, ⟨hrs.1, Or.inr ⟨⟨hσ, fun n hn => hag n hn⟩, hrh⟩⟩,
      Set.countable_singleton _⟩
  · push Not at hex
    exact ⟨q, NodeEquiv.refl, Comp.cle_refl hq, ⟨hq, Or.inl hex⟩, Set.countable_singleton _⟩

end Setting

/-! ## The question for `τ` -/

/-- Some `τ > η` with (17), or the decision that no strengthening gives any. -/
def tauQ (γ β : Th) (J : Set Node) (F : CCode) (η : Om1) (u : NodeEquiv) (z : ℕ → PCode) :
    Comp.Question where
  lev := (γ : WithTop Th)
  W := Om1
  objs τ := {Comp.Obj.om τ}
  good τ := {q | q ∈ Cs (γ : WithTop Th) ∧
    ∀ (hβγ : β < γ) (hβ0 : ¬ β.IsZero) (hJd : DownClosed J) (hDJ : Dlt β ⊆ J)
      (hL : F.nodes \ J ⊆ D β) (hJL : Disjoint J (F.nodes \ J)) (hu : Moves J u),
      (η < τ ∧ Pair.condIn γ J q ≤ Bnd hβγ hβ0 hJd hDJ hL hJL hu F z η τ) ∨
        ∀ q', Cle (γ : WithTop Th) q' q → ∀ τ', η < τ' →
          ¬ Pair.condIn γ J q' ≤ Bnd hβγ hβ0 hJd hDJ hL hJL hu F z η τ'}

/-- The family of these questions: the parameters are `γ, β, J, F, η, u` and the tuple `z`. -/
def qTau : Comp.QFam
  | Comp.Obj.lay ℓ :: Comp.Obj.lay b :: Comp.Obj.nset J :: Comp.Obj.ccode F :: Comp.Obj.om η ::
      o :: l => WithTop.recTopCoe (Comp.unitQ ⊤ ∅) (fun γ => WithTop.recTopCoe (Comp.unitQ ⊤ ∅)
        (fun β => tauQ γ β J F η (asNE o) (tupOf l)) b) ℓ
  | _ => Comp.unitQ ⊤ ∅

theorem tau_dense (γ β : Th) (J : Set Node) (F : CCode) (η : Om1) (u : NodeEquiv)
    (z : ℕ → PCode) : (tauQ γ β J F η u z).Dense := by
  intro q hq
  by_cases hall : ∃ (hβγ : β < γ) (hβ0 : ¬ β.IsZero) (hJd : DownClosed J) (hDJ : Dlt β ⊆ J)
      (hL : F.nodes \ J ⊆ D β) (hJL : Disjoint J (F.nodes \ J)) (hu : Moves J u),
      ∃ q', Cle (γ : WithTop Th) q' q ∧ ∃ τ, η < τ ∧
        Pair.condIn γ J q' ≤ Bnd hβγ hβ0 hJd hDJ hL hJL hu F z η τ
  · obtain ⟨_, _, _, _, _, _, _, q', hq', τ, hτ, hle⟩ := hall
    exact ⟨q', τ, hq', ⟨hq'.1, fun _ _ _ _ _ _ _ => Or.inl ⟨hτ, hle⟩⟩,
      Set.countable_singleton _⟩
  · push Not at hall
    exact ⟨q, η, Comp.cle_refl hq, ⟨hq, fun h1 h2 h3 h4 h5 h6 h7 =>
      Or.inr fun q' hq' τ' hτ' => hall h1 h2 h3 h4 h5 h6 h7 q' hq' τ' hτ'⟩,
      Set.countable_singleton _⟩

/-- The questions of the second model. -/
def nKinds : Set Comp.QFam := Comp.kindsH ∪ {qRef, qTau}

theorem nKinds_countable : nKinds.Countable :=
  ((((Set.finite_singleton _).insert _).insert _).countable.union
    ((Set.finite_singleton _).insert _).countable)

end

end Succ

end OCA
