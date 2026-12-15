import OCA.Completion.SuccCmp
import OCA.Pair.Perm

/-!
# §6.1, second kind of witness: the `B`-codes of the families `Γ(p, F)`

For a color `F` and a downward closed `J ⊇ D_{<β}` with `L = F.nodes ∖ J ⊆ D(β)`, read `F` in the
clique product over `B = S[J]` with the factors of `L` at themselves (`Kc L id`, `boxId`).  A code
`W` *names* the member `j` of `Γ(p, F)` below `q` (`NamesGam`) if it is a color on `J` of the arity
of `F` with the same points below `q`.  The question `gamQ γ β J F ζ` asks for codes naming all
members of `Γ(p, F)` for all finite `p` on `L` with indices at most `ζ`; it is dense
(`gam_dense`) by `Pair.exists_tree_codes` (the ccc of `S[J]`, the countable closure of `C_γ` and the
independence of the members, `Pair.gamma_indep`).  The bound `ζ` is a parameter because the
families `Γ(p, F)` are chosen in `M` without reference to `η = M ∩ ω₁`.
`gam_codes`: for all `p` with indices below `η` the codes lie in `M` and name the members below
`h|γ`.
-/

namespace OCA

namespace Succ

open Classical Transport

noncomputable section

attribute [local instance] Pair.wordTop

/-! ## Finite parts with bounded indices -/

/-- `p` is a finite part on `L` with all indices at most `ζ`. -/
def LowLe (L : Set Node) (ζ : Om1) (p : Pair.KC) : Prop :=
  p.Fin ∧ p.supp ⊆ L ∧ ∀ τ ∈ p.pairs, τ.2 ≤ ζ

theorem countable_lowLe {L : Set Node} (hLc : L.Countable) (ζ : Om1) :
    {p : Pair.KC | LowLe L ζ p}.Countable := by
  obtain ⟨ζ', hζ'⟩ := Om1.exists_gt (Set.countable_singleton ζ)
  exact (Pair.countable_lowRoots hLc ζ').mono fun p hp =>
    show Pair.LowRoot L ζ' p from
      ⟨hp.1, hp.2.1, fun τ hτ => lt_of_le_of_lt (hp.2.2 τ hτ) (hζ' ζ rfl)⟩

theorem lowLe_empty (L : Set Node) (ζ : Om1) : LowLe L ζ Pair.KC.empty := by
  refine ⟨by simp [Pair.KC.Fin, Pair.KC.empty], fun t ht => (ht rfl).elim, fun τ hτ => ?_⟩
  exact absurd hτ (Finset.notMem_empty _)

theorem exists_lowLe {L : Set Node} {η : Om1} (h0 : Om1.zero < η) {p : Pair.KC}
    (hp : Pair.LowRoot L η p) : ∃ ζ < η, LowLe L ζ p := by
  have hfin : (Prod.snd '' p.pairs).Finite := (Pair.KC.Fin.pairs_finite hp.1).image _
  by_cases he : (Prod.snd '' p.pairs).Nonempty
  · obtain ⟨m, hm, hmax⟩ := Set.exists_max_image _ id hfin he
    obtain ⟨τ, hτ, rfl⟩ := hm
    exact ⟨τ.2, hp.2.2 τ hτ, hp.1, hp.2.1, fun τ' hτ' => hmax _ ⟨τ', hτ', rfl⟩⟩
  · exact ⟨Om1.zero, h0, hp.1, hp.2.1, fun τ hτ => (he ⟨_, τ, hτ, rfl⟩).elim⟩

/-! ## Codes naming the members of `Γ(p, F)` -/

section Names

variable {γ β : Th} {J : Set Node}

/-- The box values of `F` in `B * K`, the factors of `L` at themselves. -/
def boxId {L : Set Node} (hβγ : β < γ) (hβ0 : ¬ β.IsZero) (hJd : DownClosed J) (hDJ : Dlt β ⊆ J)
    (hL : L ⊆ D β) (hJL : Disjoint J L) (F : CCode) :
    Stem → RO (Pair.BK (Pair.Kc (J := J) hβγ L id)) :=
  Pair.boxK hβ0 hDJ (Set.injOn_id L) (by rw [Set.image_id]; exact hL) hJd
    (by rw [Set.image_id]; exact hJL) F

/-- `W` is a color on `J` of the arity of `F`, naming below `q` the member `j` of `Γ(p, F)`. -/
structure NamesGam {L : Set Node} (hβγ : β < γ) (hβ0 : ¬ β.IsZero) (hJd : DownClosed J)
    (hDJ : Dlt β ⊆ J) (hL : L ⊆ D β) (hJL : Disjoint J L) (F W : CCode) (q : Cond)
    (p : Pair.KC) (j : Pair.Spec L) : Prop where
  dim : W.dim = F.dim
  nodes : W.nodes ⊆ J
  ctbl : W.Ctbl
  fin : ∀ w ∈ W.words, w.Fin
  names : ∀ x : ℕ → Bits (Pair.PB γ J), Pair.condIn γ J q ⊓ (memF Pair.pjAtom W x).val =
    Pair.condIn γ J q ⊓ Pair.memB F.dim (Pair.Gamma (Pair.Kc (J := J) hβγ L id) F.dim
      (boxId hβγ hβ0 hJd hDJ hL hJL F) p j) x

theorem inf_eq_of_le {P : Type} [Preorder P] {a b c d : RO P} (h : a ⊓ c = a ⊓ d) (hba : b ≤ a) :
    b ⊓ c = b ⊓ d := by
  rw [← inf_eq_left.2 hba, inf_assoc, h, ← inf_assoc]

theorem condIn_mono {q q' : Cond} (h : Cle (γ : WithTop Th) q' q) :
    Pair.condIn γ J q' ≤ Pair.condIn γ J q := by
  rw [le_iff_forall_forces]
  intro z hz
  refine Pair.forces_condIn.2 fun z₁ hz₁ => ?_
  obtain ⟨z₂, hz₂, h2⟩ := Pair.forces_condIn.1 hz z₁ hz₁
  exact ⟨z₂, hz₂, cleT h2 h⟩

theorem NamesGam.mono {L : Set Node} {hβγ : β < γ} {hβ0 : ¬ β.IsZero} {hJd : DownClosed J}
    {hDJ : Dlt β ⊆ J} {hL : L ⊆ D β} {hJL : Disjoint J L} {F W : CCode} {q q' : Cond}
    {p : Pair.KC} {j : Pair.Spec L} (h : NamesGam hβγ hβ0 hJd hDJ hL hJL F W q p j)
    (hq : Cle (γ : WithTop Th) q' q) : NamesGam hβγ hβ0 hJd hDJ hL hJL F W q' p j :=
  ⟨h.dim, h.nodes, h.ctbl, h.fin, fun x => inf_eq_of_le (h.names x) (condIn_mono hq)⟩

/-- Equality below all pairs with first component below `q` is equality below `⟦q ∈ H⟧`. -/
theorem condIn_inf_eq {q : Cond} {a b : RO (Pair.PB γ J)}
    (h : ∀ z : Pair.PB γ J, Cle (γ : WithTop Th) z.val.val.1 q → ι z ⊓ a = ι z ⊓ b) :
    Pair.condIn γ J q ⊓ a = Pair.condIn γ J q ⊓ b := by
  have key : ∀ a b : RO (Pair.PB γ J),
      (∀ z : Pair.PB γ J, Cle (γ : WithTop Th) z.val.val.1 q → ι z ⊓ a = ι z ⊓ b) →
      Pair.condIn γ J q ⊓ a ≤ Pair.condIn γ J q ⊓ b := by
    intro a b h
    rw [le_iff_forall_forces]
    intro y hy
    obtain ⟨hc, ha⟩ := forces_inf.1 hy
    refine forces_inf.2 ⟨hc, forces_of_dense fun z hz => ?_⟩
    obtain ⟨z', hz', hq⟩ := Pair.forces_condIn.1 hc z hz
    refine ⟨z', hz', ?_⟩
    have h1 : z' ⊩ ι z' ⊓ a := forces_inf.2 ⟨forces_ι z', ha.mono (hz'.trans hz)⟩
    rw [h z' hq] at h1
    exact (forces_inf.1 h1).2
  exact le_antisymm (key a b h) (key b a fun z hz => (h z hz).symm)

end Names

/-! ## The question -/

/-- Codes for all members of `Γ(p, F)` for all `p` with indices at most `ζ`. -/
def gamQ (γ β : Th) (J : Set Node) (F : CCode) (ζ : Om1) : Comp.Question where
  lev := (γ : WithTop Th)
  W := Pair.KC → Pair.Spec (F.nodes \ J) → CCode
  objs W := ⋃ p ∈ {p | LowLe (F.nodes \ J) ζ p}, Set.range fun j => Comp.Obj.ccode (W p j)
  good W := {q | q ∈ Cs (γ : WithTop Th) ∧
    ∀ (hβγ : β < γ) (hβ0 : ¬ β.IsZero) (hJd : DownClosed J) (hDJ : Dlt β ⊆ J)
      (hL : F.nodes \ J ⊆ D β) (hJL : Disjoint J (F.nodes \ J)),
      ∀ p, LowLe (F.nodes \ J) ζ p → ∀ j, NamesGam hβγ hβ0 hJd hDJ hL hJL F (W p j) q p j}

/-- The family of these questions. -/
def qGam : Comp.QFam
  | [Comp.Obj.lay ℓ, Comp.Obj.lay b, Comp.Obj.nset J, Comp.Obj.ccode F, Comp.Obj.om ζ] =>
      WithTop.recTopCoe (Comp.unitQ ⊤ ∅)
        (fun γ => WithTop.recTopCoe (Comp.unitQ ⊤ ∅) (fun β => gamQ γ β J F ζ) b) ℓ
  | _ => Comp.unitQ ⊤ ∅

theorem qGam_apply (γ β : Th) (J : Set Node) (F : CCode) (ζ : Om1) :
    qGam [Comp.Obj.lay (γ : WithTop Th), Comp.Obj.lay (β : WithTop Th), Comp.Obj.nset J,
      Comp.Obj.ccode F, Comp.Obj.om ζ] = gamQ γ β J F ζ := rfl

theorem spec_countable {L : Set Node} (hLc : L.Countable) : Countable (Pair.Spec L) := by
  have : Countable ↥L := hLc.to_subtype
  infer_instance

theorem gam_dense {γ β : Th} {J : Set Node} {F : CCode} (hLc : (F.nodes \ J).Countable)
    (ζ : Om1) : (gamQ γ β J F ζ).Dense := by
  intro q hq
  set L := F.nodes \ J with hLdef
  have hobjs : ∀ W : Pair.KC → Pair.Spec L → CCode,
      (⋃ p ∈ {p | LowLe L ζ p}, Set.range fun j => Comp.Obj.ccode (W p j)).Countable := by
    intro W
    have := spec_countable hLc
    exact (countable_lowLe hLc ζ).biUnion fun p _ => Set.countable_range _
  by_cases hall : β < γ ∧ ¬ β.IsZero ∧ DownClosed J ∧ Dlt β ⊆ J ∧ L ⊆ D β ∧ Disjoint J L
  swap
  · refine ⟨q, fun _ _ => ColorCode.tree ∅ ∅, Comp.cle_refl hq, ⟨hq, ?_⟩, hobjs _⟩
    intro h1 h2 h3 h4 h5 h6
    exact (hall ⟨h1, h2, h3, h4, h5, h6⟩).elim
  obtain ⟨hβγ, hβ0, hJd, hDJ, hL, hJL⟩ := hall
  -- enumerate the pairs `(p, j)`
  let I : Type := {p : Pair.KC // LowLe L ζ p} × Pair.Spec L
  have : Countable {p : Pair.KC // LowLe L ζ p} := (countable_lowLe hLc ζ).to_subtype
  have := spec_countable hLc
  have : Nonempty I := ⟨⟨⟨Pair.KC.empty, lowLe_empty L ζ⟩,
    ⟨⟨0, Fin.elim0⟩, ⟨0, Fin.elim0⟩⟩⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat I
  let R := Pair.repB γ J
  obtain ⟨p', hp', T, hT, hTeq⟩ := Pair.exists_tree_codes R (countablyClosed_C (γ : WithTop Th))
    (Pair.LJ_iccc' hJd) (fun _ => F.dim)
    (fun i => Pair.Gamma (Pair.Kc (J := J) hβγ L id) F.dim (boxId hβγ hβ0 hJd hDJ hL hJL F)
      (e i).1.1 (e i).2)
    (fun i σ τ hστ => Pair.gamma_indep (fun σ τ hc => by
      exact val_meetsF_inf_eq_bot _ hc) _ _ hστ)
    ⟨q, hq⟩ ⊤
  -- the code of a pair `(p, j)`
  have hidx : ∀ p (hp : LowLe L ζ p) j, ∃ n, e n = (⟨⟨p, hp⟩, j⟩ : I) := fun p hp j => he _
  let W : Pair.KC → Pair.Spec L → CCode := fun p j =>
    if hp : LowLe L ζ p then ColorCode.tree F.dim (T (Classical.choose (hidx p hp j)))
    else ColorCode.tree F.dim ∅
  have hW : ∀ p (hp : LowLe L ζ p) j, W p j =
      ColorCode.tree F.dim (T (Classical.choose (hidx p hp j))) := fun p hp j => dite_eq_left hp
  have hTword : ∀ i, ∀ w, (∃ σ, (σ, w) ∈ T i) → w.Fin ∧ w.supp ⊆ J := by
    rintro i w ⟨σ, hσ⟩
    have hl := ((hT i).2 (σ, w) hσ).1
    refine ⟨?_, Pair.supp_of_forces_legJ hl⟩
    obtain ⟨_, -, t, ht, -⟩ := RO.mem_reg.1 hl p' le_rfl
    exact L2.Sok.Fin ht.1
  refine ⟨p'.val, W, ⟨p'.mem, hq, hp'⟩, ⟨p'.mem, ?_⟩, hobjs W⟩
  intro _ _ _ _ _ _ p hp j
  rw [hW p hp j]
  set n := Classical.choose (hidx p hp j) with hn
  have hen : e n = (⟨⟨p, hp⟩, j⟩ : I) := Classical.choose_spec (hidx p hp j)
  refine ⟨rfl, ?_, (hT n).1, fun w hw => (hTword n w hw).1, fun x => ?_⟩
  · intro m hm
    obtain ⟨w, hw, hmw⟩ := Set.mem_iUnion₂.1 hm
    exact (hTword n w hw).2 hmw
  · refine condIn_inf_eq fun z hz => ?_
    have h1 := hTeq z hz.2.2 le_top n x
    rw [hen] at h1
    exact h1

/-! ## The codes in `M` -/

/-- The codes chosen in `M` name below `h|γ` all members of the families `Γ(p, F)` for the finite
`p` on `L = F.nodes ∖ J` with indices below `η`. -/
theorem gam_codes {𝒬 : Set Comp.QFam} (S : Comp.Setting 𝒬) (hQ : qGam ∈ 𝒬) {γ β : Th}
    (hγM : γ ∈ S.M.lay) (hγα : (γ : WithTop Th) < S.α) (hβM : β ∈ S.M.lay) {J : Set Node}
    (hJM : Comp.Obj.nset J ∈ S.M.carrier) {F : CCode} (hFM : F ∈ S.M.codes)
    (hLc : (F.nodes \ J).Countable) (hβγ : β < γ) (hβ0 : ¬ β.IsZero) (hJd : DownClosed J)
    (hDJ : Dlt β ⊆ J) (hL : F.nodes \ J ⊆ D β) (hJL : Disjoint J (F.nodes \ J)) :
    ∃ W : Pair.KC → Pair.Spec (F.nodes \ J) → CCode,
      ∀ p, Pair.LowRoot (F.nodes \ J) S.η p → ∀ j, W p j ∈ S.M.codes ∧
        NamesGam hβγ hβ0 hJd hDJ hL hJL F (W p j) (S.h.restrict γ) p j := by
  have h0 : Om1.zero < S.η := by
    rw [← Set.mem_Iio, ← S.om_eq]
    exact S.M.zero_mem_om
  have hstep : ∀ ζ < S.η, ∃ W : Pair.KC → Pair.Spec (F.nodes \ J) → CCode,
      ∀ p, LowLe (F.nodes \ J) ζ p → ∀ j, W p j ∈ S.M.codes ∧
        NamesGam hβγ hβ0 hJd hDJ hL hJL F (W p j) (S.h.restrict γ) p j := by
    intro ζ hζ
    have hps : ∀ x ∈ [Comp.Obj.lay (γ : WithTop Th), Comp.Obj.lay (β : WithTop Th),
        Comp.Obj.nset J, Comp.Obj.ccode F, Comp.Obj.om ζ], x ∈ S.M.carrier := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hγM, hβM, hJM, hFM, S.om_mem hζ⟩
    obtain ⟨i, W, hWM, hgood⟩ := S.good.meets qGam hQ _ hps hγα.le (gam_dense hLc ζ)
    have hg : (S.g i).restrict γ ∈ (gamQ γ β J F ζ).good W := by
      rw [← Comp.Cond.res_coe]
      exact hgood
    refine ⟨W, fun p hp j => ⟨hWM ?_, (hg.2 hβγ hβ0 hJd hDJ hL hJL p hp j).mono
      (Comp.cle_restrict hγα.le (S.h_le i))⟩⟩
    exact Set.mem_iUnion₂.2 ⟨p, hp, ⟨j, rfl⟩⟩
  have : Nonempty (Pair.KC → Pair.Spec (F.nodes \ J) → CCode) :=
    ⟨fun _ _ => ColorCode.tree ∅ ∅⟩
  choose! W hW using hstep
  refine ⟨fun p j => if hp : Pair.LowRoot (F.nodes \ J) S.η p then
    W (Classical.choose (exists_lowLe h0 hp)) p j else ColorCode.tree ∅ ∅, fun p hp j => ?_⟩
  simp only [dite_eq_left hp]
  have h1 := Classical.choose_spec (exists_lowLe h0 hp)
  exact hW _ h1.1 p h1.2 j

end

end Succ

end OCA
