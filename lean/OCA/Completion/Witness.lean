import OCA.Completion.Prefix
import OCA.Factor

/-!
# §6.1: the first kind of countable witness

For a positive stage `γ`, a downward closed `J₀ ⊆ D_{<γ}` (giving `B₀ = S[J₀]`) and a color `F`,
a `B₀`-code `W a` of the closed independent set of points of the `B₀`-extension which the
condition `a` of the quotient forces into `F`, for every finite Cohen word `a` on the nodes of `F`
outside `J₀` (for `a` empty: the top of the quotient).  What is used of it (`QuotValid`): every
`B₀`-tuple forced into `F` by `b ∪ a` (`b` a word on `J₀`) is forced into `W a` by `b`.

* `quotQ`, `qQuot`: the question asking for the witnesses, and the family of these questions with
  parameters `γ, J₀, F`;
* `QuotValid.relab`: the statement is invariant under renaming fixing its parameters;
* `forcesP_restrict`: Lemma 4.1 (ii) for statements `x ∈ F` with `x, F` supported by a downward
  closed set `J`: `(c, w) ⊩ x ∈ F` implies `(c, w|J) ⊩ x ∈ F`.
-/

namespace OCA

namespace Comp

open Classical

noncomputable section

/-! ## Statements in `C_γ * S_γ` -/

/-- `(c, w) ⊩ φ` in `C_γ * S_γ` for a raw pair. -/
def ForcesP (γ : Th) (c : Cond) (w : Word) (φ : RO (PG spec γ)) : Prop :=
  ∃ h : (c, w) ∈ PSet spec (cliqueVal spec) γ γ, (⟨(c, w), h⟩ : PG spec γ) ⊩ φ

/-- `[x ∈ F]` for a tuple of point codes. -/
def memC (γ : Th) (F : CCode) (x : ℕ → PCode) : RO (PG spec γ) :=
  (memF wordAtom F (fun i => codeBits (x i))).val

/-- The extra words: finite Cohen words on the nodes of `F` outside `J₀`. -/
def extraWords (F : CCode) (J₀ : Set Node) : Set Word :=
  {a | a.Fin ∧ a.supp ⊆ F.nodes \ J₀ ∧ ∀ r, a.fin r = ∅}

/-- A code fit for a color of a stage, supported by `J₀`, on the coordinates `d`. -/
def CodeOK (W : CCode) (J₀ : Set Node) (d : Finset ℕ) : Prop :=
  W.nodes ⊆ J₀ ∧ W.dim = d ∧ W.Ctbl ∧ ∀ w ∈ W.words, w.Fin

/-- `W` contains every `B₀`-tuple forced into `F` together with `a`, below `c`. -/
def QuotValid (γ : Th) (J₀ : Set Node) (F : CCode) (a : Word) (W : CCode) (c : Cond) : Prop :=
  ∀ c', Cle γ c' c → ∀ b : Word, b.supp ⊆ J₀ → ∀ x : ℕ → PCode, (∀ i, (x i).nodes ⊆ J₀) →
    (c', b) ∈ PSet spec (cliqueVal spec) γ γ →
    ForcesP γ c' (b.merge a) (memC γ F x) → ForcesP γ c' b (memC γ W x)

/-- The question of the first kind of witness. -/
def quotQ (γ : Th) (J₀ : Set Node) (F : CCode) : Question where
  lev := γ
  W := Word → CCode
  objs W := (fun a => Obj.ccode (W a)) '' extraWords F J₀
  good W := {c | c ∈ Cs γ ∧ ∀ a ∈ extraWords F J₀, CodeOK (W a) J₀ F.dim ∧
    QuotValid γ J₀ F a (W a) c}

/-- The family of questions of the first kind. -/
def qQuot : QFam
  | [Obj.lay ℓ, Obj.nset J₀, Obj.ccode F] =>
      WithTop.recTopCoe (unitQ ⊤ ∅) (fun γ => quotQ γ J₀ F) ℓ
  | _ => unitQ ⊤ ∅

theorem qQuot_apply (γ : Th) (J₀ : Set Node) (F : CCode) :
    qQuot [Obj.lay (γ : WithTop Th), Obj.nset J₀, Obj.ccode F] = quotQ γ J₀ F := rfl

theorem QuotValid.mono {γ : Th} {J₀ : Set Node} {F : CCode} {a : Word} {W : CCode} {c d : Cond}
    (h : QuotValid γ J₀ F a W d) (hcd : Cle γ c d) : QuotValid γ J₀ F a W c :=
  fun c' hc' => h c' (cle_trans hc' hcd)

/-! ## Invariance under renaming -/

/-- Admissible permutations fixing the parameters transport the validity of a witness. -/
theorem QuotValid.relab {γ : Th} {J₀ : Set Node} {F : CCode} {a : Word} {W : CCode} {c : Cond}
    {π : NodeEquiv} (hπ : Relab π) (hfix : Fixes π (J₀ ∪ F.nodes))
    (ha : a.supp ⊆ J₀ ∪ F.nodes) (hW : W.nodes ⊆ J₀ ∪ F.nodes)
    (h : QuotValid γ J₀ F a W c) : QuotValid γ J₀ F a W (c.map π) := by
  intro c' hc' b hb x hx hpair hforce
  have hπs : Relab π.symm := hπ.symm
  have hfixs : Fixes π.symm (J₀ ∪ F.nodes) := hfix.symm
  have hbF : b.map π.symm = b := Word.map_eq_self π.symm fun n hn => hfixs n (Or.inl (hb hn))
  have hbF' : b.map π = b := Word.map_eq_self π fun n hn => hfix n (Or.inl (hb hn))
  have hxF : ∀ i, (x i).map π.symm = x i := fun i =>
    PCode.map_eq_self (π := π.symm) fun n hn => hfixs n (Or.inl (hx i hn))
  have hxF' : ∀ i, (x i).map π = x i := fun i =>
    PCode.map_eq_self (π := π) fun n hn => hfix n (Or.inl (hx i hn))
  have haF : a.map π.symm = a := Word.map_eq_self π.symm fun n hn => hfixs n (ha hn)
  have hFF : F.map π.symm = F := CCode.map_eq_self (π := π.symm) fun n hn => hfixs n (Or.inr hn)
  have hWF' : W.map π = W := CCode.map_eq_self (π := π) fun n hn => hfix n (hW hn)
  have hc'' : Cle γ (c'.map π.symm) c := by
    have := (hπs.Cle_iff le_top c' (c.map π)).2 hc'
    rwa [Cond.map_symm_map] at this
  have hpair' : (c'.map π.symm, b) ∈ PSet spec (cliqueVal spec) γ γ := by
    have cx := hπs.ctx le_top le_top (β := (γ : WithTop Th)) (β' := (γ : WithTop Th))
    have := (cx.PSet_map c' b).2 hpair
    rwa [hbF] at this
  have hforce' : ForcesP γ (c'.map π.symm) (b.merge a) (memC γ F x) := by
    have := (hπs.forcesPair_memF_iff le_top (Agree.refl spec γ) F x c' (b.merge a)).2 hforce
    have hxfun : (fun i => codeBits ((x i).map π.symm) : ℕ → Bits (PG spec γ)) =
        fun i => codeBits (x i) := funext fun i => by rw [hxF i]
    rw [Word.merge_map, hbF, haF, hFF, hxfun] at this
    exact this
  have h1 := h _ hc'' b hb x hx hpair' hforce'
  have h2 := (hπ.forcesPair_memF_iff le_top (Agree.refl spec γ) W x (c'.map π.symm) b).2 h1
  have hxfun' : (fun i => codeBits ((x i).map π) : ℕ → Bits (PG spec γ)) =
      fun i => codeBits (x i) := funext fun i => by rw [hxF' i]
  rw [Cond.map_map_symm, hbF', hWF', hxfun'] at h2
  exact h2

/-! ## Lemma 4.1 (ii) for membership statements -/

/-- The atoms of `x ∈ F` are closed under the restriction to `J` when `x, F` are supported by
`J`. -/
theorem det_memF {γ : Th} {J : Set Node} (hJ : DownClosed J) {F : CCode} (hF : F.nodes ⊆ J)
    {x : ℕ → PCode} (hx : ∀ i, (x i).nodes ⊆ J) :
    Fac.Det (Fac.projP (α := (γ : WithTop Th)) (β := (γ : WithTop Th)) hJ)
      (memF wordAtom F (fun i => codeBits (x i))).val := by
  have hπ := Fac.projP_isRes (α := (γ : WithTop Th)) (β := (γ : WithTop Th)) le_rfl hJ
  set π := Fac.projP (α := (γ : WithTop Th)) (β := (γ : WithTop Th)) hJ with hπdef
  have hU : ∀ S : Set Word, (∀ v ∈ S, v.supp ⊆ J) →
      ∀ a ∈ (⋃ v ∈ S, (wordAtom v : Set (Pt γ γ))), π a ∈ (⋃ v ∈ S, (wordAtom v : Set (Pt γ γ))) := by
    intro S hS a ha
    obtain ⟨v, hv, hav⟩ := Set.mem_iUnion₂.1 ha
    exact Set.mem_iUnion₂.2 ⟨v, hv, Fac.restrict_le_of_supp hav (hS v hv)⟩
  have key : ∀ Q : Set (Pt γ γ) → Prop, Q ∅ →
      (∀ S : Set Word, (∀ v ∈ S, v.supp ⊆ J) → Q (⋃ v ∈ S, (wordAtom v : Set (Pt γ γ)))) →
      Fac.AllAtoms Q (memF wordAtom F (fun i => codeBits (x i))) := by
    intro Q h0 hQU
    have hbigAnd : ∀ {ι : Type} [Countable ι] (f : ι → BForm (Pt γ γ)),
        (∀ i, Fac.AllAtoms Q (f i)) → Fac.AllAtoms Q (BF.bigAnd f) := by
      intro ι _ f hf
      unfold BF.bigAnd
      rw [Fac.allAtoms_iInf]
      intro n
      split
      · exact hf _
      · exact h0
    have hbigOr : ∀ {ι : Type} [Countable ι] (f : ι → BForm (Pt γ γ)),
        (∀ i, Fac.AllAtoms Q (f i)) → Fac.AllAtoms Q (BF.bigOr f) := by
      intro ι _ f hf
      unfold BF.bigOr
      rw [Fac.allAtoms_iSup]
      intro n
      split
      · exact hf _
      · exact h0
    have hofProp : ∀ P : Prop, Fac.AllAtoms Q (BF.ofProp P : BForm (Pt γ γ)) := by
      intro P
      unfold BF.ofProp
      split_ifs
      · exact h0
      · exact h0
    have hbits : ∀ y : PCode, y.nodes ⊆ J → ∀ n b,
        Q (y.bits (wordAtom : Word → Set (Pt γ γ)) n b) := fun y hy n b =>
      hQU {v | (n, b, v) ∈ y.entries} fun v hv m hm => hy (Set.mem_iUnion₂.2 ⟨v, ⟨n, b, hv⟩, hm⟩)
    have htuple : ∀ y : ℕ → PCode, (∀ i, (y i).nodes ⊆ J) → ∀ d m ρ,
        Fac.AllAtoms Q (tupleStemF (fun i => (y i).bits
          (wordAtom : Word → Set (Pt γ γ))) d m ρ) := by
      intro y hy d m ρ
      unfold tupleStemF
      exact hbigAnd _ fun ik => Fac.allAtoms_bitF (hbits _ (hy _)) _ _
    have hindep : ∀ (d : Finset ℕ) (M : Stem → BForm (Pt γ γ)),
        (∀ σ, Fac.AllAtoms Q (M σ)) → Fac.AllAtoms Q (indepOf d M) := by
      intro d M hM
      unfold indepOf
      refine hbigAnd _ fun στ => ?_
      split_ifs
      · exact Fac.allAtoms_not.2 (Fac.allAtoms_and (hM _) (hM _))
      · exact h0
    have hmeets : ∀ G : CCode, (∀ v ∈ G.words, v.supp ⊆ J) → ∀ σ,
        Fac.AllAtoms Q (meetsF (wordAtom : Word → Set (Pt γ γ)) G σ) := by
      intro G
      induction G with
      | tree d T =>
        intro hG σ
        have hraw : ∀ σ, Fac.AllAtoms Q
            (rawTreeMeetsF (wordAtom : Word → Set (Pt γ γ)) d T σ) := by
          intro σ
          unfold rawTreeMeetsF
          exact hbigAnd _ fun m => hbigOr _ fun ρ => Fac.allAtoms_and (hofProp _)
            (hbigAnd _ fun k => hQU {v | (ρ.trunc k, v) ∈ T} fun v hv => hG v ⟨_, hv⟩)
        simp only [meetsF]
        exact Fac.allAtoms_and (hraw σ) (hindep _ _ hraw)
      | dop G e σ' τ' ih =>
        intro hG σ
        have ih' := ih hG
        simp only [meetsF]
        exact Fac.allAtoms_and
          (hbigAnd _ fun m => hbigOr _ fun ρ => Fac.allAtoms_and (hofProp _)
            (Fac.allAtoms_and (ih' _) (ih' _)))
          (hindep _ _ fun σ₁ => hbigAnd _ fun m => hbigOr _ fun ρ =>
            Fac.allAtoms_and (hofProp _) (Fac.allAtoms_and (ih' _) (ih' _)))
      | sec G e y ih =>
        intro hG σ
        have ih' := ih fun v hv => hG v (Or.inl hv)
        have hy : ∀ i, PCode.nodes (y i) ⊆ J := fun i n hn => by
          obtain ⟨v, hv, hnv⟩ := Set.mem_iUnion₂.1 hn
          exact hG v (Or.inr (Set.mem_iUnion.2 ⟨i, hv⟩)) hnv
        simp only [meetsF]
        exact Fac.allAtoms_and
          (hbigAnd _ fun m => hbigOr _ fun ρ => Fac.allAtoms_and (htuple _ hy _ _ _) (ih' _))
          (hindep _ _ fun σ₁ => hbigAnd _ fun m => hbigOr _ fun ρ =>
            Fac.allAtoms_and (htuple _ hy _ _ _) (ih' _))
    have hFw : ∀ v ∈ F.words, v.supp ⊆ J := fun v hv n hn => hF (Set.mem_iUnion₂.2 ⟨v, hv, hn⟩)
    unfold memF
    exact hbigAnd _ fun m => hbigOr _ fun ρ =>
      Fac.allAtoms_and (htuple _ hx _ _ _) (hmeets F hFw _)
  exact Fac.Det.bform hπ _ (key _ (fun _ ha => False.elim ha) hU)

/-- Lemma 4.1 (ii): a statement `x ∈ F` with `x, F` supported by a downward closed `J` forced by
`(c, w)` is forced by `(c, w|J)`. -/
theorem forcesP_restrict {γ : Th} {J : Set Node} (hJ : DownClosed J) {c : Cond} {w : Word}
    {F : CCode} (hF : F.nodes ⊆ J) {x : ℕ → PCode} (hx : ∀ i, (x i).nodes ⊆ J)
    (h : ForcesP γ c w (memC γ F x)) : ForcesP γ c (w.restrict J) (memC γ F x) := by
  obtain ⟨hm, hf⟩ := h
  exact ⟨(Fac.projP (α := (γ : WithTop Th)) (β := (γ : WithTop Th)) hJ ⟨(c, w), hm⟩).mem,
    det_memF hJ hF hx _ hf⟩

/-- A stronger pair forces what a weaker one forces. -/
theorem ForcesP.mono {γ : Th} {c c' : Cond} {w w' : Word} {φ : RO (PG spec γ)}
    (h : ForcesP γ c w φ) (hc : Cle γ c' c) (hw : w' ≤ w)
    (hm : (c', w') ∈ PSet spec (cliqueVal spec) γ γ) : ForcesP γ c' w' φ := by
  obtain ⟨hm0, hf⟩ := h
  exact ⟨hm, hf.mono ⟨hc.2.2, hw⟩⟩

end

end Comp

end OCA
