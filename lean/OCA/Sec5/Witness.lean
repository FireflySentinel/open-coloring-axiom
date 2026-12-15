import OCA.Sec5.Cut
import OCA.Construction.Perm
import OCA.Sec5.QuotWitness

/-!
# «证明的准备»: witnesses chosen in `M`

The first kind of witness of PROOF.md §5 (used at the Cohen layer, §5.2, and at limit cuts, §5.6):
for a `T` layer `γ`, a downward closed `J₀ ⊆ D_{<γ}` (giving `B = S[J₀]`) and a color code `F`, and
for every extra finite Cohen word `a` on the nodes of `F` outside `J₀`, a `B`-code `W a` of the
color (2) of `F` for `a` over the quotient by `B`.  What is used of it (`QuotValid`): below the
deciding condition, every `B`-tuple forced into `F` by `b ∪ a` (`b` a word of `B`) is forced into
`W a` by `b`.

`quotQ_dense`: such witnesses are decided densely (the closed set (2) has a `B`-name, which has a
code since `S_γ` is ccc in `V[H_γ]`, and `C_γ` is countably closed).
`QuotValid.relab`: the statement is transported by admissible permutations fixing its parameters.
-/

namespace OCA

open Classical Cardinal

noncomputable section

namespace Sec5

theorem QuotValid.mono {γ : Th} {J₀ : Set Node} {F : CCode} {a : Word} {W : CCode} {c d : Cond}
    (h : QuotValid γ J₀ F a W d) (hcd : Cle γ c d) : QuotValid γ J₀ F a W c :=
  fun c' hc' => h c' (cle_trans hc' hcd)

/-- (to be proved: names of closed sets have codes) The witnesses of the first kind are decided
densely. -/
theorem quotQ_dense {γ : Th} (hγ : γ.IsT) {J₀ : Set Node} (hJ₀ : DownClosed J₀)
    (hJ₀γ : J₀ ⊆ Dlt γ) {F : CCode} (hF : F.Ctbl) (hFw : ∀ w ∈ F.words, w.Fin)
    (hFd : F.nodes ⊆ Dlt γ) : (quotQ γ J₀ F).Dense :=
  quotQ_dense' hγ hJ₀ hJ₀γ hF hFw hFd

/-- (oca-g: transport of the two-step forcing) Admissible permutations fixing the parameters
transport the validity of a witness. -/
theorem QuotValid.relab {γ : Th} {J₀ : Set Node} {F : CCode} {a : Word} {W : CCode} {c : Cond}
    {π : NodeEquiv} (hπ : Relab π) (hfix : Fixes π (J₀ ∪ F.nodes))
    (ha : a.supp ⊆ J₀ ∪ F.nodes) (hW : W.nodes ⊆ J₀ ∪ F.nodes)
    (h : QuotValid γ J₀ F a W c) : QuotValid γ J₀ F a W (c.map π) := by
  intro c' hc' b hb x hx hpair hforce
  have hπs : Relab π.symm := hπ.symm
  have hfixs : ∀ n ∈ J₀ ∪ F.nodes, π.symm.toEquiv n = n := fun n hn => by
    show π.toEquiv.symm n = n
    rw [Equiv.symm_apply_eq, hfix n hn]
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
  have hpair' : (c'.map π.symm, b) ∈ PSet (Layers.Hs γ) (cliqueVal (Layers.Hs γ)) γ γ := by
    have cx := hπs.ctx_of_agree le_top (agree_Hs γ)
    have := (cx.PSet_map c' b).2 hpair
    rwa [hbF] at this
  have hforce' : ForcesP γ (c'.map π.symm) (b.merge a) (memC γ F x) := by
    have := (hπs.forcesPair_memF_iff le_top (agree_Hs γ) F x c' (b.merge a)).2 hforce
    have hxfun : (fun i => codeBits ((x i).map π.symm) : ℕ → Bits (PG (Layers.Hs γ) γ)) =
        fun i => codeBits (x i) := funext fun i => by rw [hxF i]
    rw [Word.merge_map, hbF, haF, hFF, hxfun] at this
    exact this
  have h1 := h _ hc'' b hb x hx hpair' hforce'
  have h2 := (hπ.forcesPair_memF_iff le_top (agree_Hs γ) W x (c'.map π.symm) b).2 h1
  have hxfun' : (fun i => codeBits ((x i).map π) : ℕ → Bits (PG (Layers.Hs γ) γ)) =
      fun i => codeBits (x i) := funext fun i => by rw [hxF' i]
  rw [Cond.map_map_symm, hbF', hWF', hxfun'] at h2
  exact h2

/-- (Lemma 1: `S[J]` is a complete suborder and `s ↦ s|J` a projection) A statement about codes
supported by a downward closed `J` forced by `(c, w)` is forced by `(c, w|J)`. -/
theorem forcesP_restrict {γ : Th} {J : Set Node} (hJ : DownClosed J) (hJγ : J ⊆ Dlt γ)
    {c : Cond} {w : Word} {F : CCode} (hF : F.nodes ⊆ J) {x : ℕ → PCode}
    (hx : ∀ i, (x i).nodes ⊆ J) (h : ForcesP γ c w (memC γ F x)) :
    ForcesP γ c (w.restrict J) (memC γ F x) := by
  obtain ⟨hm, hf⟩ := h
  -- the projection `(c, s) ↦ (c, s|J)` of `C_γ * S_γ` (Lemma 1)
  have hSok : ∀ v, inSWith (Layers.Hs γ) (cliqueVal (Layers.Hs γ)) (γ : WithTop Th) v = Sok γ v :=
    fun v => inS_congr (agree_Hs γ) v
  have hR : ∀ p s, p ∈ inSWith (Layers.Hs γ) (cliqueVal (Layers.Hs γ)) (γ : WithTop Th) s →
      p ∈ inSWith (Layers.Hs γ) (cliqueVal (Layers.Hs γ)) (γ : WithTop Th) (s.restrict J) := by
    intro p s hp
    rw [hSok] at hp ⊢
    exact (L1.restr_red_all hJ (γ : WithTop Th)).1 p s hp
  have hπ : L1.IsProj (L1.projJ (H := Layers.Hs γ) (cv := cliqueVal (Layers.Hs γ))
      (α := (γ : WithTop Th)) (β := (γ : WithTop Th)) J hR) :=
    L1.projJ_isProj J hR
      (fun p _ s v h1 h2 h3 h4 => by
        rw [hSok] at h1 h2 ⊢
        exact (L1.restr_red_all hJ (γ : WithTop Th)).2 p s v h1 h2 h3 h4)
      (fun q p s hqp hp => inS_mono le_rfl ⟨q.mem, p.mem, hqp⟩ hp)
  -- the atoms of `x ∈ F` are closed under the projection
  have hU : ∀ S : Set Word, (∀ v ∈ S, v.supp ⊆ J) →
      ∀ a ∈ (⋃ v ∈ S, (wordAtom v : Set (PG (Layers.Hs γ) γ))),
        L1.projJ J hR a ∈ (⋃ v ∈ S, (wordAtom v : Set (PG (Layers.Hs γ) γ))) := by
    intro S hS a ha
    obtain ⟨v, hv, hav⟩ := Set.mem_iUnion₂.1 ha
    exact Set.mem_iUnion₂.2 ⟨v, hv, L1.restrict_le_of_supp hav (hS v hv)⟩
  have key : ∀ Q : Set (PG (Layers.Hs γ) γ) → Prop, Q ∅ →
      (∀ S : Set Word, (∀ v ∈ S, v.supp ⊆ J) →
        Q (⋃ v ∈ S, (wordAtom v : Set (PG (Layers.Hs γ) γ)))) →
      L1.AllAtoms Q (memF wordAtom F (fun i => codeBits (x i))) := by
    intro Q h0 hQU
    have hbigAnd : ∀ {ι : Type} [Countable ι] (f : ι → BForm (PG (Layers.Hs γ) γ)),
        (∀ i, L1.AllAtoms Q (f i)) → L1.AllAtoms Q (BF.bigAnd f) := by
      intro ι _ f hf
      unfold BF.bigAnd
      rw [L1.allAtoms_iInf]
      intro n
      split
      · exact hf _
      · exact h0
    have hbigOr : ∀ {ι : Type} [Countable ι] (f : ι → BForm (PG (Layers.Hs γ) γ)),
        (∀ i, L1.AllAtoms Q (f i)) → L1.AllAtoms Q (BF.bigOr f) := by
      intro ι _ f hf
      unfold BF.bigOr
      rw [L1.allAtoms_iSup]
      intro n
      split
      · exact hf _
      · exact h0
    have hofProp : ∀ P : Prop, L1.AllAtoms Q (BF.ofProp P : BForm (PG (Layers.Hs γ) γ)) := by
      intro P
      unfold BF.ofProp
      split_ifs
      · exact h0
      · exact h0
    have hbits : ∀ y : PCode, y.nodes ⊆ J → ∀ n b,
        Q (y.bits (wordAtom : Word → Set (PG (Layers.Hs γ) γ)) n b) := fun y hy n b =>
      hQU {v | (n, b, v) ∈ y.entries} fun v hv m hm => hy (Set.mem_iUnion₂.2 ⟨v, ⟨n, b, hv⟩, hm⟩)
    have htuple : ∀ y : ℕ → PCode, (∀ i, (y i).nodes ⊆ J) → ∀ d m ρ,
        L1.AllAtoms Q (tupleStemF (fun i => (y i).bits
          (wordAtom : Word → Set (PG (Layers.Hs γ) γ))) d m ρ) := by
      intro y hy d m ρ
      unfold tupleStemF
      exact hbigAnd _ fun ik => L1.allAtoms_bitF (hbits _ (hy _)) _ _
    have hindep : ∀ (d : Finset ℕ) (M : Stem → BForm (PG (Layers.Hs γ) γ)),
        (∀ σ, L1.AllAtoms Q (M σ)) → L1.AllAtoms Q (indepOf d M) := by
      intro d M hM
      unfold indepOf
      refine hbigAnd _ fun στ => ?_
      split_ifs
      · exact L1.allAtoms_not.2 (L1.allAtoms_and (hM _) (hM _))
      · exact h0
    have hmeets : ∀ G : CCode, (∀ v ∈ G.words, v.supp ⊆ J) → ∀ σ,
        L1.AllAtoms Q (meetsF (wordAtom : Word → Set (PG (Layers.Hs γ) γ)) G σ) := by
      intro G
      induction G with
      | tree d T =>
        intro hG σ
        have hraw : ∀ σ, L1.AllAtoms Q
            (rawTreeMeetsF (wordAtom : Word → Set (PG (Layers.Hs γ) γ)) d T σ) := by
          intro σ
          unfold rawTreeMeetsF
          exact hbigAnd _ fun m => hbigOr _ fun ρ => L1.allAtoms_and (hofProp _)
            (hbigAnd _ fun k => hQU {v | (ρ.trunc k, v) ∈ T} fun v hv => hG v ⟨_, hv⟩)
        simp only [meetsF]
        exact L1.allAtoms_and (hraw σ) (hindep _ _ hraw)
      | dop G e σ' τ' ih =>
        intro hG σ
        have ih' := ih hG
        simp only [meetsF]
        exact L1.allAtoms_and
          (hbigAnd _ fun m => hbigOr _ fun ρ => L1.allAtoms_and (hofProp _)
            (L1.allAtoms_and (ih' _) (ih' _)))
          (hindep _ _ fun σ₁ => hbigAnd _ fun m => hbigOr _ fun ρ =>
            L1.allAtoms_and (hofProp _) (L1.allAtoms_and (ih' _) (ih' _)))
      | sec G e y ih =>
        intro hG σ
        have ih' := ih fun v hv => hG v (Or.inl hv)
        have hy : ∀ i, PCode.nodes (y i) ⊆ J := fun i n hn => by
          obtain ⟨v, hv, hnv⟩ := Set.mem_iUnion₂.1 hn
          exact hG v (Or.inr (Set.mem_iUnion.2 ⟨i, hv⟩)) hnv
        simp only [meetsF]
        exact L1.allAtoms_and
          (hbigAnd _ fun m => hbigOr _ fun ρ => L1.allAtoms_and (htuple _ hy _ _ _) (ih' _))
          (hindep _ _ fun σ₁ => hbigAnd _ fun m => hbigOr _ fun ρ =>
            L1.allAtoms_and (htuple _ hy _ _ _) (ih' _))
    have hFw : ∀ v ∈ F.words, v.supp ⊆ J := fun v hv n hn => hF (Set.mem_iUnion₂.2 ⟨v, hv, hn⟩)
    unfold memF
    exact hbigAnd _ fun m => hbigOr _ fun ρ =>
      L1.allAtoms_and (htuple _ hx _ _ _) (hmeets F hFw _)
  have hdet := L1.Det.bform hπ (memF wordAtom F (fun i => codeBits (x i)))
    (key _ (fun _ ha => False.elim ha) hU)
  exact ⟨⟨hm.1, hR _ _ hm.2⟩, hdet ⟨(c, w), hm⟩ hf⟩

end Sec5

end

end OCA
