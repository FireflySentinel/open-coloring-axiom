import OCA.Construction.API
import OCA.Codes.Eval

/-!
# PROOF.md §6: removing the entries of codes whose words can never be legal

A word with a nonempty finite set at a node other than an `R` node is never legal
(`inSWith`), so it never lies in the generic filter and the entries of a code using it are never
read.  `cleanR F` removes these entries; it has the same Boolean values as `F`
(`val_memF_cleanR`), and its nodes are only Cohen nodes and `R` nodes.
-/

namespace OCA

open Classical

noncomputable section

namespace Sec6

/-- Finite sets only at `R` nodes (the shape of legal words). -/
def OnRW (w : Word) : Prop := ∀ r n, w.fin r n ≠ ∅ → r.IsRNode

/-! ## Filtering the entries of codes -/

/-- Keep the entries whose word satisfies `P`. -/
def PtCode.filterW {W : Type} (P : W → Prop) (y : PtCode W) : PtCode W :=
  ⟨{e | e ∈ y.entries ∧ P e.2.2}⟩

/-- Keep the entries whose word satisfies `P`. -/
def ColorCode.filterW {W : Type} (P : W → Prop) : ColorCode W → ColorCode W
  | .tree d T => .tree d {e | e ∈ T ∧ P e.2}
  | .dop F e σ τ => .dop (ColorCode.filterW P F) e σ τ
  | .sec F e y => .sec (ColorCode.filterW P F) e (fun i => PtCode.filterW P (y i))

section Filter

variable {W : Type} (P : W → Prop)

theorem PtCode.filterW_words (y : PtCode W) :
    (PtCode.filterW P y).words ⊆ {w | w ∈ y.words ∧ P w} := by
  rintro w ⟨n, b, h, hP⟩
  exact ⟨⟨n, b, h⟩, hP⟩

theorem PtCode.filterW_ctbl {y : PtCode W} (hy : y.Ctbl) : (PtCode.filterW P y).Ctbl :=
  hy.mono fun _ h => h.1

open Classical in
theorem PtCode.eval_filterW {g : Set W} (hg : ∀ w ∈ g, P w) (y : PtCode W) :
    (PtCode.filterW P y).eval g = y.eval g := by
  have key : ∀ (n : ℕ) (b : Bool), (∃ w ∈ g, (n, b, w) ∈ (PtCode.filterW P y).entries) ↔
      ∃ w ∈ g, (n, b, w) ∈ y.entries := by
    intro n b
    constructor
    · rintro ⟨w, hw, h, -⟩
      exact ⟨w, hw, h⟩
    · rintro ⟨w, hw, h⟩
      exact ⟨w, hw, h, hg w hw⟩
  funext n
  show (if ∃ w ∈ g, (n, false, w) ∈ (PtCode.filterW P y).entries then 0
      else if ∃ w ∈ g, (n, true, w) ∈ (PtCode.filterW P y).entries then 1 else 2) =
    (if ∃ w ∈ g, (n, false, w) ∈ y.entries then 0
      else if ∃ w ∈ g, (n, true, w) ∈ y.entries then 1 else 2)
  simp only [key]

theorem ColorCode.dim_filterW : ∀ F : ColorCode W, (ColorCode.filterW P F).dim = F.dim
  | .tree _ _ => rfl
  | .dop _ _ _ _ => rfl
  | .sec F e _ => by
    show (ColorCode.filterW P F).dim \ e = F.dim \ e
    rw [ColorCode.dim_filterW F]

theorem ColorCode.filterW_words :
    ∀ F : ColorCode W, (ColorCode.filterW P F).words ⊆ {w | w ∈ F.words ∧ P w}
  | .tree _ T => by
    rintro w ⟨σ, h, hP⟩
    exact ⟨⟨σ, h⟩, hP⟩
  | .dop F _ _ _ => ColorCode.filterW_words F
  | .sec F e y => by
    rintro w (hw | hw)
    · obtain ⟨h1, h2⟩ := ColorCode.filterW_words F hw
      exact ⟨Or.inl h1, h2⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hw
      obtain ⟨h1, h2⟩ := PtCode.filterW_words P (y i) hi
      exact ⟨Or.inr (Set.mem_iUnion.2 ⟨i, h1⟩), h2⟩

theorem ColorCode.filterW_ctbl : ∀ {F : ColorCode W}, F.Ctbl → (ColorCode.filterW P F).Ctbl
  | .tree _ T, h => h.mono fun _ h => h.1
  | .dop F _ _ _, h => ColorCode.filterW_ctbl (F := F) h
  | .sec F _ y, h => ⟨ColorCode.filterW_ctbl (F := F) h.1, fun i => PtCode.filterW_ctbl P (h.2 i)⟩

theorem evalTuple_filterW {g : Set W} (hg : ∀ w ∈ g, P w) (y : ℕ → PtCode W) :
    evalTuple g (fun i => PtCode.filterW P (y i)) = evalTuple g y :=
  funext fun i => PtCode.eval_filterW P hg (y i)

theorem ColorCode.eval_filterW {g : Set W} (hg : ∀ w ∈ g, P w) :
    ∀ F : ColorCode W, (ColorCode.filterW P F).eval g = F.eval g
  | .tree d T => by
    show ColorCode.clean d (treeSet d {σ | ∃ w ∈ g, (σ, w) ∈ {e : Stem × W | e ∈ T ∧ P e.2}}) =
      ColorCode.clean d (treeSet d {σ | ∃ w ∈ g, (σ, w) ∈ T})
    congr 3
    ext σ
    constructor
    · rintro ⟨w, hw, h, -⟩
      exact ⟨w, hw, h⟩
    · rintro ⟨w, hw, h⟩
      exact ⟨w, hw, h, hg w hw⟩
  | .dop F e σ τ => by
    show ColorCode.clean e (Dop (ColorCode.filterW P F).dim e σ τ ((ColorCode.filterW P F).eval g)) =
      ColorCode.clean e (Dop F.dim e σ τ (F.eval g))
    rw [ColorCode.eval_filterW hg F, ColorCode.dim_filterW]
  | .sec F e y => by
    show ColorCode.clean ((ColorCode.filterW P F).dim \ e)
        (Sec e (evalTuple g (fun i => PtCode.filterW P (y i))) ((ColorCode.filterW P F).eval g)) =
      ColorCode.clean (F.dim \ e) (Sec e (evalTuple g y) (F.eval g))
    rw [ColorCode.eval_filterW hg F, ColorCode.dim_filterW, evalTuple_filterW P hg]

end Filter

/-! ## Words that can never be legal -/

/-- `F` without the entries whose words can never be legal. -/
def cleanR (F : CCode) : CCode := ColorCode.filterW OnRW F

theorem cleanR_dim (F : CCode) : (cleanR F).dim = F.dim := ColorCode.dim_filterW _ F

theorem cleanR_ctbl {F : CCode} (h : F.Ctbl) : (cleanR F).Ctbl := ColorCode.filterW_ctbl _ h

theorem cleanR_words (F : CCode) : (cleanR F).words ⊆ {w | w ∈ F.words ∧ OnRW w} :=
  ColorCode.filterW_words _ F

theorem cleanR_words_fin {F : CCode} (h : ∀ w ∈ F.words, w.Fin) : ∀ w ∈ (cleanR F).words, w.Fin :=
  fun w hw => h w (cleanR_words F hw).1

theorem cleanR_nodes (F : CCode) : (cleanR F).nodes ⊆ F.nodes := by
  intro n hn
  obtain ⟨w, hw, hn⟩ := Set.mem_iUnion₂.1 hn
  exact Set.mem_iUnion₂.2 ⟨w, (cleanR_words F hw).1, hn⟩

/-- The nodes of the words of `cleanR F` are Cohen nodes or `R` nodes. -/
theorem cleanR_nodes_kind (F : CCode) {n : Node} (hn : n ∈ (cleanR F).nodes) :
    n.IsCohen ∨ n.IsRNode := by
  obtain ⟨w, hw, hn⟩ := Set.mem_iUnion₂.1 hn
  have hR := (cleanR_words F hw).2
  rcases hn with ⟨i, rfl, -⟩ | ⟨k, hk⟩
  · exact Or.inl trivial
  · exact Or.inr (hR n k hk)

section Sem

variable {H : Th → LayerSpec} {cv : Th → Word → Set (Cond × Word)} {α β : WithTop Th}

/-- Words in a filter of `C_α * S_β` have finite sets only at `R` nodes. -/
theorem onRW_of_mem_genWords {G : Set (PT H cv α β)} {w : Word}
    (hw : w ∈ genWords (wordAtom : Word → Set (PT H cv α β)) G) : OnRW w := by
  obtain ⟨c, -, hc⟩ := hw
  intro r n hrn
  have hc' : c.val.2 ≤ w := hc
  have hsub := (Word.le_def.1 hc').2 r n
  have hne : c.val.2.fin r n ≠ ∅ := by
    intro h
    rw [h] at hsub
    exact hrn (Finset.subset_empty.1 hsub)
  exact c.mem.2.2.2.1 r n hne

theorem val_memF_cleanR (F : CCode) (x : ℕ → Bits (PT H cv α β)) :
    (memF wordAtom (cleanR F) x).val = (memF wordAtom F x).val := by
  refine BForm.val_eq_of_holds fun G _ _ _ => ?_
  rw [holds_memF, holds_memF]
  unfold cleanR
  rw [ColorCode.eval_filterW OnRW fun w hw => onRW_of_mem_genWords hw]

end Sem

end Sec6

end

end OCA
