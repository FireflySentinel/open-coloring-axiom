import OCA.Codes.Eval

/-!
# Boxes and tree codes in Boolean values (used in Proposition 4.2)

* `boxF x d σ`: `[x ∈ box σ]` for a tuple of names of points; its value is monotone in the stem,
  crossing boxes are disjoint and force adjacency.
* `memF_tree_le`: if every restriction of the tuple `x` that holds puts a word of the tree code
  into the generic, and the tree code is independent, then `x` lies in the color read from the tree
  code.  Proved by the transfer principle (`BForm.iInf_val_le_of_holds`) and the semantics of
  `OCA/Codes/Eval.lean`.
-/

namespace OCA

noncomputable section

open Classical

namespace L2

open BF

variable {P : Type}

/-- `[x ∈ box σ]` on the coordinates `d`. -/
def boxF (x : ℕ → Bits P) (d : Finset ℕ) (σ : Stem) : BForm P :=
  bigAnd (fun ik : ↥d × ℕ =>
    if h : ik.2 < (σ ik.1).length then bitF (x ik.1) ik.2 ((σ ik.1).get ⟨ik.2, h⟩) else top)

theorem holds_boxF (x : ℕ → Bits P) (d : Finset ℕ) (σ : Stem) {G : Set P} :
    (boxF x d σ).Holds G ↔ readTuple x G ∈ boxSet d σ := by
  rw [boxF, holds_bigAnd]
  constructor
  · intro h i hi k hk
    have := h (⟨i, hi⟩, k)
    simp only [dite_eq_left hk, holds_bitF] at this
    exact this
  · rintro h ⟨⟨i, hi⟩, k⟩
    by_cases hk : k < (σ i).length
    · simp only [dite_eq_left hk, holds_bitF]
      exact h i hi k hk
    · simp only [dite_eq_right hk]
      exact holds_top

variable [Preorder P]

theorem val_tupleStemF_le_boxF (x : ℕ → Bits P) (d : Finset ℕ) (m : ℕ) (ρ : LevelStem d m) :
    (tupleStemF x d m ρ).val ≤ (boxF x d ρ.toStem).val :=
  BForm.val_le_of_holds fun G _ _ _ h => by
    rw [holds_tupleStemF] at h
    rw [holds_boxF, ← h]
    exact mem_boxSet_restr_self d m _

theorem val_boxF_mono (x : ℕ → Bits P) (d : Finset ℕ) {σ σ' : Stem}
    (h : ∀ i ∈ d, σ i <+: σ' i) : (boxF x d σ').val ≤ (boxF x d σ).val :=
  BForm.val_le_of_holds fun G _ _ _ hG => by
    rw [holds_boxF] at hG ⊢
    rw [mem_boxSet_iff_getElem?] at hG ⊢
    intro i hi k v hv
    exact hG i hi k v (getElem?_of_prefix (h i hi) hv)

theorem val_boxF_cross_self (x : ℕ → Bits P) {d : Finset ℕ} (hd : d.Nonempty) {σ τ : Stem}
    (hc : Crossing d σ τ) : (boxF x d σ).val ⊓ (boxF x d τ).val = ⊥ := by
  rw [← BForm.val_and]
  refine le_bot_iff.1 (le_trans (BForm.val_le_of_holds (ψ := (BF.bot : BForm P)) fun G _ _ _ hG => ?_)
    (le_of_eq BForm.val_bot))
  rw [BForm.holds_and, holds_boxF, holds_boxF] at hG
  obtain ⟨i, hi⟩ := hd
  obtain ⟨k, hk⟩ := hc.gAdjOn hG.1 hG.2 i hi
  rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1] at h2
    exact absurd h2 (by decide)
  · rw [h1] at h2
    exact absurd h2 (by decide)

theorem val_boxF_cross_adj (x y : ℕ → Bits P) {d : Finset ℕ} {σ τ : Stem}
    (hc : Crossing d σ τ) {i : ℕ} (hi : i ∈ d) :
    (boxF x d σ).val ⊓ (boxF y d τ).val ≤ (adjF (x i) (y i)).val := by
  rw [← BForm.val_and]
  refine BForm.val_le_of_holds fun G _ _ _ hG => ?_
  rw [BForm.holds_and, holds_boxF, holds_boxF] at hG
  rw [holds_adjF]
  exact hc.gAdjOn hG.1 hG.2 i hi

/-- Level stems as finite stems. -/
def lvl {d : Finset ℕ} {m : ℕ} (ρ : LevelStem d m) : FStem d := fun i => List.ofFn (ρ i)

theorem lvl_toStem {d : Finset ℕ} {m : ℕ} (ρ : LevelStem d m) : (lvl ρ).toStem = ρ.toStem := by
  funext i
  simp only [FStem.toStem, LevelStem.toStem, lvl]

theorem FStem.toStem_injective {d : Finset ℕ} : Function.Injective (FStem.toStem (d := d)) := by
  intro σ τ h
  funext ⟨i, hi⟩
  have := congrFun h i
  simp only [FStem.toStem, dite_eq_left hi] at this
  exact this

theorem LevelStem.trunc_self {d : Finset ℕ} {m : ℕ} (ρ : LevelStem d m) : ρ.trunc m = ρ.toStem := by
  funext i
  simp only [LevelStem.trunc, LevelStem.toStem]
  split_ifs
  · exact List.take_of_length_le (by simp)
  · rfl

variable {W : Type} (atom : W → Set P)

/-- Hypothesis 1 of `memF_tree_le`: every restriction of `x` that holds is in the tree. -/
def treeHyp (x : ℕ → Bits P) (d : Finset ℕ) (T : Set (Stem × W)) : BForm P :=
  bigAnd (fun nρ : Σ n, LevelStem d n =>
    imp (tupleStemF x d nρ.1 nρ.2) (anyIn atom {w | (nρ.2.toStem, w) ∈ T}))

theorem memF_tree_le (x : ℕ → Bits P) (d : Finset ℕ) (T : Set (Stem × W)) :
    (treeHyp atom x d T).val ⊓ (indepOf d (rawTreeMeetsF atom d T)).val ≤
      (memF atom (.tree d T) x).val := by
  rw [← BForm.val_and]
  refine BForm.val_le_of_holds fun G _ _ _ hG => ?_
  rw [BForm.holds_and] at hG
  obtain ⟨h1, h2⟩ := hG
  have hraw := fun σ => holds_rawTreeMeetsF atom d T σ (G := G)
  have hind := (holds_indepOf hraw).1 h2
  rw [holds_memF, ColorCode.eval_tree, clean_of_indepOn hind]
  intro n
  rw [treeHyp, holds_bigAnd] at h1
  have := h1 ⟨n, fun i k => readTuple x G i k⟩
  rw [BF.holds_imp, holds_tupleStemF, toStem_restr, holds_anyIn] at this
  obtain ⟨w, hwg, hwT⟩ := this rfl
  refine ⟨w, hwg, ?_⟩
  rw [← toStem_restr]
  exact hwT

/-- The raw tree statement at a stem is witnessed by a consistent level stem in the tree, at any
level at least the lengths of the stem. -/
theorem val_rawTreeMeetsF_le (d : Finset ℕ) (T : Set (Stem × W)) (σ : Stem) (m : ℕ) :
    (rawTreeMeetsF atom d T σ).val ≤
      ⨆ (ρ : LevelStem d m) (_ : Consistent d ρ.toStem σ),
        (anyIn atom {w | (ρ.toStem, w) ∈ T}).val := by
  rw [rawTreeMeetsF, val_bigAnd]
  refine (iInf_le _ m).trans ?_
  rw [val_bigOr]
  refine iSup_le fun ρ => ?_
  rw [BF.val_and, BF.val_ofProp]
  split_ifs with hc
  · rw [top_inf_eq, val_bigAnd]
    refine (iInf_le _ (Fin.last m)).trans ?_
    refine le_iSup_of_le ρ (le_iSup_of_le hc ?_)
    simp only [Fin.val_last, LevelStem.trunc_self, le_rfl]
  · rw [bot_inf_eq]
    exact bot_le

/-- A level stem consistent with `σ`, at a level at least the lengths of `σ`, extends `σ`. -/
theorem prefix_of_consistent {d : Finset ℕ} {m : ℕ} {ρ : LevelStem d m} {σ : Stem}
    (hc : Consistent d ρ.toStem σ) (hm : ∀ i ∈ d, (σ i).length ≤ m) :
    ∀ i ∈ d, σ i <+: ρ.toStem i := by
  intro i hi
  rcases hc i hi with h | h
  · have hl : (ρ.toStem i).length = m := by simp [LevelStem.toStem, dite_eq_left hi]
    have := h.length_le
    have hle : (σ i).length ≤ (ρ.toStem i).length := by rw [hl]; exact hm i hi
    exact (List.IsPrefix.eq_of_length h (le_antisymm this hle)) ▸ List.prefix_refl _
  · exact h

end L2

end

end OCA
