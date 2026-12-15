import OCA.Sec6.Witness
import OCA.Sec4

/-!
# Box values of colors, and their reading through the projection onto `C_l * S[K]`

* `memF_le_memB`: a tuple in a color lies, at every level, in a box met by the color (the
  neighbourhood form (2) of membership);
* `normStem`: the box values of a `d`-ary color depend only on the stem on `d`, so countably many
  stems suffice;
* `forces_meetsF_iff_B`, `forces_meetsF_compl_iff_B`, `forces_memF_compl_iff_B`: statements about
  codes supported by a downward closed `K` are forced in `C_l * S_l` at `z` iff they are forced in
  `C_l * S[K]` at the projection of `z` (Lemma 1).
-/

namespace OCA

open Classical

noncomputable section

namespace Sec6

attribute [local instance] wordOrderTop

section Box

variable {P : Type} [Preorder P] {W : Type}

/-- Membership in a color implies membership in the box-valued set of its box values. -/
theorem memF_le_memB (atom : W → Set P) (F : ColorCode W) (x : ℕ → Bits P) :
    (memF atom F x).val ≤ Sec4.memB F.dim (fun σ => (meetsF atom F σ).val) x := by
  unfold Sec4.memB
  refine le_iInf fun m => ?_
  calc (memF atom F x).val
      = (memF atom F x).val ⊓ ⨆ ρ : LevelStem F.dim m, (tupleStemF x F.dim m ρ).val := by
        rw [tupleStem_cover, inf_top_eq]
    _ = ⨆ ρ : LevelStem F.dim m, (memF atom F x).val ⊓ (tupleStemF x F.dim m ρ).val :=
        inf_iSup_eq _ _
    _ ≤ _ := iSup_mono fun ρ => le_inf inf_le_right (memF_inf_tupleStemF_le atom F x m ρ)

/-- The stem `σ` cut down to the coordinates `d`. -/
def normStem (d : Finset ℕ) (σ : Stem) : Stem := fun i => if i ∈ d then σ i else []

theorem boxSet_normStem (d : Finset ℕ) (σ : Stem) : boxSet d (normStem d σ) = boxSet d σ := by
  ext z
  simp only [boxSet, Set.mem_setOf_eq, normStem]
  constructor
  · intro h i hi k hk
    have := h i hi k (by rw [if_pos hi]; exact hk)
    simpa [hi] using this
  · intro h i hi k hk
    have hk' : k < (σ i).length := by rw [if_pos hi] at hk; exact hk
    have := h i hi k hk'
    simpa [hi] using this

theorem normStem_normStem (d : Finset ℕ) (σ : Stem) :
    normStem d (normStem d σ) = normStem d σ := by
  funext i
  by_cases hi : i ∈ d <;> simp [normStem, hi]

theorem val_meetsF_normStem (atom : W → Set P) (F : ColorCode W) (σ : Stem) :
    (meetsF atom F (normStem F.dim σ)).val = (meetsF atom F σ).val :=
  BForm.val_eq_of_holds fun G _ _ _ => by rw [holds_meetsF, holds_meetsF, boxSet_normStem]

/-- The stems normal on `d` form a countable set. -/
theorem countable_range_normStem (d : Finset ℕ) : (Set.range (normStem d)).Countable := by
  refine (Set.countable_range (fun s : FStem d => s.toStem)).mono ?_
  rintro _ ⟨σ, rfl⟩
  refine ⟨fun i => σ i, funext fun i => ?_⟩
  by_cases hi : i ∈ d <;> simp [FStem.toStem, normStem, hi]

/-- The values of `meetsF` depend on the atoms only through the words of the code. -/
theorem val_meetsF_congr_atoms {atom atom' : W → Set P} {F : ColorCode W} (σ : Stem)
    (hF : ∀ w ∈ F.words, atom w = atom' w) :
    (meetsF atom F σ).val = (meetsF atom' F σ).val := by
  refine BForm.val_eq_of_holds fun G _ _ _ => ?_
  rw [holds_meetsF, holds_meetsF]
  have h : F.eval (genWords atom G) = F.eval (genWords atom' G) :=
    ColorCode.eval_congr_words fun w hw => by
      show (G ∩ atom w).Nonempty ↔ (G ∩ atom' w).Nonempty
      rw [hF w hw]
  rw [h]

end Box

section Proj

variable {l : Th} {K : Set Node}

theorem forces_meetsF_iff_B (hKd : DownClosed K) {G : CCode} (hG : G.nodes ⊆ K) (σ : Stem)
    (z : PG spec l) :
    z ⊩ (meetsF wordAtom G σ).val ↔
      piB hKd z ⊩ (meetsF (repB (l := l) (K := K)).atom G σ).val := by
  rw [← forces_preF hKd, L2.preF_meetsF,
    val_meetsF_congr_atoms (atom' := wordAtom) σ
      (fun w hw => pre_atom_eq hKd fun m hm => hG (Set.mem_iUnion₂.2 ⟨w, hw, hm⟩))]

theorem forces_meetsF_compl_iff_B (hKd : DownClosed K) {G : CCode} (hG : G.nodes ⊆ K)
    (σ : Stem) (z : PG spec l) :
    z ⊩ (meetsF wordAtom G σ).valᶜ ↔
      piB hKd z ⊩ (meetsF (repB (l := l) (K := K)).atom G σ).valᶜ := by
  have h := forces_preF hKd (BForm.not (meetsF (repB (l := l) (K := K)).atom G σ)) z
  rw [L2.preF_not, BForm.val_not, BForm.val_not, L2.preF_meetsF,
    val_meetsF_congr_atoms (atom' := wordAtom) σ
      (fun w hw => pre_atom_eq hKd fun m hm => hG (Set.mem_iUnion₂.2 ⟨w, hw, hm⟩))] at h
  exact h

theorem forces_memF_compl_iff_B (hKd : DownClosed K) {F : CCode} (hF : F.nodes ⊆ K)
    {x : ℕ → PCode} (hx : ∀ i, (x i).nodes ⊆ K) (z : PG spec l) :
    z ⊩ (memF wordAtom F (fun i => codeBits (x i))).valᶜ ↔
      piB hKd z ⊩ (memF (repB (l := l) (K := K)).atom F
        (fun i => (x i).bits (repB (l := l) (K := K)).atom)).valᶜ := by
  have h := forces_preF hKd (BForm.not (memF (repB (l := l) (K := K)).atom F
    (fun i => (x i).bits (repB (l := l) (K := K)).atom))) z
  rw [L2.preF_not, BForm.val_not, BForm.val_not, L2.preF_memF] at h
  simp only [L2.preBits_bits] at h
  rw [val_memF_congr_atoms (atom' := wordAtom) (fun w hw => pre_atom_eq hKd fun m hm =>
      hF (Set.mem_iUnion₂.2 ⟨w, hw, hm⟩))
    (fun i w hw => pre_atom_eq hKd fun m hm => hx i (Set.mem_iUnion₂.2 ⟨w, hw, hm⟩))] at h
  exact h

end Proj

end Sec6

end

end OCA
