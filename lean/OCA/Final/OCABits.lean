import OCA.Final.OCAReduce

/-!
# The bits of the reduction map and the Boolean facts about points and colors

* `atomOf v`: the conditions of `ℙ` below `v`; `(BForm.meets (atomOf v)).val = v`;
* `fbits R X U x`: the bits of the point of `Z` assigned to the name `x` (bit `n` is `0` on `b0`,
  `1` on `b1`), with `⟦fbits x G fbits y⟧ = adjV`;
* pointwise facts transferred to `RO ℙ` (`OCA/Forcing/Generic.lean`, `OCA/Codes/Eval.lean`):
  equality of points is an equivalence, adjacency and membership in a color respect it, a unary
  color is independent, no point is adjacent to itself;
* `fbits` respects forced equality of names.
-/

namespace OCA

namespace OF

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames Tk Fn
open OAI.PartitionConsistency.SetForcingNames.SymmetricSystem (Forces)
open scoped symmDiff

noncomputable section

/-! ## Atoms from values -/

/-- The conditions of `ℙ` below `v`. -/
def atomOf (v : RO PP) : Set PP := {c | ι c ≤ v}

theorem val_meets_atomOf (v : RO PP) : (BForm.meets (atomOf v)).val = v := by
  rw [BForm.val_meets]
  apply le_antisymm
  · exact iSup₂_le fun c hc => hc
  · rw [le_iff_forall_forces]
    intro p hp
    apply forces_of_dense
    intro q hq
    exact ⟨q, le_rfl, (forces_iff_ι_le.mpr (le_iSup₂_of_le (f := fun (c : PP) (_ : c ∈ atomOf v) => ι c)
      q (forces_iff_ι_le.mp (hp.mono hq)) le_rfl))⟩

/-! ## Values of bits and adjacency -/

theorem val_bitF0 (x : Bits PP) (n : ℕ) : (bitF x n 0).val = (BForm.meets (x n false)).val := by
  simp [bitF]

theorem val_bitF1 (x : Bits PP) (n : ℕ) :
    (bitF x n 1).val = (BForm.meets (x n false)).valᶜ ⊓ (BForm.meets (x n true)).val := by
  simp only [bitF, show (1 : Fin 3) ≠ 0 by decide, if_false, if_true, BF.and_eq,
    BForm.val_and, BForm.val_not]

theorem val_adjF (x x' : Bits PP) : (adjF x x').val =
    ⨆ n, ((bitF x n 0).val ⊓ (bitF x' n 1).val) ⊔ ((bitF x n 1).val ⊓ (bitF x' n 0).val) := by
  simp only [adjF, BForm.val_iSup, BF.or_eq, BF.and_eq, BForm.val_or, BForm.val_and]

/-- The bits of the point assigned to the name `x`. -/
def fbits (R X U x : sys.Name) : Bits PP := fun n b =>
  atomOf (if b then OrdCore.b1 (Rv R) (PGv R X U) (Lv x) n else OrdCore.b0 (Rv R) (PGv R X U) (Lv x) n)

theorem val_adjF_fbits (R X U x y : sys.Name) :
    (adjF (fbits R X U x) (fbits R X U y)).val =
      OrdCore.adjV (Rv R) (PGv R X U) (Lv x) (Lv y) := by
  rw [val_adjF, OrdCore.adjV]
  congr 1
  funext n
  simp only [val_bitF0, val_bitF1, fbits, val_meets_atomOf, if_true, if_false,
    Bool.false_eq_true]

/-! ## Pointwise facts -/

section Pointwise

variable {P : Type} [Preorder P] {W : Type} (atom : W → Set P)

theorem holds_and' {G : Set P} (φ ψ : BForm P) : (BF.and φ ψ).Holds G ↔ φ.Holds G ∧ ψ.Holds G :=
  by rw [BF.and_eq, BForm.holds_and]

theorem val_and' (φ ψ : BForm P) : (BF.and φ ψ).val = φ.val ⊓ ψ.val := by
  rw [BF.and_eq, BForm.val_and]

/-- A conjunction of two values is below a third value, from the filters. -/
theorem le_of_holds2 {φ ψ χ : BForm P}
    (h : ∀ G : Set P, IsFilterP G → φ.Holds G → ψ.Holds G → χ.Holds G) :
    φ.val ⊓ ψ.val ≤ χ.val := by
  rw [← val_and']
  exact BForm.val_le_of_holds fun G hG _ _ hφψ =>
    h G hG ((holds_and' φ ψ).mp hφψ).1 ((holds_and' φ ψ).mp hφψ).2

theorem le_of_holds3 {φ ψ ρ χ : BForm P}
    (h : ∀ G : Set P, IsFilterP G → φ.Holds G → ψ.Holds G → ρ.Holds G → χ.Holds G) :
    φ.val ⊓ ψ.val ⊓ ρ.val ≤ χ.val := by
  rw [← val_and', ← val_and']
  exact BForm.val_le_of_holds fun G hG _ _ h3 => by
    rw [holds_and', holds_and'] at h3
    exact h G hG h3.1.1 h3.1.2 h3.2

theorem eqF_symm_le (a b : Bits P) : (eqF a b).val ≤ (eqF b a).val :=
  BForm.val_le_of_holds fun G _ _ _ h => by
    rw [holds_eqF] at h ⊢
    exact h.symm

theorem eqF_trans_le (a b c : Bits P) : (eqF a b).val ⊓ (eqF b c).val ≤ (eqF a c).val :=
  le_of_holds2 fun G _ h1 h2 => by
    rw [holds_eqF] at h1 h2 ⊢
    exact h1.trans h2

theorem adjF_congr_le (a a' b b' : Bits P) :
    (adjF a b).val ⊓ (eqF a a').val ⊓ (eqF b b').val ≤ (adjF a' b').val :=
  le_of_holds3 fun G _ h1 h2 h3 => by
    rw [holds_adjF] at h1 ⊢
    rw [holds_eqF] at h2 h3
    rwa [← h2, ← h3]

theorem memF_congr_le (F : ColorCode W) (a b : Bits P) :
    (memF atom F (fun _ => a)).val ⊓ (eqF a b).val ≤ (memF atom F (fun _ => b)).val :=
  le_of_holds2 fun G _ h1 h2 => by
    rw [holds_memF] at h1 ⊢
    rw [holds_eqF] at h2
    have : readTuple (fun _ => a) G = readTuple (fun _ => b) G := by
      funext i
      exact h2
    rwa [← this]

theorem adjF_self (a : Bits P) : (adjF a a).val = ⊥ := by
  apply le_antisymm _ bot_le
  rw [← BForm.val_bot (P := P)]
  exact BForm.val_le_of_holds fun G _ _ _ h => by
    rw [holds_adjF] at h
    obtain ⟨n, h | h⟩ := h
    · exact absurd (h.1.symm.trans h.2) (by decide)
    · exact absurd (h.1.symm.trans h.2) (by decide)

/-- A unary color is independent. -/
theorem unary_indep (F : ColorCode W) (hF : ∃ i, F.dim = {i}) (a b : Bits P) :
    (memF atom F (fun _ => a)).val ⊓ (memF atom F (fun _ => b)).val ⊓ (adjF a b).val = ⊥ := by
  obtain ⟨i0, hF⟩ := hF
  apply le_antisymm _ bot_le
  rw [← BForm.val_bot (P := P)]
  refine le_of_holds3 fun G _ h1 h2 h3 => ?_
  rw [holds_memF] at h1 h2
  rw [holds_adjF] at h3
  have hc := (isColor_eval (genWords atom G) F).2.2
  rw [hF] at hc
  exact (hc _ h1 _ h2 (fun i hi => by
    rw [Finset.mem_singleton] at hi
    subst hi
    exact h3)).elim

end Pointwise

/-! ## `fbits` respects equality of names -/

theorem IvN_congr (R x x' : sys.Name) (a b : ℕ) : eqV x x' ⊓ IvN R x a b ≤ IvN R x' a b := by
  apply ro_le_of_forall
  intro d hd
  have he : d.1 ≤ eqV x x' := le_trans hd inf_le_left
  have hI : d.1 ≤ IvN R x a b := le_trans hd inf_le_right
  refine le_inf (le_trans (le_inf he (le_trans hI inf_le_left)) (eqV_inf_Lv_le x x' a)) ?_
  apply le_iSup_iff_dense.mpr
  intro q hq
  obtain ⟨r, hr, k, hk⟩ := le_iSup_iff_dense.mp (le_trans hI inf_le_right) q hq
  refine ⟨r, hr, k, le_inf ?_ (le_trans hk inf_le_right)⟩
  apply le_compl_iff_forall.mpr
  intro t ht htk
  have hte : t.1 ≤ eqV x' x := by
    rw [eqV_comm]; exact le_trans (PO.le_def.mp (ht.trans (hr.trans hq))) he
  exact (le_compl_iff_forall.mp (le_trans hk inf_le_left)) t ht
    (le_trans (le_inf hte htk) (eqV_inf_Lv_le x' x k))

theorem b_congr (R X U x x' : sys.Name) (n : ℕ) (bb : Bool) :
    eqV x x' ⊓ (if bb then OrdCore.b1 (Rv R) (PGv R X U) (Lv x) n
      else OrdCore.b0 (Rv R) (PGv R X U) (Lv x) n) ≤
    (if bb then OrdCore.b1 (Rv R) (PGv R X U) (Lv x') n
      else OrdCore.b0 (Rv R) (PGv R X U) (Lv x') n) := by
  cases bb
  · simp only [Bool.false_eq_true, if_false, OrdCore.b0]
    exact le_inf (le_trans inf_le_right inf_le_left)
      (le_trans (inf_le_inf_left _ inf_le_right) (IvN_congr R x x' _ _))
  · simp only [if_true, OrdCore.b1]
    exact le_inf (le_trans inf_le_right inf_le_left)
      (le_trans (inf_le_inf_left _ inf_le_right) (IvN_congr R x x' _ _))

theorem eqV_le_eqF_fbits (R X U x x' : sys.Name) :
    eqV x x' ≤ (eqF (fbits R X U x) (fbits R X U x')).val := by
  have key : ∀ (G : Set PP), IsFilterP G → (G ∩ atomOf (eqV x x')).Nonempty →
      ∀ n bb, (G ∩ fbits R X U x n bb).Nonempty → (G ∩ fbits R X U x' n bb).Nonempty := by
    intro G hG ⟨c₀, hc₀G, hc₀⟩ n bb ⟨c, hcG, hc⟩
    obtain ⟨r, hrG, hrc₀, hrc⟩ := hG.directed hc₀G hcG
    exact ⟨r, hrG, le_trans (le_inf (le_trans (ι_mono hrc₀) hc₀) (le_trans (ι_mono hrc) hc))
      (b_congr R X U x x' n bb)⟩
  have key' : ∀ (G : Set PP), IsFilterP G → (G ∩ atomOf (eqV x x')).Nonempty →
      ∀ n bb, (G ∩ fbits R X U x' n bb).Nonempty → (G ∩ fbits R X U x n bb).Nonempty := by
    intro G hG ⟨c₀, hc₀G, hc₀⟩ n bb ⟨c, hcG, hc⟩
    obtain ⟨r, hrG, hrc₀, hrc⟩ := hG.directed hc₀G hcG
    have hc₀' : ι c₀ ≤ eqV x' x := by rw [eqV_comm]; exact hc₀
    exact ⟨r, hrG, le_trans (le_inf (le_trans (ι_mono hrc₀) hc₀') (le_trans (ι_mono hrc) hc))
      (b_congr R X U x' x n bb)⟩
  conv_lhs => rw [← val_meets_atomOf (eqV x x')]
  apply BForm.val_le_of_holds
  intro G hG _ _ hφ
  rw [holds_eqF]
  funext n
  have e0 : (G ∩ fbits R X U x n false).Nonempty ↔ (G ∩ fbits R X U x' n false).Nonempty :=
    ⟨key G hG hφ n false, key' G hG hφ n false⟩
  have e1 : (G ∩ fbits R X U x n true).Nonempty ↔ (G ∩ fbits R X U x' n true).Nonempty :=
    ⟨key G hG hφ n true, key' G hG hφ n true⟩
  simp only [readBits]
  by_cases A : (G ∩ fbits R X U x n false).Nonempty
  · rw [if_pos A, if_pos (e0.mp A)]
  · rw [if_neg A, if_neg (mt e0.mpr A)]
    by_cases B : (G ∩ fbits R X U x n true).Nonempty
    · rw [if_pos B, if_pos (e1.mp B)]
    · rw [if_neg B, if_neg (mt e1.mpr B)]

end

end OF

end OCA
