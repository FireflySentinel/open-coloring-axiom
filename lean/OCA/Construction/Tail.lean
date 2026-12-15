import OCA.Construction.Layers
import OCA.Factor

/-!
# Formula (3) in the two-step forcing

A condition listing the nodes and the color fixes the lower bound for all the indices.
Below a condition forcing the selected places to be nonblank, strengthen once to read their
codes simultaneously. Apply rule (ii), Lemma 4.1 (i) and equality of the names at those places.
-/

namespace OCA

noncomputable section

open Classical

namespace Layers

section MemF

variable {P : Type} [Preorder P] {W : Type}

/-- Membership in `F` of two tuples of names forced to agree on the coordinates of `F`. -/
theorem forces_memF_of_eqF (atom : W → Set P) (F : ColorCode W) {X Y : ℕ → Bits P} {z : P}
    (heq : ∀ i ∈ F.dim, z ⊩ (eqF (X i) (Y i)).val) (h : z ⊩ (memF atom F X).val) :
    z ⊩ (memF atom F Y).val := by
  set Y' : ℕ → Bits P := fun i => if i ∈ F.dim then Y i else X i with hY'
  have hcongr : memF atom F Y' = memF atom F Y :=
    OCA.memF_congr atom fun i hi => by simp only [hY', ite_eq_left hi]
  rw [← hcongr]
  let φ : ℕ → BForm P := fun n => Nat.casesOn n (memF atom F X) fun m => eqF (X m) (Y' m)
  have hz : z ⊩ ⨅ n, (φ n).val := by
    refine forces_iInf.2 fun n => ?_
    cases n with
    | zero => exact h
    | succ m =>
      show z ⊩ (eqF (X m) (Y' m)).val
      by_cases hm : m ∈ F.dim
      · simp only [hY', ite_eq_left hm]
        exact heq m hm
      · simp only [hY', ite_eq_right hm]
        exact BForm.forces_val_iff.2 fun G _ _ _ => (holds_eqF _ _).2 rfl
  refine hz.of_le (BForm.iInf_val_le_of_holds fun G _ _ _ hall => ?_)
  have h0 : (memF atom F X).Holds G := hall 0
  rw [holds_memF] at h0 ⊢
  have ht : readTuple Y' G = readTuple X G := by
    funext m
    have hm : (eqF (X m) (Y' m)).Holds G := hall (m + 1)
    exact ((holds_eqF _ _).1 hm).symm
  rw [ht]
  exact h0

/-- The same for non-membership. -/
theorem forces_not_memF_of_eqF (atom : W → Set P) (F : ColorCode W) {X Y : ℕ → Bits P} {z : P}
    (heq : ∀ i ∈ F.dim, z ⊩ (eqF (X i) (Y i)).val) (h : z ⊩ (memF atom F Y).valᶜ) :
    z ⊩ (memF atom F X).valᶜ :=
  forces_compl.2 fun z' hz' hX =>
    forces_compl.1 h z' hz' (forces_memF_of_eqF atom F (fun i hi => (heq i hi).mono hz') hX)

/-- Below a condition forcing finitely many downward closed atoms there is a condition lying in
all of them. -/
theorem exists_le_mem_all {ι : Type} (d : Finset ι) (A : ι → Set P)
    (hA : ∀ i, ∀ a ∈ A i, ∀ c ≤ a, c ∈ A i) {y : P}
    (h : y ⊩ ⨅ i ∈ d, (BForm.meets (A i)).val) : ∃ z ≤ y, ∀ i ∈ d, z ∈ A i := by
  classical
  induction d using Finset.induction_on generalizing y with
  | empty => exact ⟨y, le_rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | @insert a s ha IH =>
    have h1 := forces_iInf.1 (forces_iInf.1 h a) (Finset.mem_insert_self a s)
    rw [BForm.val_meets] at h1
    obtain ⟨z₁, hz₁, b, hb, hz₁b⟩ := forces_iSup_ι.1 h1 y le_rfl
    have hz₁A : z₁ ∈ A a := hA a b hb z₁ hz₁b
    have h2 : z₁ ⊩ ⨅ i ∈ s, (BForm.meets (A i)).val :=
      forces_iInf.2 fun i => forces_iInf.2 fun hi =>
        (forces_iInf.1 (forces_iInf.1 h i) (Finset.mem_insert_of_mem hi)).mono hz₁
    obtain ⟨z, hz, hzA⟩ := IH h2
    refine ⟨z, hz.trans hz₁, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hA i z₁ hz₁A z hz
    · exact hzA i hi

end MemF

/-- (3) in `C_α * S_γ`: for finitely many nodes `par i` of the positive stage `γ` and a color `F`
on `D_{<γ}` there are `p' ≤ p` and `τ` such that, below `p'`, if the places `(par i, ζ i)` with
`ζ i ≥ τ` at distinct positions `(A_{par i}, ζ i)` are nonblank, the tuple of their points avoids
`F`. -/
theorem tail_pt {γ : Th} (hγ : ¬ γ.IsZero) {α : WithTop Th} (hα : (γ : WithTop Th) < α)
    (d : Finset ℕ) (hd : d.Nonempty) (par : ℕ → Node) (hpar : ∀ i ∈ d, par i ∈ D γ) (F : CCode)
    (hF : F.dim = d ∧ F.Ctbl ∧ (∀ w ∈ F.words, w.Fin) ∧ F.nodes ⊆ Dlt γ) (p : C α) :
    ∃ p' ≤ p, ∃ τ : Om1, ∀ ζ : ℕ → Om1, (∀ i ∈ d, τ ≤ ζ i) →
      (∀ i ∈ d, ∀ j ∈ d, i ≠ j → ((par i).pred, ζ i) ≠ ((par j).pred, ζ j)) →
      ∀ x : Pt α γ, Cle α x.val.1 p'.val →
        x ⊩ (⨅ i ∈ d, (BForm.meets (filledAtom γ (par i) (ζ i) : Set (Pt α γ))).val) ⇨
          (memF wordAtom F (fun i => slotBits γ (par i) (ζ i))).valᶜ := by
  have hγα : (γ : WithTop Th) ≤ α := hα.le
  have hdim : ∀ {i : ℕ}, i ∈ F.dim → i ∈ d := fun {i} h => by rwa [hF.1] at h
  have hT : (par '' (d : Set ℕ)).Countable := (d.finite_toSet.image par).countable
  have hTD : par '' (d : Set ℕ) ⊆ D γ := by
    rintro _ ⟨i, hi, rfl⟩
    exact hpar i hi
  have hok : ∀ G ∈ ({F} : Set CCode), ColorOK γ G := by
    intro G hG
    rw [Set.mem_singleton_iff.1 hG]
    refine ⟨?_, hF.2.2.2, hF.2.1, hF.2.2.1⟩
    rw [hF.1]
    exact hd
  obtain ⟨q, hq, hqp, -, -, -, -, hav⟩ :=
    tail hγ hα p.mem hT hTD (Set.countable_singleton F) hok
  refine ⟨⟨q, hq⟩, hqp.2.2, (q γ).height, fun ζ hζ hdist x hx => ?_⟩
  refine forces_himp.2 fun x' hx' hfill => forces_of_dense fun x'' hx'' => ?_
  obtain ⟨x₁, hx₁, hx₁A⟩ := exists_le_mem_all d
    (fun i => (filledAtom γ (par i) (ζ i) : Set (Pt α γ)))
    (fun i => filledAtom_down (γ := γ) (par i) (ζ i)) (hfill.mono hx'')
  have hrq : Cle α x₁.val.1 q := CLe.trans ⟨x₁.mem.1, x.mem.1,
    (hx₁.trans (hx''.trans hx')).1⟩ hx
  have hfl : ∀ i ∈ d, (x₁.val.1 γ).seq (par i) (ζ i) ≠ none := hx₁A
  have hav1 := hav x₁.val.1 hrq F (Set.mem_singleton F) par ζ
    (fun i hi => ⟨⟨i, hdim hi, rfl⟩, hζ i (hdim hi), ((x₁.mem.1.1.2 γ).2.2.1 _ _ (hfl i (hdim hi))).2,
      hfl i (hdim hi)⟩)
    (fun i hi j hj hij => hdist i (hdim hi) j (hdim hj) hij)
  have hav2 := (forcedOne_memF_restrict_iff hγα x₁.mem.1 F
    (fun i => tupleCodes (x₁.val.1 γ) par ζ i)).1 hav1
  have hav3 : x₁ ⊩
      (memF wordAtom F (fun i => codeBits (tupleCodes (x₁.val.1 γ) par ζ i))).valᶜ :=
    hav2.mono ⟨le_rfl, Word.le_empty _⟩
  refine ⟨x₁, hx₁, forces_not_memF_of_eqF wordAtom F (fun i hi => ?_) hav3⟩
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (hfl i (hdim hi))
  have he : tupleCodes (x₁.val.1 γ) par ζ i = y := by
    unfold tupleCodes
    rw [hy]
    rfl
  rw [he, val_eqF_symm]
  exact forces_eqF_slot hy

end Layers

end

end OCA
