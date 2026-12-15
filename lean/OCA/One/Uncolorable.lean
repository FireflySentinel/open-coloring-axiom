import OCA.One.Names
import OCA.Construction.Tables

namespace OCA.OF

open Cardinal

noncomputable section

/-! ## `Z` is not covered by countably many ground colors -/

/-- The ground points of `2^ω ⊆ Z`. -/
abbrev K2 : Type := {z : Z // ∀ n, z n ≠ 2}

theorem K2_uncountable : ¬ (Set.univ : Set K2).Countable := by
  classical
  intro h
  let f : Set ℕ → K2 := fun S => ⟨fun n => if n ∈ S then 1 else 0, fun n => by
    by_cases hn : n ∈ S <;> simp [hn]⟩
  have hinj : Function.Injective f := by
    intro S T hST
    ext n
    have := congrFun (congrArg Subtype.val hST) n
    by_cases hS : n ∈ S <;> by_cases hT : n ∈ T <;> simp_all [f]
  have h1 : #(Set ℕ) ≤ #K2 := Cardinal.mk_le_of_injective hinj
  have h2 : #K2 ≤ ℵ₀ := by
    rw [← mk_univ]
    exact le_aleph0_iff_set_countable.mpr h
  rw [mk_set_nat] at h1
  exact absurd (h1.trans h2) (not_le.mpr aleph0_lt_continuum)

/-- The constant code of a ground point. -/
def constCode (z : K2) : PCode := PtCode.const Word.empty z.1

theorem constCode_ctbl (z : K2) : (constCode z).Ctbl :=
  ((Set.countable_univ (α := ℕ)).prod ((Set.countable_univ (α := Bool)).prod
    (Set.countable_singleton Word.empty))).mono fun _e he =>
      Set.mem_prod.mpr ⟨trivial, Set.mem_prod.mpr ⟨trivial, he.1⟩⟩

theorem constCode_fin (z : K2) : ∀ w ∈ (constCode z).words, w.Fin := by
  rintro w ⟨n, b, hw⟩
  have : w = Word.empty := hw.1
  rw [this]
  exact Word.empty_fin

theorem readBits_constCode {G : Set PP} (hG : G.Nonempty) (z : K2) :
    readBits (codeBits (constCode z) : Bits PP) G = z.1 := by
  rw [codeBits, readBits_bits]
  have hemp : Word.empty ∈ genWords (wordAtom : Word → Set PP) G := by
    obtain ⟨c, hc⟩ := hG
    exact ⟨c, hc, Word.le_empty _⟩
  funext n
  have hz : z.1 n = 0 ∨ z.1 n = 1 := by
    have := z.2 n
    revert this
    generalize z.1 n = t
    fin_cases t <;> simp
  simp only [PtCode.eval, constCode, PtCode.const, Set.mem_ofPred_eq]
  rcases hz with hz | hz
  · simp [hz, hemp]
  · simp [hz, hemp]

theorem adjF_constCode {z z' : K2} (hzz' : z ≠ z') :
    (adjF (codeBits (constCode z) : Bits PP) (codeBits (constCode z'))).val = ⊤ := by
  apply BForm.val_eq_top_of_holds
  intro G hG _
  rw [holds_adjF, readBits_constCode hG.nonempty, readBits_constCode hG.nonempty]
  obtain ⟨n, hn⟩ : ∃ n, z.1 n ≠ z'.1 n := by
    by_contra hall
    push Not at hall
    exact hzz' (Subtype.ext (funext hall))
  refine ⟨n, ?_⟩
  have h1 := z.2 n
  have h2 := z'.2 n
  revert hn h1 h2
  generalize z.1 n = a
  generalize z'.1 n = b
  fin_cases a <;> fin_cases b <;> simp

/-- The ground Cantor space is an uncountable clique, so countably many unary colors cannot cover it. -/
theorem hZ_proof (c₀ : PP) (E : ℕ → CCode) (hE : ∀ j, UnaryColor (E j)) :
    ∃ c ≤ c₀, ∃ y : PCode, y.Ctbl ∧ (∀ w ∈ y.words, w.Fin) ∧
      c ⊩ ⨅ j, (memF wordAtom (E j) (fun _ => (codeBits y : Bits PP))).valᶜ := by
  by_contra hno
  push Not at hno
  let v : K2 → ℕ → RO PP := fun z j =>
    (memF (wordAtom : Word → Set PP) (E j) (fun _ => (codeBits (constCode z) : Bits PP))).val
  refine omega1_values K2_uncountable v (ι_ne_bot c₀) (fun z => ?_) (fun j z z' hzz' => ?_)
  · by_contra hz
    have hne : ι c₀ ⊓ (⨆ j, v z j)ᶜ ≠ ⊥ := by
      intro h0
      apply hz
      rw [← sdiff_eq, sdiff_eq_bot_iff] at h0
      exact h0
    obtain ⟨c, hc⟩ := exists_forces_of_ne_bot hne
    obtain ⟨c', hc'c, hc'c₀⟩ := (forces_ι_iff.mp (forces_inf.mp hc).1) c le_rfl
    apply hno c' hc'c₀ (constCode z) (constCode_ctbl z) (constCode_fin z)
    have h1 : c' ⊩ (⨆ j, v z j)ᶜ := (forces_inf.mp hc).2.mono hc'c
    rw [compl_iSup] at h1
    exact h1
  · have h0 := unary_indep (wordAtom : Word → Set PP) (E j) (hE j).1
      (codeBits (constCode z) : Bits PP) (codeBits (constCode z'))
    rw [adjF_constCode hzz', inf_top_eq] at h0
    exact le_bot_iff.mp (le_trans inf_le_left h0.le)

end

end OCA.OF
