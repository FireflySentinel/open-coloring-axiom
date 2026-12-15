import OCA.Codes.Eval

/-!
# Projections of preorders and pulling back Boolean values (used in Proposition 4.2)

A projection `π : P → Q` (monotone, and every strengthening of an image is, up to strengthening,
the image of a strengthening) pulls regular sets back (`pull`), commuting with all Boolean
operations; on formulas it replaces each atom `A` by the preimage of its downward closure
(`preF`), and `(preF π φ).val = pull h φ.val` (`val_preF`).  The code statements commute with
`preF` (`preF_memF`, `preF_adjF`, …).
-/

namespace OCA

noncomputable section

open Classical

namespace L2

/-! ## Projections and pulling back Boolean values -/

section Proj

variable {P Q : Type} [Preorder P] [Preorder Q]

/-- A projection of preorders: monotone, and every strengthening of an image is the image of a
strengthening, up to strengthening. -/
structure IsProj (π : P → Q) : Prop where
  mono : ∀ ⦃a b : P⦄, a ≤ b → π a ≤ π b
  lift : ∀ (z : P) (y : Q), y ≤ π z → ∃ z' ≤ z, π z' ≤ y

variable {π : P → Q}

/-- Pulling back a regular set along a projection. -/
def pull (h : IsProj π) (φ : RO Q) : RO P where
  carrier := π ⁻¹' φ.carrier
  isRegular :=
    { down := fun _ _ ha hba => φ.isRegular.down ha (h.mono hba)
      dense := fun z hz => φ.isRegular.dense (π z) fun y hy => by
        obtain ⟨z', hz', hz'y⟩ := h.lift z y hy
        obtain ⟨z'', hz'', hz''φ⟩ := hz z' hz'
        exact ⟨π z'', (h.mono hz'').trans hz'y, hz''φ⟩ }

theorem forces_pull (h : IsProj π) {φ : RO Q} {z : P} : z ⊩ pull h φ ↔ π z ⊩ φ := Iff.rfl

theorem pull_iInf (h : IsProj π) {ι' : Sort*} (φ : ι' → RO Q) :
    pull h (⨅ i, φ i) = ⨅ i, pull h (φ i) :=
  RO.ext_forces fun z => by simp only [forces_pull, forces_iInf]

theorem pull_inf (h : IsProj π) (φ ψ : RO Q) : pull h (φ ⊓ ψ) = pull h φ ⊓ pull h ψ :=
  RO.ext_forces fun z => by simp only [forces_pull, forces_inf]

theorem pull_top (h : IsProj π) : pull h (⊤ : RO Q) = ⊤ :=
  RO.ext_forces fun z => by simp only [forces_pull, forces_top]

theorem pull_bot (h : IsProj π) : pull h (⊥ : RO Q) = ⊥ :=
  RO.ext_forces fun _z => ⟨fun hz => (not_forces_bot _ hz).elim, fun hz => (not_forces_bot _ hz).elim⟩

theorem pull_compl (h : IsProj π) (φ : RO Q) : pull h φᶜ = (pull h φ)ᶜ :=
  RO.ext_forces fun z => by
    rw [forces_pull, forces_compl, forces_compl]
    constructor
    · intro H z' hz' hz'φ
      exact H _ (h.mono hz') hz'φ
    · intro H y hy hyφ
      obtain ⟨z', hz', hz'y⟩ := h.lift z y hy
      exact H z' hz' (hyφ.mono hz'y)

theorem pull_iSup (h : IsProj π) {ι' : Sort*} (φ : ι' → RO Q) :
    pull h (⨆ i, φ i) = ⨆ i, pull h (φ i) :=
  RO.ext_forces fun z => by
    rw [forces_pull, forces_iSup, forces_iSup]
    constructor
    · intro H z' hz'
      obtain ⟨y, hy, i, hyi⟩ := H (π z') (h.mono hz')
      obtain ⟨z'', hz'', hz''y⟩ := h.lift z' y hy
      exact ⟨z'', hz''.trans le_rfl, i, hyi.mono hz''y⟩
    · intro H y hy
      obtain ⟨z', hz', hz'y⟩ := h.lift z y hy
      obtain ⟨z'', hz'', i, hi⟩ := H z' hz'
      exact ⟨π z'', (h.mono hz'').trans hz'y, i, hi⟩

theorem pull_sup (h : IsProj π) (φ ψ : RO Q) : pull h (φ ⊔ ψ) = pull h φ ⊔ pull h ψ := by
  rw [sup_eq_iSup φ ψ, pull_iSup, sup_eq_iSup (pull h φ) (pull h ψ)]
  congr 1
  funext b
  cases b <;> rfl

theorem pull_himp (h : IsProj π) (φ ψ : RO Q) : pull h (φ ⇨ ψ) = (pull h φ ⇨ pull h ψ) := by
  rw [himp_eq, himp_eq, pull_sup, pull_compl]

theorem pull_mono (h : IsProj π) {φ ψ : RO Q} (hφψ : φ ≤ ψ) : pull h φ ≤ pull h ψ :=
  fun _ hz => hφψ hz

/-- The atoms of a pulled-back formula: preimages of the downward closures. -/
def pre (π : P → Q) (A : Set Q) : Set P := {z | ∃ a ∈ A, π z ≤ a}

omit [Preorder P] in
theorem pre_eq_preimage {A : Set Q} (hA : ∀ a ∈ A, ∀ b ≤ a, b ∈ A) : pre π A = π ⁻¹' A := by
  ext z
  constructor
  · rintro ⟨a, ha, hz⟩
    exact hA a ha _ hz
  · intro hz
    exact ⟨π z, hz, le_rfl⟩

theorem pull_meets (h : IsProj π) (A : Set Q) :
    pull h (BForm.meets A).val = (BForm.meets (pre π A)).val := by
  refine RO.ext_forces fun z => ?_
  rw [forces_pull, BForm.val_meets, BForm.val_meets, forces_iSup_ι, forces_iSup_ι]
  constructor
  · intro H z' hz'
    obtain ⟨y', hy', a, ha, hy'a⟩ := H (π z') (h.mono hz')
    obtain ⟨z'', hz'', hz''y⟩ := h.lift z' y' hy'
    exact ⟨z'', hz'', z'', ⟨a, ha, hz''y.trans hy'a⟩, le_rfl⟩
  · intro H y hy
    obtain ⟨z', hz', hz'y⟩ := h.lift z y hy
    obtain ⟨z'', hz'', b, ⟨a, ha, hba⟩, hz''b⟩ := H z' hz'
    exact ⟨π z'', (h.mono hz'').trans hz'y, a, ha, (h.mono hz''b).trans hba⟩

/-- Replacing the atoms of a formula. -/
def mapAtoms (g : Set Q → Set P) : BForm Q → BForm P
  | .meets A => .meets (g A)
  | .not φ => .not (mapAtoms g φ)
  | .iInf φ => .iInf fun n => mapAtoms g (φ n)
  | .iSup φ => .iSup fun n => mapAtoms g (φ n)

/-- The pulled-back formula. -/
abbrev preF (π : P → Q) : BForm Q → BForm P := mapAtoms (pre π)

theorem val_preF (h : IsProj π) (φ : BForm Q) : (preF π φ).val = pull h φ.val := by
  induction φ with
  | meets A => exact (pull_meets h A).symm
  | not φ ih =>
    show (preF π φ).valᶜ = pull h φ.valᶜ
    rw [ih, pull_compl]
  | iInf φ ih =>
    show ⨅ n, (preF π (φ n)).val = pull h (⨅ n, (φ n).val)
    rw [pull_iInf]
    simp only [ih]
  | iSup φ ih =>
    show ⨆ n, (preF π (φ n)).val = pull h (⨆ n, (φ n).val)
    rw [pull_iSup]
    simp only [ih]

/-- Pulled-back bit atoms. -/
def preBits (π : P → Q) (x : Bits Q) : Bits P := fun n b => pre π (x n b)

section Codes

omit [Preorder P]
variable (π)

@[simp] theorem preF_meets (A : Set Q) : preF π (.meets A) = .meets (pre π A) := rfl
@[simp] theorem preF_not (φ : BForm Q) : preF π (.not φ) = .not (preF π φ) := rfl
@[simp] theorem preF_iInf (φ : ℕ → BForm Q) : preF π (.iInf φ) = .iInf fun n => preF π (φ n) :=
  rfl
@[simp] theorem preF_iSup (φ : ℕ → BForm Q) : preF π (.iSup φ) = .iSup fun n => preF π (φ n) :=
  rfl

theorem preF_top : preF π (BF.top : BForm Q) = BF.top := by
  simp only [BF.top, preF_not, preF_meets]
  congr 2
  ext z
  simp [pre]

theorem preF_bot : preF π (BF.bot : BForm Q) = BF.bot := by
  simp only [BF.bot, preF_meets]
  congr 1
  ext z
  simp [pre]

theorem preF_and (φ ψ : BForm Q) : preF π (BF.and φ ψ) = BF.and (preF π φ) (preF π ψ) := by
  simp only [BF.and, preF_iInf]
  congr 1
  funext n
  split_ifs <;> rfl

theorem preF_or (φ ψ : BForm Q) : preF π (BF.or φ ψ) = BF.or (preF π φ) (preF π ψ) := by
  simp only [BF.or, preF_iSup]
  congr 1
  funext n
  split_ifs <;> rfl

theorem preF_imp (φ ψ : BForm Q) : preF π (BF.imp φ ψ) = BF.imp (preF π φ) (preF π ψ) := by
  simp only [BF.imp, preF_or, preF_not]

theorem preF_iff (φ ψ : BForm Q) : preF π (BF.iff φ ψ) = BF.iff (preF π φ) (preF π ψ) := by
  simp only [BF.iff, preF_and, preF_imp]

theorem preF_ofProp (h : Prop) : preF π (BF.ofProp h : BForm Q) = BF.ofProp h := by
  unfold BF.ofProp
  split_ifs
  · exact preF_top π
  · exact preF_bot π

theorem preF_bigAnd {ι : Type} [Countable ι] (g : ι → BForm Q) :
    preF π (BF.bigAnd g) = BF.bigAnd fun i => preF π (g i) := by
  unfold BF.bigAnd
  rw [preF_iInf]
  congr 1
  funext n
  split
  · rfl
  · exact preF_top π

theorem preF_bigOr {ι : Type} [Countable ι] (g : ι → BForm Q) :
    preF π (BF.bigOr g) = BF.bigOr fun i => preF π (g i) := by
  unfold BF.bigOr
  rw [preF_iSup]
  congr 1
  funext n
  split
  · rfl
  · exact preF_bot π

theorem preF_bitF (x : Bits Q) (n : ℕ) (v : Fin 3) :
    preF π (bitF x n v) = bitF (preBits π x) n v := by
  unfold bitF
  split_ifs <;> simp only [preF_and, preF_not, preF_meets, preBits]

theorem preF_eqF (x x' : Bits Q) : preF π (eqF x x') = eqF (preBits π x) (preBits π x') := by
  simp only [eqF, preF_iInf, preF_bigOr, preF_and, preF_bitF]

theorem preF_adjF (x x' : Bits Q) :
    preF π (adjF x x') = adjF (preBits π x) (preBits π x') := by
  simp only [adjF, preF_iSup, preF_or, preF_and, preF_bitF]

theorem preF_tupleStemF (x : ℕ → Bits Q) (d : Finset ℕ) (m : ℕ) (ρ : LevelStem d m) :
    preF π (tupleStemF x d m ρ) = tupleStemF (fun i => preBits π (x i)) d m ρ := by
  simp only [tupleStemF, preF_bigAnd, preF_bitF]

variable {W : Type} (atom : W → Set Q)

theorem pre_biUnion (S : Set W) (f : W → Set Q) :
    pre π (⋃ w ∈ S, f w) = ⋃ w ∈ S, pre π (f w) := by
  ext z
  simp only [pre, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨a, ⟨w, hw, ha⟩, hz⟩
    exact ⟨w, hw, a, ha, hz⟩
  · rintro ⟨w, hw, a, ha, hz⟩
    exact ⟨a, ⟨w, hw, ha⟩, hz⟩

theorem preBits_bits (y : PtCode W) :
    preBits π (y.bits atom) = y.bits (fun w => pre π (atom w)) := by
  funext n b
  simp only [preBits, PtCode.bits]
  exact pre_biUnion π _ _

theorem preF_anyIn (S : Set W) : preF π (anyIn atom S) = anyIn (fun w => pre π (atom w)) S := by
  simp only [anyIn, preF_meets, pre_biUnion]

theorem preF_indepOf (d : Finset ℕ) (M : Stem → BForm Q) :
    preF π (indepOf d M) = indepOf d fun σ => preF π (M σ) := by
  unfold indepOf
  rw [preF_bigAnd]
  congr 1
  funext στ
  split_ifs
  · simp only [preF_not, preF_and]
  · exact preF_top π

theorem preF_rawTreeMeetsF (d : Finset ℕ) (T : Set (Stem × W)) (σ : Stem) :
    preF π (rawTreeMeetsF atom d T σ) = rawTreeMeetsF (fun w => pre π (atom w)) d T σ := by
  simp only [rawTreeMeetsF, preF_bigAnd, preF_bigOr, preF_and, preF_ofProp, preF_anyIn]

theorem preF_meetsF (F : ColorCode W) (σ : Stem) :
    preF π (meetsF atom F σ) = meetsF (fun w => pre π (atom w)) F σ := by
  induction F generalizing σ with
  | tree d T =>
    simp only [meetsF, preF_and, preF_rawTreeMeetsF, preF_indepOf]
  | dop F e σ' τ' ih =>
    simp only [meetsF, preF_bigAnd, preF_bigOr, preF_and, preF_ofProp, ih, preF_indepOf]
  | sec F e y ih =>
    simp only [meetsF, preF_and, preF_bigAnd, preF_bigOr, preF_tupleStemF, preBits_bits, ih,
      preF_indepOf]

theorem preF_memF (F : ColorCode W) (x : ℕ → Bits Q) :
    preF π (memF atom F x) = memF (fun w => pre π (atom w)) F (fun i => preBits π (x i)) := by
  simp only [memF, preF_bigAnd, preF_bigOr, preF_and, preF_tupleStemF, preF_meetsF]

end Codes

end Proj

end L2

end

end OCA
