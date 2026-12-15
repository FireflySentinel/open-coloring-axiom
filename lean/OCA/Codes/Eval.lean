import OCA.Codes.Forcing
import OCA.Space.Basic

/-!
# Codes: Boolean values agree with reading in a set of words

For a preorder `P`, an atom map `atom : W → Set P` and an arbitrary set of conditions `G`, put
`g = genWords atom G = {w | G meets atom w}`.  The Boolean formulas of `OCA/Codes/Forcing.lean`
hold at `G` exactly when the corresponding statements hold for the codes read in `g`
(`holds_bitF`, `holds_eqF`, `holds_adjF`, `holds_tupleStemF`, `holds_meetsF`, `holds_memF`,
`holds_memConstF`, `holds_eqColorF`).  Every color code reads as a color (`isColor_eval`).

With the transfer principle of `OCA/Forcing/Generic.lean` this gives the following facts in
`RO P`:

* (7): `forcedSet atom F a` is a color on `F.dim`, and for compatible `a, b` the union
  `forcedSet atom F a ∪ forcedSet atom F b` is independent (`isColor_forcedSet`,
  `indepOn_forcedSet_union`);
* (1): the reading of a `dop` code with crossing boxes is `Dop` (`eval_dop_of_crossing`), and for a
  tuple avoiding all `D_{e,σ,τ}(F)` the reading of the section code is `Sec`, not cut to `∅`
  (`eval_sec_of_avoid`, `eval_sec_of_avoid_dop`); in `RO P`:
  `⟦y avoids all dop codes⟧ ≤ ⟦the sec code reads as the section⟧` (`val_avoidDopF_le_secEqF`), and
  the resulting membership facts (`val_memF_sec_le`, `val_avoidDopF_inf_memF_le`).

Finally the semantics depends on `(atom, G)` only through `genWords atom G` (`holds_*_congr`), and
transports along maps of words (`PtCode.eval_map`, `ColorCode.eval_map`, `holds_meetsF_map`, …).
-/

namespace OCA

noncomputable section

open BF

/-! ## The connectives of `OCA.BF` -/

namespace BF

variable {P : Type}

theorem top_eq : (BF.top : BForm P) = BForm.top := rfl

theorem bot_eq : (BF.bot : BForm P) = BForm.bot := rfl

theorem and_eq (φ ψ : BForm P) : BF.and φ ψ = φ.and ψ := rfl

theorem or_eq (φ ψ : BForm P) : BF.or φ ψ = φ.or ψ := rfl

theorem imp_eq (φ ψ : BForm P) : BF.imp φ ψ = φ.imp ψ := rfl

theorem holds_top {G : Set P} : (BF.top : BForm P).Holds G := BForm.holds_top.2 trivial

theorem not_holds_bot {G : Set P} : ¬ (BF.bot : BForm P).Holds G := BForm.holds_bot.1

@[simp] theorem holds_top_iff {G : Set P} : (BF.top : BForm P).Holds G ↔ True :=
  BForm.holds_top

@[simp] theorem holds_bot_iff {G : Set P} : (BF.bot : BForm P).Holds G ↔ False :=
  BForm.holds_bot

@[simp] theorem holds_and {G : Set P} (φ ψ : BForm P) :
    (BF.and φ ψ).Holds G ↔ φ.Holds G ∧ ψ.Holds G := BForm.holds_and φ ψ

@[simp] theorem holds_or {G : Set P} (φ ψ : BForm P) :
    (BF.or φ ψ).Holds G ↔ φ.Holds G ∨ ψ.Holds G := BForm.holds_or φ ψ

@[simp] theorem holds_imp {G : Set P} (φ ψ : BForm P) :
    (BF.imp φ ψ).Holds G ↔ (φ.Holds G → ψ.Holds G) := BForm.holds_imp φ ψ

@[simp] theorem holds_iff {G : Set P} (φ ψ : BForm P) :
    (BF.iff φ ψ).Holds G ↔ (φ.Holds G ↔ ψ.Holds G) := by
  rw [BF.iff, holds_and, holds_imp, holds_imp]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

@[simp] theorem holds_ofProp (h : Prop) {G : Set P} : (BF.ofProp h : BForm P).Holds G ↔ h := by
  unfold BF.ofProp
  split_ifs with hh
  · exact ⟨fun _ => hh, fun _ => holds_top⟩
  · exact ⟨fun h' => (not_holds_bot h').elim, fun h' => (hh h').elim⟩

@[simp] theorem holds_bigAnd {ι : Type} [Countable ι] (f : ι → BForm P) {G : Set P} :
    (bigAnd f).Holds G ↔ ∀ i, (f i).Holds G := by
  unfold bigAnd
  rw [BForm.holds_iInf]
  constructor
  · intro h i
    have h' := h (@Encodable.encode ι (Encodable.ofCountable ι) i)
    simpa only [@Encodable.encodek ι (Encodable.ofCountable ι) i] using h'
  · intro h n
    split
    · exact h _
    · exact holds_top

@[simp] theorem holds_bigOr {ι : Type} [Countable ι] (f : ι → BForm P) {G : Set P} :
    (bigOr f).Holds G ↔ ∃ i, (f i).Holds G := by
  unfold bigOr
  rw [BForm.holds_iSup]
  constructor
  · rintro ⟨n, hn⟩
    revert hn
    split
    · exact fun h => ⟨_, h⟩
    · exact fun h => (not_holds_bot h).elim
  · rintro ⟨i, hi⟩
    refine ⟨@Encodable.encode ι (Encodable.ofCountable ι) i, ?_⟩
    simpa only [@Encodable.encodek ι (Encodable.ofCountable ι) i] using hi

variable [Preorder P]

@[simp] theorem val_top : (BF.top : BForm P).val = ⊤ := BForm.val_top

@[simp] theorem val_bot : (BF.bot : BForm P).val = ⊥ := BForm.val_bot

@[simp] theorem val_and (φ ψ : BForm P) : (BF.and φ ψ).val = φ.val ⊓ ψ.val := BForm.val_and φ ψ

@[simp] theorem val_or (φ ψ : BForm P) : (BF.or φ ψ).val = φ.val ⊔ ψ.val := BForm.val_or φ ψ

@[simp] theorem val_imp (φ ψ : BForm P) : (BF.imp φ ψ).val = (φ.val ⇨ ψ.val) :=
  BForm.val_imp φ ψ

open Classical in
theorem val_ofProp (h : Prop) : (BF.ofProp h : BForm P).val = if h then ⊤ else ⊥ := by
  unfold BF.ofProp
  split_ifs <;> simp

theorem val_bigAnd {ι : Type} [Countable ι] (f : ι → BForm P) :
    (bigAnd f).val = ⨅ i, (f i).val := by
  unfold bigAnd
  rw [BForm.val_iInf]
  apply le_antisymm
  · refine le_iInf fun i => iInf_le_of_le (@Encodable.encode ι (Encodable.ofCountable ι) i) ?_
    simp only [@Encodable.encodek ι (Encodable.ofCountable ι) i, le_refl]
  · refine le_iInf fun n => ?_
    split
    · exact iInf_le _ _
    · rw [val_top]
      exact le_top

theorem val_bigOr {ι : Type} [Countable ι] (f : ι → BForm P) :
    (bigOr f).val = ⨆ i, (f i).val := by
  unfold bigOr
  rw [BForm.val_iSup]
  apply le_antisymm
  · refine iSup_le fun n => ?_
    split
    · exact le_iSup (fun i => (f i).val) _
    · rw [val_bot]
      exact bot_le
  · refine iSup_le fun i => le_iSup_of_le (@Encodable.encode ι (Encodable.ofCountable ι) i) ?_
    simp only [@Encodable.encodek ι (Encodable.ofCountable ι) i, le_refl]

end BF

/-! ## Stems and boxes -/

/-- A stem as a finite stem on the coordinates `d`. -/
def FStem.ofStem (d : Finset ℕ) (σ : Stem) : FStem d := fun i => σ i

theorem FStem.toStem_of_mem {d : Finset ℕ} (σ : FStem d) {i : ℕ} (hi : i ∈ d) :
    σ.toStem i = σ ⟨i, hi⟩ := dite_eq_left hi

theorem FStem.toStem_of_notMem {d : Finset ℕ} (σ : FStem d) {i : ℕ} (hi : i ∉ d) :
    σ.toStem i = [] := dite_eq_right hi

theorem FStem.toStem_ofStem_of_mem {d : Finset ℕ} (σ : Stem) {i : ℕ} (hi : i ∈ d) :
    (FStem.ofStem d σ).toStem i = σ i := dite_eq_left hi

theorem FStem.toStem_ofStem_restr (d : Finset ℕ) (m : ℕ) (z : Zω) :
    (FStem.ofStem d (restr d m z)).toStem = restr d m z := by
  funext i
  by_cases hi : i ∈ d
  · exact FStem.toStem_ofStem_of_mem _ hi
  · rw [FStem.toStem_of_notMem _ hi, restr_of_notMem hi]

theorem LevelStem.toStem_of_mem {d : Finset ℕ} {m : ℕ} (ρ : LevelStem d m) {i : ℕ} (hi : i ∈ d) :
    ρ.toStem i = List.ofFn (ρ ⟨i, hi⟩) := dite_eq_left hi

theorem LevelStem.toStem_of_notMem {d : Finset ℕ} {m : ℕ} (ρ : LevelStem d m) {i : ℕ}
    (hi : i ∉ d) : ρ.toStem i = [] := dite_eq_right hi

theorem boxSet_congr {d : Finset ℕ} {σ σ' : Stem} (h : ∀ i ∈ d, σ i = σ' i) :
    boxSet d σ = boxSet d σ' := by
  ext x
  rw [mem_boxSet_iff_getElem?, mem_boxSet_iff_getElem?]
  constructor
  · intro hx i hi k v hv
    rw [← h i hi] at hv
    exact hx i hi k v hv
  · intro hx i hi k v hv
    rw [h i hi] at hv
    exact hx i hi k v hv

theorem crossing_congr {d : Finset ℕ} {σ σ' τ τ' : Stem} (hσ : ∀ i ∈ d, σ i = σ' i)
    (hτ : ∀ i ∈ d, τ i = τ' i) : Crossing d σ τ ↔ Crossing d σ' τ' := by
  constructor
  · intro hc i hi
    rw [← hσ i hi, ← hτ i hi]
    exact hc i hi
  · intro hc i hi
    rw [hσ i hi, hτ i hi]
    exact hc i hi

theorem boxSet_toStem_ofStem (d : Finset ℕ) (σ : Stem) :
    boxSet d (FStem.ofStem d σ).toStem = boxSet d σ :=
  boxSet_congr fun _ hi => FStem.toStem_ofStem_of_mem σ hi

theorem crossing_toStem_ofStem {d : Finset ℕ} {σ τ : Stem} :
    Crossing d (FStem.ofStem d σ).toStem (FStem.ofStem d τ).toStem ↔ Crossing d σ τ :=
  crossing_congr (fun _ hi => FStem.toStem_ofStem_of_mem σ hi)
    (fun _ hi => FStem.toStem_ofStem_of_mem τ hi)

theorem Dop_congr {d e : Finset ℕ} {σ σ' τ τ' : Stem} {F : Set Zω}
    (hσ : boxSet (d \ e) σ = boxSet (d \ e) σ') (hτ : boxSet (d \ e) τ = boxSet (d \ e) τ') :
    Dop d e σ τ F = Dop d e σ' τ' F := by
  unfold Dop
  rw [hσ, hτ]

/-- The box of `combine e ρ σ` (`ρ` on `e`, `σ` elsewhere). -/
theorem boxSet_combine (d e : Finset ℕ) (ρ σ : Stem) :
    boxSet d (combine e ρ σ) = boxSet (d ∩ e) ρ ∩ boxSet (d \ e) σ :=
  boxSet_ite d e ρ σ

theorem consistent_restr_iff {e : Finset ℕ} {m : ℕ} {x : Zω} {σ : Stem} :
    Consistent e (restr e m x) σ ↔ ∀ i ∈ e, ∀ k v, k < m → (σ i)[k]? = some v → x i k = v :=
  restr_prefix_or_prefix_iff

theorem toStem_restr (e : Finset ℕ) (m : ℕ) (x : Zω) :
    LevelStem.toStem (fun (i : ↥e) (k : Fin m) => x i k) = restr e m x :=
  (restr_eq_ofFn e m x).symm

theorem LevelStem.exists_restr_eq {e : Finset ℕ} {m : ℕ} (ρ : LevelStem e m) :
    ∃ p : Zω, restr e m p = ρ.toStem :=
  exists_restr_eq_ofFn ρ

/-- (a) Compactness for (1) in the stem notation. -/
theorem Dop_inter_boxSet_nonempty_iff {d e : Finset ℕ} {σ' τ' σ : Stem} {F : Set Zω}
    (hcl : IsClosed F) (hcyl : IsCyl d F) :
    (Dop d e σ' τ' F ∩ boxSet e σ).Nonempty ↔
      ∀ m, ∃ ρ : LevelStem e m, Consistent e ρ.toStem σ ∧
        (F ∩ boxSet d (combine e ρ.toStem σ')).Nonempty ∧
        (F ∩ boxSet d (combine e ρ.toStem τ')).Nonempty := by
  rw [Dop_inter_boxSet_nonempty_iff_levels hcl hcyl]
  refine forall_congr' fun m => ⟨?_, ?_⟩
  · rintro ⟨p, hc, h₁, h₂⟩
    refine ⟨fun i k => p i k, ?_⟩
    rw [toStem_restr, boxSet_combine, boxSet_combine, ← Set.inter_assoc, ← Set.inter_assoc]
    exact ⟨consistent_restr_iff.2 hc, h₁, h₂⟩
  · rintro ⟨ρ, hc, h₁, h₂⟩
    obtain ⟨p, hp⟩ := ρ.exists_restr_eq
    rw [← hp, boxSet_combine, ← Set.inter_assoc] at h₁ h₂
    rw [← hp] at hc
    exact ⟨p, consistent_restr_iff.1 hc, h₁, h₂⟩

/-- (b) Compactness for sections in the stem notation. -/
theorem Sec_inter_boxSet_nonempty_iff {d e : Finset ℕ} {y : Zω} {σ : Stem} {F : Set Zω}
    (hcl : IsClosed F) (hcyl : IsCyl d F) :
    (Sec e y F ∩ boxSet (d \ e) σ).Nonempty ↔
      ∀ m, (F ∩ boxSet d (combine e (restr e m y) σ)).Nonempty := by
  simp only [boxSet_combine, ← Set.inter_assoc]
  exact Sec_inter_boxSet_nonempty_iff_levels hcl hcyl

theorem take_ofFn_coe {m k : ℕ} (hk : k ≤ m) (f : ℕ → Fin 3) :
    (List.ofFn (fun j : Fin m => f j)).take k = List.ofFn (fun j : Fin k => f j) := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_ofFn]
    exact min_eq_left hk
  · intro j h₁ h₂
    simp only [List.getElem_take, List.getElem_ofFn]

/-- Truncations of a level stem that is the restriction of a point. -/
theorem LevelStem.trunc_eq_restr {d : Finset ℕ} {m : ℕ} {ρ : LevelStem d m} {x : Zω}
    (h : restr d m x = ρ.toStem) {k : ℕ} (hk : k ≤ m) : ρ.trunc k = restr d k x := by
  funext i
  by_cases hi : i ∈ d
  · have hi' := congrFun h i
    rw [restr_of_mem hi, LevelStem.toStem_of_mem ρ hi] at hi'
    show (if h : i ∈ d then (List.ofFn (ρ ⟨i, h⟩)).take k else []) = _
    rw [dite_eq_left hi, ← hi', take_ofFn_coe hk (x i), restr_of_mem hi]
  · show (if h : i ∈ d then (List.ofFn (ρ ⟨i, h⟩)).take k else []) = _
    rw [dite_eq_right hi, restr_of_notMem hi]

open Classical in
/-- A point extending a level stem `ρ` and following `σ` above the level of `ρ`. -/
def LevelStem.extend {d : Finset ℕ} {m : ℕ} (ρ : LevelStem d m) (σ : Stem) : Zω :=
  fun i j => if h : i ∈ d ∧ j < m then ρ ⟨i, h.1⟩ ⟨j, h.2⟩ else ((σ i)[j]?).getD 0

theorem LevelStem.restr_extend {d : Finset ℕ} {m : ℕ} (ρ : LevelStem d m) (σ : Stem) :
    restr d m (ρ.extend σ) = ρ.toStem := by
  funext i
  by_cases hi : i ∈ d
  · rw [restr_of_mem hi, LevelStem.toStem_of_mem ρ hi]
    congr 1
    funext j
    exact dite_eq_left ⟨hi, j.2⟩
  · rw [restr_of_notMem hi, LevelStem.toStem_of_notMem ρ hi]

theorem LevelStem.extend_mem_boxSet {d : Finset ℕ} {m : ℕ} {ρ : LevelStem d m} {σ : Stem}
    (hc : Consistent d ρ.toStem σ) : ρ.extend σ ∈ boxSet d σ := by
  refine mem_boxSet_iff_getElem?.2 fun i hi k v hv => ?_
  by_cases hk : k < m
  · rw [← ρ.restr_extend σ] at hc
    exact consistent_restr_iff.1 hc i hi k v hk hv
  · show (if h : i ∈ d ∧ k < m then _ else _) = v
    rw [dite_eq_right fun h => hk h.2, hv]
    rfl

/-- König's lemma in the form used by tree codes. -/
theorem treeSet_inter_boxSet_nonempty_iff_levelStems {d : Finset ℕ} {S : Set Stem} {σ : Stem} :
    (treeSet d S ∩ boxSet d σ).Nonempty ↔
      ∀ m, ∃ ρ : LevelStem d m, Consistent d ρ.toStem σ ∧ ∀ k : Fin (m + 1), ρ.trunc k ∈ S := by
  rw [treeSet_inter_boxSet_nonempty_iff]
  constructor
  · intro h m
    obtain ⟨x, hxσ, hx⟩ := h m
    refine ⟨fun i k => x i k, ?_, fun k => ?_⟩
    · rw [toStem_restr]
      exact consistent_restr_iff.2 fun i hi k v _ hv => mem_boxSet_iff_getElem?.1 hxσ i hi k v hv
    · rw [LevelStem.trunc_eq_restr (toStem_restr d m x).symm (Nat.lt_succ_iff.1 k.2)]
      exact hx k (Nat.lt_succ_iff.1 k.2)
  · intro h n
    obtain ⟨ρ, hc, hρ⟩ := h n
    refine ⟨ρ.extend σ, LevelStem.extend_mem_boxSet hc, fun m hm => ?_⟩
    rw [← LevelStem.trunc_eq_restr (ρ.restr_extend σ) hm]
    exact hρ ⟨m, Nat.lt_succ_of_le hm⟩

/-- Restrictions at some level of two `G^d`-adjacent points cross everywhere. -/
theorem exists_crossing_restr {d : Finset ℕ} {x y : Zω} (h : GAdjOn d x y) :
    ∃ N, Crossing d (restr d N x) (restr d N y) := by
  have h' : ∀ i ∈ d, ∃ k, (x i k = 0 ∧ y i k = 1) ∨ (x i k = 1 ∧ y i k = 0) := h
  choose! n hn using h'
  refine ⟨d.sup n + 1, fun i hi => ?_⟩
  have hlt : n i < d.sup n + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := n) hi)
  refine ⟨n i, by rw [length_restr hi]; exact hlt, by rw [length_restr hi]; exact hlt, ?_⟩
  rw [restr_get hi, restr_get hi]
  exact hn i hi

/-- Membership in a closed cylindrical set is meeting all its level boxes. -/
theorem mem_iff_forall_boxSet_restr {d : Finset ℕ} {A : Set Zω} (hcl : IsClosed A)
    (hcyl : IsCyl d A) {z : Zω} : z ∈ A ↔ ∀ m, (A ∩ boxSet d (restr d m z)).Nonempty :=
  ⟨fun hz _ => ⟨z, hz, mem_boxSet_restr_self _ _ _⟩, mem_of_forall_boxSet_restr hcl hcyl⟩

/-- Two closed `d`-cylindrical sets meeting the same finite boxes are equal. -/
theorem eq_of_forall_boxSet {d : Finset ℕ} {A B : Set Zω} (hA : IsClosed A ∧ IsCyl d A)
    (hB : IsClosed B ∧ IsCyl d B)
    (h : ∀ σ : FStem d, (A ∩ boxSet d σ.toStem).Nonempty ↔ (B ∩ boxSet d σ.toStem).Nonempty) :
    A = B := by
  ext z
  rw [mem_iff_forall_boxSet_restr hA.1 hA.2, mem_iff_forall_boxSet_restr hB.1 hB.2]
  refine forall_congr' fun m => ?_
  have := h (FStem.ofStem d (restr d m z))
  rwa [FStem.toStem_ofStem_restr] at this

/-! ## Colors, cleaning, (1) and sections -/

theorem isCyl_inter {d : Finset ℕ} {A B : Set Zω} (hA : IsCyl d A) (hB : IsCyl d B) :
    IsCyl d (A ∩ B) := fun x y h hx => ⟨hA x y h hx.1, hB x y h hx.2⟩

theorem isClosed_Dop {d e : Finset ℕ} {σ τ : Stem} {F : Set Zω} (hF : IsClosed F) :
    IsClosed (Dop d e σ τ F) :=
  (isClosed_Dop_half hF).inter (isClosed_Dop_half hF)

theorem isCyl_Dop {d e : Finset ℕ} {σ τ : Stem} {F : Set Zω} : IsCyl e (Dop d e σ τ F) :=
  isCyl_inter isCyl_Dop_half isCyl_Dop_half

theorem isClosed_Sec {e : Finset ℕ} {y : Zω} {F : Set Zω} (hF : IsClosed F) :
    IsClosed (Sec e y F) :=
  hF.preimage (continuous_merge_right e y)

theorem isCyl_Sec {d e : Finset ℕ} {y : Zω} {F : Set Zω} (hcyl : IsCyl d F) :
    IsCyl (d \ e) (Sec e y F) := by
  intro z z' hzz' hz
  refine hcyl _ _ (fun i hi => ?_) hz
  by_cases hie : i ∈ e
  · rw [merge_apply_of_mem hie, merge_apply_of_mem hie]
  · rw [merge_apply_of_notMem hie, merge_apply_of_notMem hie]
    exact hzz' i (Finset.mem_sdiff.2 ⟨hi, hie⟩)

theorem clean_of_indepOn {d : Finset ℕ} {S : Set Zω} (h : IndepOn d S) :
    ColorCode.clean d S = S := ite_eq_left h

theorem clean_of_not_indepOn {d : Finset ℕ} {S : Set Zω} (h : ¬ IndepOn d S) :
    ColorCode.clean d S = ∅ := ite_eq_right h

theorem clean_subset (d : Finset ℕ) (S : Set Zω) : ColorCode.clean d S ⊆ S := by
  by_cases h : IndepOn d S
  · rw [clean_of_indepOn h]
  · rw [clean_of_not_indepOn h]
    exact Set.empty_subset _

theorem indepOn_empty (d : Finset ℕ) : IndepOn d (∅ : Set Zω) := fun _ hx => hx.elim

/-- Cleaning leaves `S` unchanged iff `S` is independent. -/
theorem clean_eq_self_iff {d : Finset ℕ} {S : Set Zω} : ColorCode.clean d S = S ↔ IndepOn d S := by
  refine ⟨fun h => ?_, clean_of_indepOn⟩
  by_contra hS
  rw [clean_of_not_indepOn hS] at h
  exact hS (h ▸ indepOn_empty d)

theorem clean_inter_nonempty_iff {d : Finset ℕ} {S B : Set Zω} :
    (ColorCode.clean d S ∩ B).Nonempty ↔ (S ∩ B).Nonempty ∧ IndepOn d S := by
  by_cases h : IndepOn d S
  · rw [clean_of_indepOn h]
    exact ⟨fun hn => ⟨hn, h⟩, fun hn => hn.1⟩
  · rw [clean_of_not_indepOn h, Set.empty_inter]
    exact ⟨fun hn => hn.ne_empty rfl |>.elim, fun hn => (h hn.2).elim⟩

theorem isColor_clean {d : Finset ℕ} {S : Set Zω} (hcl : IsClosed S) (hcyl : IsCyl d S) :
    IsColor d (ColorCode.clean d S) := by
  by_cases h : IndepOn d S
  · rw [clean_of_indepOn h]
    exact ⟨hcl, hcyl, h⟩
  · rw [clean_of_not_indepOn h]
    exact ⟨isClosed_empty, fun _ _ _ hx => hx.elim, indepOn_empty d⟩

/-! ## Reading codes -/

section Reading

variable {W : Type}

namespace ColorCode

@[simp] theorem dim_tree (d : Finset ℕ) (T : Set (Stem × W)) : (tree d T).dim = d := rfl

@[simp] theorem dim_dop (F : ColorCode W) (e : Finset ℕ) (σ τ : Stem) : (dop F e σ τ).dim = e :=
  rfl

@[simp] theorem dim_sec (F : ColorCode W) (e : Finset ℕ) (y : ℕ → PtCode W) :
    (sec F e y).dim = F.dim \ e := rfl

theorem eval_tree (g : Set W) (d : Finset ℕ) (T : Set (Stem × W)) :
    (tree d T).eval g = clean d (treeSet d {σ | ∃ w ∈ g, (σ, w) ∈ T}) := rfl

theorem eval_dop (g : Set W) (F : ColorCode W) (e : Finset ℕ) (σ τ : Stem) :
    (dop F e σ τ).eval g = clean e (Dop F.dim e σ τ (F.eval g)) := rfl

theorem eval_sec (g : Set W) (F : ColorCode W) (e : Finset ℕ) (y : ℕ → PtCode W) :
    (sec F e y).eval g = clean (F.dim \ e) (Sec e (evalTuple g y) (F.eval g)) := rfl

end ColorCode

/-- Every color code reads as a color. -/
theorem isColor_eval (g : Set W) (F : ColorCode W) : IsColor F.dim (F.eval g) := by
  induction F with
  | tree d T =>
    rw [ColorCode.eval_tree, ColorCode.dim_tree]
    exact isColor_clean (isClosed_treeSet d _) (isCyl_treeSet d _)
  | dop F e σ τ ih =>
    rw [ColorCode.eval_dop, ColorCode.dim_dop]
    exact isColor_clean (isClosed_Dop ih.1) isCyl_Dop
  | sec F e y ih =>
    rw [ColorCode.eval_sec, ColorCode.dim_sec]
    exact isColor_clean (isClosed_Sec ih.1) (isCyl_Sec ih.2.1)

/-- (1): with crossing boxes the `dop` code reads as `D_{e,σ,τ}(F)` itself. -/
theorem eval_dop_of_crossing (g : Set W) {F : ColorCode W} {e : Finset ℕ} {σ τ : Stem}
    (hc : Crossing (F.dim \ e) σ τ) :
    (ColorCode.dop F e σ τ).eval g = Dop F.dim e σ τ (F.eval g) := by
  rw [ColorCode.eval_dop]
  exact clean_of_indepOn (isColor_Dop (isColor_eval g F) hc).2.2

/-- (1): a tuple avoiding every `D_{e,σ,τ}(F)` has its section code read as the section itself
(not cut to `∅`). -/
theorem eval_sec_of_avoid (g : Set W) {F : ColorCode W} {e : Finset ℕ} {y : ℕ → PtCode W}
    (h : ∀ σ τ, Crossing (F.dim \ e) σ τ → evalTuple g y ∉ Dop F.dim e σ τ (F.eval g)) :
    (ColorCode.sec F e y).eval g = Sec e (evalTuple g y) (F.eval g) := by
  rw [ColorCode.eval_sec]
  exact clean_of_indepOn (isColor_Sec (isColor_eval g F) h).2.2

/-- The same, with the avoided sets given by the `dop` codes on finite stems. -/
theorem eval_sec_of_avoid_dop (g : Set W) {F : ColorCode W} {e : Finset ℕ} {y : ℕ → PtCode W}
    (h : ∀ σ τ : FStem (F.dim \ e), Crossing (F.dim \ e) σ.toStem τ.toStem →
      evalTuple g y ∉ (ColorCode.dop F e σ.toStem τ.toStem).eval g) :
    (ColorCode.sec F e y).eval g = Sec e (evalTuple g y) (F.eval g) := by
  refine eval_sec_of_avoid g fun σ τ hc hy => ?_
  have hc' := crossing_toStem_ofStem.2 hc
  refine h (FStem.ofStem _ σ) (FStem.ofStem _ τ) hc' ?_
  rw [eval_dop_of_crossing g hc', Dop_congr (boxSet_toStem_ofStem _ σ) (boxSet_toStem_ofStem _ τ)]
  exact hy

/-- The reading of the section code is the section itself iff the section is independent. -/
theorem eval_sec_eq_iff (g : Set W) (F : ColorCode W) (e : Finset ℕ) (y : ℕ → PtCode W) :
    (ColorCode.sec F e y).eval g = Sec e (evalTuple g y) (F.eval g) ↔
      IndepOn (F.dim \ e) (Sec e (evalTuple g y) (F.eval g)) := by
  rw [ColorCode.eval_sec, clean_eq_self_iff]

end Reading

/-! ## Truth of the formulas at a set of conditions -/

section Truth

variable {P : Type}

/-! ### Names of points -/

open Classical in
/-- Reading a name of a point at a set of conditions: bit `n` is `0` if `G` meets `x n false`,
otherwise `1` if `G` meets `x n true`, otherwise `2`. -/
def readBits (x : Bits P) (G : Set P) : Z := fun n =>
  if (G ∩ x n false).Nonempty then 0 else if (G ∩ x n true).Nonempty then 1 else 2

/-- Reading a tuple of names. -/
def readTuple (x : ℕ → Bits P) (G : Set P) : Zω := fun i => readBits (x i) G

/-- `x` on `e`, `x'` elsewhere (tuples of names). -/
def mergeBits (e : Finset ℕ) (x x' : ℕ → Bits P) : ℕ → Bits P :=
  fun i => if i ∈ e then x i else x' i

theorem readTuple_mergeBits (e : Finset ℕ) (x x' : ℕ → Bits P) (G : Set P) :
    readTuple (mergeBits e x x') G = merge e (readTuple x G) (readTuple x' G) := by
  funext i
  by_cases hi : i ∈ e
  · rw [merge_apply_of_mem hi]
    show readBits (if i ∈ e then x i else x' i) G = readBits (x i) G
    rw [ite_eq_left hi]
  · rw [merge_apply_of_notMem hi]
    show readBits (if i ∈ e then x i else x' i) G = readBits (x' i) G
    rw [ite_eq_right hi]

open Classical in
theorem holds_bitF (x : Bits P) (n : ℕ) (v : Fin 3) {G : Set P} :
    (bitF x n v).Holds G ↔ readBits x G n = v := by
  have key : ∀ v : Fin 3, v ≠ 0 → v ≠ 1 → v = 2 := by decide
  have hr : readBits x G n = if (G ∩ x n false).Nonempty then 0
      else if (G ∩ x n true).Nonempty then 1 else 2 := rfl
  rw [hr]
  unfold bitF
  by_cases a : (G ∩ x n false).Nonempty <;> by_cases b : (G ∩ x n true).Nonempty <;>
    by_cases h0 : v = 0
  all_goals first
    | (subst h0; simp [a, b])
    | (by_cases h1 : v = 1
       · subst h1; simp [a, b]
       · obtain rfl := key v h0 h1; simp [a, b])

theorem holds_eqConstF (x : Bits P) (z : Z) {G : Set P} :
    (eqConstF x z).Holds G ↔ readBits x G = z := by
  rw [eqConstF, BForm.holds_iInf]
  simp only [holds_bitF]
  exact funext_iff.symm

theorem holds_eqF (x x' : Bits P) {G : Set P} :
    (eqF x x').Holds G ↔ readBits x G = readBits x' G := by
  rw [eqF, BForm.holds_iInf]
  simp only [holds_bigOr, BF.holds_and, holds_bitF]
  rw [funext_iff]
  refine forall_congr' fun n => ⟨?_, fun h => ⟨_, rfl, h.symm⟩⟩
  rintro ⟨v, h₁, h₂⟩
  rw [h₁, h₂]

theorem holds_adjF (x x' : Bits P) {G : Set P} :
    (adjF x x').Holds G ↔ GAdj (readBits x G) (readBits x' G) := by
  rw [adjF, BForm.holds_iSup]
  simp only [BF.holds_or, BF.holds_and, holds_bitF]
  rfl

theorem holds_tupleStemF (x : ℕ → Bits P) (d : Finset ℕ) (m : ℕ) (ρ : LevelStem d m)
    {G : Set P} : (tupleStemF x d m ρ).Holds G ↔ restr d m (readTuple x G) = ρ.toStem := by
  rw [tupleStemF, holds_bigAnd]
  simp only [holds_bitF]
  constructor
  · intro h
    funext i
    by_cases hi : i ∈ d
    · rw [restr_of_mem hi, LevelStem.toStem_of_mem ρ hi]
      congr 1
      funext k
      exact h (⟨i, hi⟩, k)
    · rw [restr_of_notMem hi, LevelStem.toStem_of_notMem ρ hi]
  · intro h ik
    have h' := congrFun h ik.1
    rw [restr_of_mem ik.1.2, LevelStem.toStem_of_mem ρ ik.1.2] at h'
    exact congrFun (List.ofFn_inj.1 h') ik.2

/-! ### Words met by a set of conditions -/

variable {W : Type} (atom : W → Set P)

/-- The words whose atoms meet `G`: codes are read in this set. -/
def genWords (G : Set P) : Set W := {w | (G ∩ atom w).Nonempty}

theorem genWords_mono {atom' : W → Set P} {G G' : Set P} (hG : G ⊆ G')
    (ha : ∀ w, atom w ⊆ atom' w) : genWords atom G ⊆ genWords atom' G' :=
  fun _ ⟨p, hpG, hp⟩ => ⟨p, hG hpG, ha _ hp⟩

theorem nonempty_inter_biUnion_iff (S : Set W) {G : Set P} :
    (G ∩ ⋃ w ∈ S, atom w).Nonempty ↔ ∃ w ∈ genWords atom G, w ∈ S := by
  constructor
  · rintro ⟨p, hpG, hp⟩
    obtain ⟨w, hw, hpw⟩ := Set.mem_iUnion₂.1 hp
    exact ⟨w, ⟨p, hpG, hpw⟩, hw⟩
  · rintro ⟨w, ⟨p, hpG, hpw⟩, hw⟩
    exact ⟨p, hpG, Set.mem_iUnion₂.2 ⟨w, hw, hpw⟩⟩

theorem holds_anyIn (S : Set W) {G : Set P} :
    (anyIn atom S).Holds G ↔ ∃ w ∈ genWords atom G, w ∈ S := by
  rw [anyIn, BForm.holds_meets]
  exact nonempty_inter_biUnion_iff atom S

theorem nonempty_inter_bits_iff (y : PtCode W) (n : ℕ) (b : Bool) {G : Set P} :
    (G ∩ y.bits atom n b).Nonempty ↔ ∃ w ∈ genWords atom G, (n, b, w) ∈ y.entries :=
  nonempty_inter_biUnion_iff atom _

open Classical in
/-- The bits of a point code read at `G` are the code read in `genWords atom G`. -/
theorem readBits_bits (y : PtCode W) (G : Set P) :
    readBits (y.bits atom) G = y.eval (genWords atom G) := by
  funext n
  have hA := nonempty_inter_bits_iff atom y n false (G := G)
  have hB := nonempty_inter_bits_iff atom y n true (G := G)
  show (if (G ∩ y.bits atom n false).Nonempty then 0
      else if (G ∩ y.bits atom n true).Nonempty then 1 else 2) =
    (if ∃ w ∈ genWords atom G, (n, false, w) ∈ y.entries then 0
      else if ∃ w ∈ genWords atom G, (n, true, w) ∈ y.entries then 1 else 2)
  by_cases a : ∃ w ∈ genWords atom G, (n, false, w) ∈ y.entries
  · rw [ite_eq_left (hA.2 a), ite_eq_left a]
  · rw [ite_eq_right (mt hA.1 a), ite_eq_right a]
    by_cases b : ∃ w ∈ genWords atom G, (n, true, w) ∈ y.entries
    · rw [ite_eq_left (hB.2 b), ite_eq_left b]
    · rw [ite_eq_right (mt hB.1 b), ite_eq_right b]

theorem readTuple_bits (y : ℕ → PtCode W) (G : Set P) :
    readTuple (fun i => (y i).bits atom) G = evalTuple (genWords atom G) y :=
  funext fun i => readBits_bits atom (y i) G

theorem holds_bitF_bits (y : PtCode W) (n : ℕ) (v : Fin 3) {G : Set P} :
    (bitF (y.bits atom) n v).Holds G ↔ y.eval (genWords atom G) n = v := by
  rw [holds_bitF, readBits_bits]

theorem holds_eqConstF_bits (y : PtCode W) (z : Z) {G : Set P} :
    (eqConstF (y.bits atom) z).Holds G ↔ y.eval (genWords atom G) = z := by
  rw [holds_eqConstF, readBits_bits]

theorem holds_eqF_bits (y y' : PtCode W) {G : Set P} :
    (eqF (y.bits atom) (y'.bits atom)).Holds G ↔
      y.eval (genWords atom G) = y'.eval (genWords atom G) := by
  rw [holds_eqF, readBits_bits, readBits_bits]

theorem holds_adjF_bits (y y' : PtCode W) {G : Set P} :
    (adjF (y.bits atom) (y'.bits atom)).Holds G ↔
      GAdj (y.eval (genWords atom G)) (y'.eval (genWords atom G)) := by
  rw [holds_adjF, readBits_bits, readBits_bits]

theorem holds_tupleStemF_bits (y : ℕ → PtCode W) (d : Finset ℕ) (m : ℕ) (ρ : LevelStem d m)
    {G : Set P} :
    (tupleStemF (fun i => (y i).bits atom) d m ρ).Holds G ↔
      restr d m (evalTuple (genWords atom G) y) = ρ.toStem := by
  rw [holds_tupleStemF, readTuple_bits]

/-! ### Color codes -/

/-- The raw tree statement is König's criterion for the tree read in `genWords atom G`. -/
theorem holds_rawTreeMeetsF (d : Finset ℕ) (T : Set (Stem × W)) (σ : Stem) {G : Set P} :
    (rawTreeMeetsF atom d T σ).Holds G ↔
      (treeSet d {s | ∃ w ∈ genWords atom G, (s, w) ∈ T} ∩ boxSet d σ).Nonempty := by
  rw [treeSet_inter_boxSet_nonempty_iff_levelStems]
  simp only [rawTreeMeetsF, holds_bigAnd, holds_bigOr, BF.holds_and, BF.holds_ofProp,
    holds_anyIn, Set.mem_ofPred_eq]

/-- Independence of a closed set given by its box-meeting statements. -/
theorem holds_indepOf {d : Finset ℕ} {M : Stem → BForm P} {A : Set Zω} {G : Set P}
    (hM : ∀ σ, (M σ).Holds G ↔ (A ∩ boxSet d σ).Nonempty) :
    (indepOf d M).Holds G ↔ IndepOn d A := by
  rw [indepOf, holds_bigAnd]
  constructor
  · intro h
    by_contra hA
    obtain ⟨σ, τ, hc, h₁, h₂⟩ := not_indepOn_iff.1 hA
    have h' := h (FStem.ofStem d σ, FStem.ofStem d τ)
    rw [ite_eq_left (crossing_toStem_ofStem.2 hc), BForm.holds_not, BF.holds_and, hM, hM,
      boxSet_toStem_ofStem, boxSet_toStem_ofStem] at h'
    exact h' ⟨h₁, h₂⟩
  · intro hA στ
    by_cases hc : Crossing d στ.1.toStem στ.2.toStem
    · rw [ite_eq_left hc, BForm.holds_not, BF.holds_and, hM, hM]
      rintro ⟨h₁, h₂⟩
      exact not_indepOn_iff.2 ⟨_, _, hc, h₁, h₂⟩ hA
    · rw [ite_eq_right hc]
      exact BF.holds_top

/-- The raw statement inside `meetsF` of a `dop` code. -/
def dopRawF (F : ColorCode W) (e : Finset ℕ) (σ' τ' σ : Stem) : BForm P :=
  bigAnd (fun m : ℕ => bigOr (fun ρ : LevelStem e m =>
    and (ofProp (Consistent e ρ.toStem σ))
      (and (meetsF atom F (combine e ρ.toStem σ')) (meetsF atom F (combine e ρ.toStem τ')))))

/-- The raw statement inside `meetsF` of a `sec` code. -/
def secRawF (F : ColorCode W) (e : Finset ℕ) (y : ℕ → PtCode W) (σ : Stem) : BForm P :=
  bigAnd (fun m : ℕ => bigOr (fun ρ : LevelStem e m =>
    and (tupleStemF (fun i => (y i).bits atom) e m ρ) (meetsF atom F (combine e ρ.toStem σ))))

theorem meetsF_tree (d : Finset ℕ) (T : Set (Stem × W)) (σ : Stem) :
    meetsF atom (.tree d T) σ = and (rawTreeMeetsF atom d T σ) (indepOf d (rawTreeMeetsF atom d T)) :=
  rfl

theorem meetsF_dop (F : ColorCode W) (e : Finset ℕ) (σ' τ' σ : Stem) :
    meetsF atom (.dop F e σ' τ') σ =
      and (dopRawF atom F e σ' τ' σ) (indepOf e (dopRawF atom F e σ' τ')) :=
  rfl

theorem meetsF_sec (F : ColorCode W) (e : Finset ℕ) (y : ℕ → PtCode W) (σ : Stem) :
    meetsF atom (.sec F e y) σ =
      and (secRawF atom F e y σ) (indepOf (F.dim \ e) (secRawF atom F e y)) :=
  rfl

/-- The basic statement: `[F ∩ box σ ≠ ∅]` holds at `G` iff the reading of `F` in
`genWords atom G` meets the box `σ` (on the coordinates of `F`). -/
theorem holds_meetsF (F : ColorCode W) (σ : Stem) {G : Set P} :
    (meetsF atom F σ).Holds G ↔ (F.eval (genWords atom G) ∩ boxSet F.dim σ).Nonempty := by
  induction F generalizing σ with
  | tree d T =>
    have hraw := fun σ => holds_rawTreeMeetsF atom d T σ (G := G)
    rw [meetsF_tree, BF.holds_and, hraw, holds_indepOf hraw, ColorCode.eval_tree,
      ColorCode.dim_tree, clean_inter_nonempty_iff]
  | dop F e σ' τ' ih =>
    have hF := isColor_eval (genWords atom G) F
    have hraw : ∀ σ₁, (dopRawF atom F e σ' τ' σ₁).Holds G ↔
        (Dop F.dim e σ' τ' (F.eval (genWords atom G)) ∩ boxSet e σ₁).Nonempty := by
      intro σ₁
      rw [Dop_inter_boxSet_nonempty_iff hF.1 hF.2.1]
      simp only [dopRawF, holds_bigAnd, holds_bigOr, BF.holds_and, BF.holds_ofProp, ih]
    rw [meetsF_dop, BF.holds_and, hraw, holds_indepOf hraw, ColorCode.eval_dop,
      ColorCode.dim_dop, clean_inter_nonempty_iff]
  | sec F e y ih =>
    have hF := isColor_eval (genWords atom G) F
    have hraw : ∀ σ₁, (secRawF atom F e y σ₁).Holds G ↔
        (Sec e (evalTuple (genWords atom G) y) (F.eval (genWords atom G)) ∩
          boxSet (F.dim \ e) σ₁).Nonempty := by
      intro σ₁
      rw [Sec_inter_boxSet_nonempty_iff hF.1 hF.2.1]
      simp only [secRawF, holds_bigAnd, holds_bigOr, BF.holds_and, holds_tupleStemF_bits, ih]
      refine forall_congr' fun m => ⟨?_, ?_⟩
      · rintro ⟨ρ, hρ, hne⟩
        rw [← hρ] at hne
        exact hne
      · intro hne
        refine ⟨fun i k => evalTuple (genWords atom G) y i k,
          (toStem_restr e m _).symm, ?_⟩
        rw [toStem_restr]
        exact hne
    rw [meetsF_sec, BF.holds_and, hraw, holds_indepOf hraw, ColorCode.eval_sec,
      ColorCode.dim_sec, clean_inter_nonempty_iff]

/-- `[x ∈ F]` for a tuple of names. -/
theorem holds_memF (F : ColorCode W) (x : ℕ → Bits P) {G : Set P} :
    (memF atom F x).Holds G ↔ readTuple x G ∈ F.eval (genWords atom G) := by
  have hF := isColor_eval (genWords atom G) F
  simp only [memF, holds_bigAnd, holds_bigOr, BF.holds_and, holds_tupleStemF, holds_meetsF]
  rw [mem_iff_forall_boxSet_restr hF.1 hF.2.1]
  refine forall_congr' fun m => ⟨?_, ?_⟩
  · rintro ⟨ρ, hρ, hne⟩
    rw [hρ]
    exact hne
  · intro hne
    refine ⟨fun i k => readTuple x G i k, (toStem_restr _ m _).symm, ?_⟩
    rw [toStem_restr]
    exact hne

/-- `[y ∈ F]` for a tuple of point codes. -/
theorem holds_memF_bits (F : ColorCode W) (y : ℕ → PtCode W) {G : Set P} :
    (memF atom F (fun i => (y i).bits atom)).Holds G ↔
      evalTuple (genWords atom G) y ∈ F.eval (genWords atom G) := by
  rw [holds_memF, readTuple_bits]

/-- `[z ∈ F]` for a ground point. -/
theorem holds_memConstF (F : ColorCode W) (z : Zω) {G : Set P} :
    (memConstF atom F z).Holds G ↔ z ∈ F.eval (genWords atom G) := by
  have hF := isColor_eval (genWords atom G) F
  simp only [memConstF, holds_bigAnd, holds_meetsF]
  exact (mem_iff_forall_boxSet_restr hF.1 hF.2.1).symm

/-- `[F = F']`: the readings meet the same finite boxes on the coordinates of `F`. -/
theorem holds_eqColorF (F F' : ColorCode W) {G : Set P} :
    (eqColorF atom F F').Holds G ↔ ∀ σ : FStem F.dim,
      ((F.eval (genWords atom G) ∩ boxSet F.dim σ.toStem).Nonempty ↔
        (F'.eval (genWords atom G) ∩ boxSet F'.dim σ.toStem).Nonempty) := by
  simp only [eqColorF, holds_bigAnd, BF.holds_iff, holds_meetsF]

/-- `[F = F']` for codes on the same coordinates: the readings are equal. -/
theorem holds_eqColorF_of_dim_eq {F F' : ColorCode W} (h : F.dim = F'.dim) {G : Set P} :
    (eqColorF atom F F').Holds G ↔ F.eval (genWords atom G) = F'.eval (genWords atom G) := by
  have hF := isColor_eval (genWords atom G) F
  have hF' := isColor_eval (genWords atom G) F'
  rw [← h] at hF'
  rw [holds_eqColorF, ← h]
  exact ⟨eq_of_forall_boxSet ⟨hF.1, hF.2.1⟩ ⟨hF'.1, hF'.2.1⟩, fun H σ => by rw [H]⟩

/-! ### Sections and the sets (1) as formulas -/

open Classical in
/-- `[x avoids every D_{e,σ,τ}(F)]`, `σ, τ` crossing finite stems on `F.dim \ e`, stated with
the `dop` codes. -/
def avoidDopF (F : ColorCode W) (e : Finset ℕ) (x : ℕ → Bits P) : BForm P :=
  bigAnd (fun στ : FStem (F.dim \ e) × FStem (F.dim \ e) =>
    if Crossing (F.dim \ e) στ.1.toStem στ.2.toStem then
      .not (memF atom (.dop F e στ.1.toStem στ.2.toStem) x)
    else top)

/-- `[the section code F[y] reads as the section]`, i.e. the section is independent (the second
conjunct of `meetsF` of the section code). -/
def secEqF (F : ColorCode W) (e : Finset ℕ) (y : ℕ → PtCode W) : BForm P :=
  indepOf (F.dim \ e) (secRawF atom F e y)

theorem holds_avoidDopF (F : ColorCode W) (e : Finset ℕ) (x : ℕ → Bits P) {G : Set P} :
    (avoidDopF atom F e x).Holds G ↔ ∀ σ τ, Crossing (F.dim \ e) σ τ →
      readTuple x G ∉ Dop F.dim e σ τ (F.eval (genWords atom G)) := by
  rw [avoidDopF, holds_bigAnd]
  constructor
  · intro h σ τ hc hx
    have hc' := crossing_toStem_ofStem.2 hc
    have h' := h (FStem.ofStem _ σ, FStem.ofStem _ τ)
    rw [ite_eq_left hc', BForm.holds_not, holds_memF, eval_dop_of_crossing _ hc',
      Dop_congr (boxSet_toStem_ofStem _ σ) (boxSet_toStem_ofStem _ τ)] at h'
    exact h' hx
  · intro h στ
    by_cases hc : Crossing (F.dim \ e) στ.1.toStem στ.2.toStem
    · rw [ite_eq_left hc, BForm.holds_not, holds_memF, eval_dop_of_crossing _ hc]
      exact h _ _ hc
    · rw [ite_eq_right hc]
      exact BF.holds_top

theorem holds_avoidDopF_bits (F : ColorCode W) (e : Finset ℕ) (y : ℕ → PtCode W) {G : Set P} :
    (avoidDopF atom F e (fun i => (y i).bits atom)).Holds G ↔ ∀ σ τ, Crossing (F.dim \ e) σ τ →
      evalTuple (genWords atom G) y ∉ Dop F.dim e σ τ (F.eval (genWords atom G)) := by
  rw [holds_avoidDopF, readTuple_bits]

theorem holds_secEqF (F : ColorCode W) (e : Finset ℕ) (y : ℕ → PtCode W) {G : Set P} :
    (secEqF atom F e y).Holds G ↔
      (ColorCode.sec F e y).eval (genWords atom G) =
        Sec e (evalTuple (genWords atom G) y) (F.eval (genWords atom G)) := by
  have hraw : ∀ σ₁, (secRawF atom F e y σ₁).Holds G ↔
      (Sec e (evalTuple (genWords atom G) y) (F.eval (genWords atom G)) ∩
        boxSet (F.dim \ e) σ₁).Nonempty := by
    intro σ₁
    have h := holds_meetsF atom (.sec F e y) σ₁ (G := G)
    rw [meetsF_sec, BF.holds_and, ColorCode.eval_sec, ColorCode.dim_sec,
      clean_inter_nonempty_iff] at h
    have hF := isColor_eval (genWords atom G) F
    rw [Sec_inter_boxSet_nonempty_iff hF.1 hF.2.1]
    simp only [secRawF, holds_bigAnd, holds_bigOr, BF.holds_and, holds_tupleStemF_bits,
      holds_meetsF]
    refine forall_congr' fun m => ⟨?_, ?_⟩
    · rintro ⟨ρ, hρ, hne⟩
      rw [← hρ] at hne
      exact hne
    · intro hne
      refine ⟨fun i k => evalTuple (genWords atom G) y i k, (toStem_restr e m _).symm, ?_⟩
      rw [toStem_restr]
      exact hne
  rw [secEqF, holds_indepOf hraw, eval_sec_eq_iff]

/-- Reading the section code: membership in it gives membership of the merged tuple. -/
theorem holds_memF_sec (F : ColorCode W) (e : Finset ℕ) (y : ℕ → PtCode W) (x : ℕ → Bits P)
    {G : Set P} :
    (memF atom (.sec F e y) x).Holds G ↔
      IndepOn (F.dim \ e) (Sec e (evalTuple (genWords atom G) y) (F.eval (genWords atom G))) ∧
        (memF atom F (mergeBits e (fun i => (y i).bits atom) x)).Holds G := by
  rw [holds_memF, holds_memF, readTuple_mergeBits, readTuple_bits, ColorCode.eval_sec]
  by_cases h : IndepOn (F.dim \ e) (Sec e (evalTuple (genWords atom G) y) (F.eval (genWords atom G)))
  · rw [clean_of_indepOn h]
    exact ⟨fun hx => ⟨h, hx⟩, fun hx => hx.2⟩
  · rw [clean_of_not_indepOn h]
    exact ⟨fun hx => hx.elim, fun hx => (h hx.1).elim⟩

theorem holds_secEqF_of_avoidDopF (F : ColorCode W) (e : Finset ℕ) (y : ℕ → PtCode W)
    {G : Set P} (h : (avoidDopF atom F e (fun i => (y i).bits atom)).Holds G) :
    (secEqF atom F e y).Holds G := by
  rw [holds_secEqF]
  exact eval_sec_of_avoid _ ((holds_avoidDopF_bits atom F e y).1 h)

/-! ### Dependence on the atoms only through `genWords` -/

open Classical in
theorem readBits_congr {x x' : Bits P} {G G' : Set P}
    (h : ∀ n b, (G ∩ x n b).Nonempty ↔ (G' ∩ x' n b).Nonempty) : readBits x G = readBits x' G' := by
  funext n
  show (if (G ∩ x n false).Nonempty then 0 else if (G ∩ x n true).Nonempty then 1 else 2) =
    (if (G' ∩ x' n false).Nonempty then 0 else if (G' ∩ x' n true).Nonempty then 1 else 2)
  simp only [h]

/-- With crossing boxes, `[x ∈ dop F e σ τ]` is membership in `D_{e,σ,τ}(F)` itself. -/
theorem holds_memF_dop {F : ColorCode W} {e : Finset ℕ} {σ τ : Stem}
    (hc : Crossing (F.dim \ e) σ τ) (x : ℕ → Bits P) {G : Set P} :
    (memF atom (.dop F e σ τ) x).Holds G ↔
      readTuple x G ∈ Dop F.dim e σ τ (F.eval (genWords atom G)) := by
  rw [holds_memF, eval_dop_of_crossing _ hc]

variable {atom}

theorem holds_meetsF_congr {atom' : W → Set P} {G G' : Set P}
    (h : genWords atom G = genWords atom' G') (F : ColorCode W) (σ : Stem) :
    (meetsF atom F σ).Holds G ↔ (meetsF atom' F σ).Holds G' := by
  rw [holds_meetsF, holds_meetsF, h]

theorem holds_memF_bits_congr {atom' : W → Set P} {G G' : Set P}
    (h : genWords atom G = genWords atom' G') (F : ColorCode W) (y : ℕ → PtCode W) :
    (memF atom F (fun i => (y i).bits atom)).Holds G ↔
      (memF atom' F (fun i => (y i).bits atom')).Holds G' := by
  rw [holds_memF_bits, holds_memF_bits, h]

theorem holds_memConstF_congr {atom' : W → Set P} {G G' : Set P}
    (h : genWords atom G = genWords atom' G') (F : ColorCode W) (z : Zω) :
    (memConstF atom F z).Holds G ↔ (memConstF atom' F z).Holds G' := by
  rw [holds_memConstF, holds_memConstF, h]

theorem holds_eqColorF_congr {atom' : W → Set P} {G G' : Set P}
    (h : genWords atom G = genWords atom' G') (F F' : ColorCode W) :
    (eqColorF atom F F').Holds G ↔ (eqColorF atom' F F').Holds G' := by
  rw [holds_eqColorF, holds_eqColorF, h]

theorem holds_eqF_bits_congr {atom' : W → Set P} {G G' : Set P}
    (h : genWords atom G = genWords atom' G') (y y' : PtCode W) :
    (eqF (y.bits atom) (y'.bits atom)).Holds G ↔ (eqF (y.bits atom') (y'.bits atom')).Holds G' := by
  rw [holds_eqF_bits, holds_eqF_bits, h]

end Truth

section PointEquality

variable {P : Type} [Preorder P]

theorem val_eqF_symm (x x' : Bits P) : (eqF x x').val = (eqF x' x).val :=
  BForm.val_eq_of_holds fun _ _ _ _ => by rw [holds_eqF, holds_eqF]; exact eq_comm

theorem val_eqF_trans (x x' x'' : Bits P) :
    (eqF x x').val ⊓ (eqF x' x'').val ≤ (eqF x x'').val := by
  rw [← BF.val_and]
  refine BForm.val_le_of_holds fun G _ _ _ h => ?_
  rw [BF.holds_and, holds_eqF, holds_eqF] at h
  rw [holds_eqF]
  exact h.1.trans h.2

theorem val_memF_congr {W : Type} (atom : W → Set P) (F : ColorCode W) (x x' : Bits P) :
    (eqF x x').val ⊓ (memF atom F (fun _ => x)).val ≤ (memF atom F (fun _ => x')).val := by
  rw [← BF.val_and]
  refine BForm.val_le_of_holds fun G _ _ _ h => ?_
  rw [BF.holds_and, holds_eqF, holds_memF] at h
  rw [holds_memF]
  have e : readTuple (fun _ => x') G = readTuple (fun _ => x) G := funext fun _ => h.1.symm
  rw [e]
  exact h.2

/-- A unary color is independent. -/
theorem unary_indep {W : Type} (atom : W → Set P) (F : ColorCode W) (hF : ∃ i, F.dim = {i}) (a b : Bits P) :
    (memF atom F (fun _ => a)).val ⊓ (memF atom F (fun _ => b)).val ⊓ (adjF a b).val = ⊥ := by
  obtain ⟨i0, hF⟩ := hF
  apply le_antisymm _ bot_le
  rw [← BForm.val_bot (P := P)]
  rw [← BF.val_and, ← BF.val_and]
  refine BForm.val_le_of_holds fun G _ _ _ h => ?_
  rw [BF.holds_and, BF.holds_and] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [holds_memF] at h1 h2
  rw [holds_adjF] at h3
  have hc := (isColor_eval (genWords atom G) F).2.2
  rw [hF] at hc
  exact (hc _ h1 _ h2 (fun i hi => by
    rw [Finset.mem_singleton] at hi
    subst hi
    exact h3)).elim

theorem adjF_congr (a a' b b' : Bits P) :
    (eqF a a').val ⊓ (eqF b b').val ⊓ (adjF a b).val ≤ (adjF a' b').val := by
  rw [← BForm.val_and, ← BForm.val_and]
  refine BForm.val_le_of_holds fun G _ _ _ h => ?_
  rw [BForm.holds_and, BForm.holds_and, holds_eqF, holds_eqF] at h
  rw [holds_adjF] at h ⊢
  rw [← h.1.1, ← h.1.2]
  exact h.2

/-- Two names of points whose bit atoms are downward closed and agree below `z` are forced equal
by `z`. -/
theorem forces_eqF_of_agree {x x' : Bits P} {z : P}
    (hx : ∀ n b, ∀ a ∈ x n b, ∀ c ≤ a, c ∈ x n b)
    (hx' : ∀ n b, ∀ a ∈ x' n b, ∀ c ≤ a, c ∈ x' n b)
    (h : ∀ n b, ∀ u ≤ z, (u ∈ x n b ↔ u ∈ x' n b)) : z ⊩ (eqF x x').val := by
  rw [BForm.forces_val_iff]
  intro G hG hzG _
  rw [holds_eqF]
  refine readBits_congr fun n b => ⟨?_, ?_⟩
  · rintro ⟨a, haG, hax⟩
    obtain ⟨c, hcG, hca, hcz⟩ := hG.directed haG hzG
    exact ⟨c, hcG, (h n b c hcz).1 (hx n b a hax c hca)⟩
  · rintro ⟨a, haG, hax⟩
    obtain ⟨c, hcG, hca, hcz⟩ := hG.directed haG hzG
    exact ⟨c, hcG, (h n b c hcz).2 (hx' n b a hax c hca)⟩

end PointEquality

/-! ## Boolean values -/

section Values

variable {P : Type} [Preorder P] {W : Type} (atom : W → Set P)

theorem val_memConstF (F : ColorCode W) (z : Zω) :
    (memConstF atom F z).val = ⨅ m, (meetsF atom F (restr F.dim m z)).val := by
  rw [memConstF, BF.val_bigAnd]

/-- Monotonicity of `[F ∩ box σ ≠ ∅]` in the box. -/
theorem val_meetsF_mono {F : ColorCode W} {σ τ : Stem} (h : boxSet F.dim σ ⊆ boxSet F.dim τ) :
    (meetsF atom F σ).val ≤ (meetsF atom F τ).val :=
  BForm.val_le_of_holds fun G _ _ _ hG => by
    rw [holds_meetsF] at hG ⊢
    exact hG.mono (Set.inter_subset_inter_right _ h)

/-- A color code never meets two everywhere-crossing boxes. -/
theorem val_meetsF_inf_eq_bot {F : ColorCode W} {σ τ : Stem} (hc : Crossing F.dim σ τ) :
    (meetsF atom F σ).val ⊓ (meetsF atom F τ).val = ⊥ := by
  have h : (BForm.and (meetsF atom F σ) (meetsF atom F τ)).val ≤ (BForm.bot : BForm P).val := by
    refine BForm.val_le_of_holds fun G _ _ _ hG => ?_
    rw [BForm.holds_and, holds_meetsF, holds_meetsF] at hG
    exact (not_indepOn_iff.2 ⟨σ, τ, hc, hG.1, hG.2⟩ (isColor_eval _ F).2.2).elim
  rw [BForm.val_and, BForm.val_bot] at h
  exact le_bot_iff.1 h

/-! ### Formula (7) -/

theorem mem_forcedSet_iff {F : ColorCode W} {a : P} {z : Zω} :
    z ∈ forcedSet atom F a ↔ ∀ m, a ⊩ (meetsF atom F (restr F.dim m z)).val := by
  show a ⊩ (memConstF atom F z).val ↔ _
  rw [val_memConstF, forces_iInf]

/-- Equivalently, every basic neighbourhood of `z` is forced by `a` to meet `F`. -/
theorem mem_forcedSet_iff_boxSet {F : ColorCode W} {a : P} {z : Zω} :
    z ∈ forcedSet atom F a ↔ ∀ σ, z ∈ boxSet F.dim σ → a ⊩ (meetsF atom F σ).val := by
  rw [mem_forcedSet_iff]
  refine ⟨fun h σ hz => ?_, fun h m => h _ (mem_boxSet_restr_self _ _ _)⟩
  obtain ⟨N, hN⟩ : ∃ N, boxSet F.dim (restr F.dim N z) ⊆ boxSet F.dim σ := by
    refine ⟨F.dim.sup fun i => (σ i).length, fun x hx => ?_⟩
    refine mem_boxSet_iff_getElem?.2 fun i hi k v hv => ?_
    have hk : k < F.dim.sup fun i => (σ i).length :=
      lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hv).1
        (Finset.le_sup (f := fun i => (σ i).length) hi)
    rw [mem_boxSet_restr.1 hx i hi k hk]
    exact mem_boxSet_iff_getElem?.1 hz i hi k v hv
  exact (h N).of_le (val_meetsF_mono atom hN)

theorem isClosed_forcedSet (F : ColorCode W) (a : P) : IsClosed (forcedSet atom F a) := by
  have h : forcedSet atom F a =
      ⋂ m, {z : Zω | restr F.dim m z ∈ {s | a ⊩ (meetsF atom F s).val}} := by
    ext z
    rw [mem_forcedSet_iff, Set.mem_iInter]
    rfl
  rw [h]
  exact isClosed_iInter fun m => isClosed_restr_mem _ _ _

theorem isCyl_forcedSet (F : ColorCode W) (a : P) : IsCyl F.dim (forcedSet atom F a) := by
  intro x y hxy hx
  rw [mem_forcedSet_iff] at hx ⊢
  intro m
  have e : restr F.dim m y = restr F.dim m x :=
    restr_congr fun i hi k _ => by rw [hxy i hi]
  rw [e]
  exact hx m

/-- Points forced into `F` by compatible conditions are not `G^d`-adjacent. -/
theorem not_gAdjOn_forcedSet {F : ColorCode W} {a b : P} (hab : Compat a b) {z z' : Zω}
    (hz : z ∈ forcedSet atom F a) (hz' : z' ∈ forcedSet atom F b) : ¬ GAdjOn F.dim z z' := by
  intro hadj
  obtain ⟨N, hc⟩ := exists_crossing_restr hadj
  obtain ⟨c, hca, hcb⟩ := hab
  have h := forces_inf.2
    ⟨((mem_forcedSet_iff atom).1 hz N).mono hca, ((mem_forcedSet_iff atom).1 hz' N).mono hcb⟩
  rw [val_meetsF_inf_eq_bot atom hc] at h
  exact not_forces_bot c h

/-- (7): `P_a(F)` is a color on the coordinates of `F`. -/
theorem isColor_forcedSet (F : ColorCode W) (a : P) : IsColor F.dim (forcedSet atom F a) :=
  ⟨isClosed_forcedSet atom F a, isCyl_forcedSet atom F a,
    fun _ hz _ hz' => not_gAdjOn_forcedSet atom (Compat.refl a) hz hz'⟩

/-- (7): for compatible `a, b`, `P_a(F) ∪ P_b(F)` is independent. -/
theorem indepOn_forcedSet_union {F : ColorCode W} {a b : P} (hab : Compat a b) :
    IndepOn F.dim (forcedSet atom F a ∪ forcedSet atom F b) := by
  rintro z (hz | hz) z' (hz' | hz')
  · exact not_gAdjOn_forcedSet atom (Compat.refl a) hz hz'
  · exact not_gAdjOn_forcedSet atom hab hz hz'
  · exact not_gAdjOn_forcedSet atom hab.symm hz hz'
  · exact not_gAdjOn_forcedSet atom (Compat.refl b) hz hz'

/-! ### (1) and sections in `RO P` -/

theorem val_avoidDopF (F : ColorCode W) (e : Finset ℕ) (x : ℕ → Bits P) :
    (avoidDopF atom F e x).val = ⨅ (σ : FStem (F.dim \ e)) (τ : FStem (F.dim \ e))
      (_ : Crossing (F.dim \ e) σ.toStem τ.toStem),
        (memF atom (.dop F e σ.toStem τ.toStem) x).valᶜ := by
  rw [avoidDopF, BF.val_bigAnd]
  apply le_antisymm
  · refine le_iInf fun σ => le_iInf fun τ => le_iInf fun hc => iInf_le_of_le (σ, τ) ?_
    rw [ite_eq_left hc, BForm.val_not]
  · refine le_iInf fun στ => ?_
    by_cases hc : Crossing (F.dim \ e) στ.1.toStem στ.2.toStem
    · rw [ite_eq_left hc, BForm.val_not]
      exact iInf_le_of_le στ.1 (iInf_le_of_le στ.2 (iInf_le_of_le hc le_rfl))
    · rw [ite_eq_right hc, BF.val_top]
      exact le_top

/-- (1) in `RO P`: `⟦y avoids all D_{e,σ,τ}(F)⟧ ≤ ⟦the section code reads as the section⟧`. -/
theorem val_avoidDopF_le_secEqF (F : ColorCode W) (e : Finset ℕ) (y : ℕ → PtCode W) :
    (avoidDopF atom F e (fun i => (y i).bits atom)).val ≤ (secEqF atom F e y).val :=
  BForm.val_le_of_holds fun _ _ _ _ h => holds_secEqF_of_avoidDopF atom F e y h

/-- Membership in the section code gives membership of the merged tuple in `F`. -/
theorem val_memF_sec_le (F : ColorCode W) (e : Finset ℕ) (y : ℕ → PtCode W) (x : ℕ → Bits P) :
    (memF atom (.sec F e y) x).val ≤ (memF atom F (mergeBits e (fun i => (y i).bits atom) x)).val :=
  BForm.val_le_of_holds fun _ _ _ _ h => ((holds_memF_sec atom F e y x).1 h).2

/-- Under `⟦y avoids all D_{e,σ,τ}(F)⟧`, membership of the merged tuple in `F` gives membership
in the section code. -/
theorem val_avoidDopF_inf_memF_le (F : ColorCode W) (e : Finset ℕ) (y : ℕ → PtCode W)
    (x : ℕ → Bits P) :
    (avoidDopF atom F e (fun i => (y i).bits atom)).val ⊓
        (memF atom F (mergeBits e (fun i => (y i).bits atom) x)).val ≤
      (memF atom (.sec F e y) x).val := by
  rw [← BForm.val_and]
  refine BForm.val_le_of_holds fun G _ _ _ h => ?_
  rw [BForm.holds_and] at h
  have hsec := (holds_secEqF atom F e y).1 (holds_secEqF_of_avoidDopF atom F e y h.1)
  rw [holds_memF_sec]
  exact ⟨(eval_sec_eq_iff _ F e y).1 hsec, h.2⟩

/-- Under `⟦y avoids all D_{e,σ,τ}(F)⟧`, membership in the section code is membership of the
merged tuple. -/
theorem val_avoidDopF_inf_memF_sec (F : ColorCode W) (e : Finset ℕ) (y : ℕ → PtCode W)
    (x : ℕ → Bits P) :
    (avoidDopF atom F e (fun i => (y i).bits atom)).val ⊓ (memF atom (.sec F e y) x).val =
      (avoidDopF atom F e (fun i => (y i).bits atom)).val ⊓
        (memF atom F (mergeBits e (fun i => (y i).bits atom) x)).val :=
  le_antisymm (le_inf inf_le_left (inf_le_right.trans (val_memF_sec_le atom F e y x)))
    (le_inf inf_le_left (val_avoidDopF_inf_memF_le atom F e y x))

/-- Equal color codes have the same members. -/
theorem val_eqColorF_inf_memF_le {F F' : ColorCode W} (h : F.dim = F'.dim) (x : ℕ → Bits P) :
    (eqColorF atom F F').val ⊓ (memF atom F x).val ≤ (memF atom F' x).val := by
  rw [← BForm.val_and]
  refine BForm.val_le_of_holds fun G _ _ _ hG => ?_
  rw [BForm.holds_and, holds_eqColorF_of_dim_eq atom h, holds_memF] at hG
  rw [holds_memF, ← hG.1]
  exact hG.2

/-- The membership value of a ground point is the forcing set of (7). -/
theorem forces_memConstF_iff {F : ColorCode W} {a : P} {z : Zω} :
    a ⊩ (memConstF atom F z).val ↔ z ∈ forcedSet atom F a := Iff.rfl

end Values

/-! ## Transport along maps of words -/

section Map

variable {W W' : Type} (f : W → W')

theorem PtCode.mem_map_entries {y : PtCode W} {n : ℕ} {b : Bool} {w' : W'} :
    (n, b, w') ∈ (y.map f).entries ↔ ∃ w, (n, b, w) ∈ y.entries ∧ f w = w' := by
  constructor
  · rintro ⟨⟨n₀, b₀, w₀⟩, h, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨w₀, h, rfl⟩
  · rintro ⟨w, h, rfl⟩
    exact ⟨(n, b, w), h, rfl⟩

open Classical in
theorem PtCode.eval_map (g' : Set W') (y : PtCode W) :
    (y.map f).eval g' = y.eval (f ⁻¹' g') := by
  have key : ∀ (n : ℕ) (b : Bool), (∃ w' ∈ g', (n, b, w') ∈ (y.map f).entries) ↔
      ∃ w ∈ f ⁻¹' g', (n, b, w) ∈ y.entries := by
    intro n b
    constructor
    · rintro ⟨w', hw', h⟩
      obtain ⟨w, hw, rfl⟩ := (PtCode.mem_map_entries f).1 h
      exact ⟨w, hw', hw⟩
    · rintro ⟨w, hw, h⟩
      exact ⟨f w, hw, (PtCode.mem_map_entries f).2 ⟨w, h, rfl⟩⟩
  funext n
  show (if ∃ w' ∈ g', (n, false, w') ∈ (y.map f).entries then 0
      else if ∃ w' ∈ g', (n, true, w') ∈ (y.map f).entries then 1 else 2) =
    (if ∃ w ∈ f ⁻¹' g', (n, false, w) ∈ y.entries then 0
      else if ∃ w ∈ f ⁻¹' g', (n, true, w) ∈ y.entries then 1 else 2)
  simp only [key]

theorem evalTuple_map (g' : Set W') (y : ℕ → PtCode W) :
    evalTuple g' (fun i => (y i).map f) = evalTuple (f ⁻¹' g') y :=
  funext fun i => PtCode.eval_map f g' (y i)

theorem ColorCode.dim_map (F : ColorCode W) : (F.map f).dim = F.dim := by
  induction F with
  | tree d T => rfl
  | dop F e σ τ _ => rfl
  | sec F e y ih =>
    show (F.map f).dim \ e = F.dim \ e
    rw [ih]

theorem ColorCode.eval_map (g' : Set W') (F : ColorCode W) :
    (F.map f).eval g' = F.eval (f ⁻¹' g') := by
  induction F with
  | tree d T =>
    show clean d (treeSet d {σ | ∃ w' ∈ g', (σ, w') ∈ (fun e : Stem × W => (e.1, f e.2)) '' T}) =
      clean d (treeSet d {σ | ∃ w ∈ f ⁻¹' g', (σ, w) ∈ T})
    congr 3
    ext σ
    constructor
    · rintro ⟨w', hw', ⟨σ₀, w₀⟩, h, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨w₀, hw', h⟩
    · rintro ⟨w, hw, h⟩
      exact ⟨f w, hw, (σ, w), h, rfl⟩
  | dop F e σ τ ih =>
    show clean e (Dop (F.map f).dim e σ τ ((F.map f).eval g')) =
      clean e (Dop F.dim e σ τ (F.eval (f ⁻¹' g')))
    rw [ih, ColorCode.dim_map]
  | sec F e y ih =>
    show clean ((F.map f).dim \ e)
        (Sec e (evalTuple g' (fun i => (y i).map f)) ((F.map f).eval g')) =
      clean (F.dim \ e) (Sec e (evalTuple (f ⁻¹' g') y) (F.eval (f ⁻¹' g')))
    rw [ih, ColorCode.dim_map, evalTuple_map]

variable {P : Type}

theorem genWords_comp (atom' : W' → Set P) (G : Set P) :
    genWords (atom' ∘ f) G = f ⁻¹' genWords atom' G := rfl

theorem PtCode.bits_map (atom' : W' → Set P) (y : PtCode W) :
    (y.map f).bits atom' = y.bits (atom' ∘ f) := by
  funext n b
  ext p
  simp only [PtCode.bits, Set.mem_iUnion₂, Set.mem_ofPred_eq, Function.comp_apply]
  constructor
  · rintro ⟨w', h, hp⟩
    obtain ⟨w, hw, rfl⟩ := (PtCode.mem_map_entries f).1 h
    exact ⟨w, hw, hp⟩
  · rintro ⟨w, hw, hp⟩
    exact ⟨f w, (PtCode.mem_map_entries f).2 ⟨w, hw, rfl⟩, hp⟩

theorem holds_meetsF_map (atom' : W' → Set P) (F : ColorCode W) (σ : Stem) {G : Set P} :
    (meetsF atom' (F.map f) σ).Holds G ↔ (meetsF (atom' ∘ f) F σ).Holds G := by
  rw [holds_meetsF, holds_meetsF, ColorCode.eval_map, ColorCode.dim_map, genWords_comp]

theorem holds_memF_map (atom' : W' → Set P) (F : ColorCode W) (x : ℕ → Bits P) {G : Set P} :
    (memF atom' (F.map f) x).Holds G ↔ (memF (atom' ∘ f) F x).Holds G := by
  rw [holds_memF, holds_memF, ColorCode.eval_map, genWords_comp]

theorem holds_memConstF_map (atom' : W' → Set P) (F : ColorCode W) (z : Zω) {G : Set P} :
    (memConstF atom' (F.map f) z).Holds G ↔ (memConstF (atom' ∘ f) F z).Holds G := by
  rw [holds_memConstF, holds_memConstF, ColorCode.eval_map, genWords_comp]

theorem holds_eqColorF_map (atom' : W' → Set P) (F F' : ColorCode W) {G : Set P} :
    (eqColorF atom' (F.map f) (F'.map f)).Holds G ↔ (eqColorF (atom' ∘ f) F F').Holds G := by
  rw [holds_eqColorF, holds_eqColorF, ColorCode.eval_map, ColorCode.eval_map, genWords_comp]
  have h1 := ColorCode.dim_map f F
  have h2 := ColorCode.dim_map f F'
  revert h1
  generalize (F.map f).dim = d1
  intro h1
  subst h1
  rw [h2]

theorem holds_eqF_map (atom' : W' → Set P) (y y' : PtCode W) {G : Set P} :
    (eqF ((y.map f).bits atom') ((y'.map f).bits atom')).Holds G ↔
      (eqF (y.bits (atom' ∘ f)) (y'.bits (atom' ∘ f))).Holds G := by
  rw [PtCode.bits_map, PtCode.bits_map]

variable [Preorder P]

theorem val_meetsF_map (atom' : W' → Set P) (F : ColorCode W) (σ : Stem) :
    (meetsF atom' (F.map f) σ).val = (meetsF (atom' ∘ f) F σ).val :=
  BForm.val_eq_of_holds fun _ _ _ _ => holds_meetsF_map f atom' F σ

theorem val_memF_map (atom' : W' → Set P) (F : ColorCode W) (x : ℕ → Bits P) :
    (memF atom' (F.map f) x).val = (memF (atom' ∘ f) F x).val :=
  BForm.val_eq_of_holds fun _ _ _ _ => holds_memF_map f atom' F x

theorem val_memF_map_bits (atom' : W' → Set P) (F : ColorCode W) (y : ℕ → PtCode W) :
    (memF atom' (F.map f) (fun i => ((y i).map f).bits atom')).val =
      (memF (atom' ∘ f) F (fun i => (y i).bits (atom' ∘ f))).val := by
  simp only [PtCode.bits_map]
  exact val_memF_map f atom' F _

theorem val_memConstF_map (atom' : W' → Set P) (F : ColorCode W) (z : Zω) :
    (memConstF atom' (F.map f) z).val = (memConstF (atom' ∘ f) F z).val :=
  BForm.val_eq_of_holds fun _ _ _ _ => holds_memConstF_map f atom' F z

theorem forcedSet_map (atom' : W' → Set P) (F : ColorCode W) (a : P) :
    forcedSet atom' (F.map f) a = forcedSet (atom' ∘ f) F a := by
  ext z
  rw [← forces_memConstF_iff, ← forces_memConstF_iff, val_memConstF_map]

theorem val_eqColorF_map (atom' : W' → Set P) (F F' : ColorCode W) :
    (eqColorF atom' (F.map f) (F'.map f)).val = (eqColorF (atom' ∘ f) F F').val :=
  BForm.val_eq_of_holds fun _ _ _ _ => holds_eqColorF_map f atom' F F'

end Map

end

end OCA
