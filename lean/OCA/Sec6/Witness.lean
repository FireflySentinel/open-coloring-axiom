import OCA.Sec6.Start
import OCA.L2.Proj

/-!
# PROOF.md §5 「证明的准备」, first kind of witness: codes of the colors (2) of the quotient

For a downward closed `K ⊆ D_{<l}` (giving the complete suborder `B = S[K]` of `S_l`), a color code
`F` and a finite word `a` (a condition of the quotient, e.g. a finite Cohen condition outside `K`,
or the empty word), the color
`P_a(F) = {z : a ⊩_{S_l / G_B} z ∈ F}`
of (2) has a `B`-code `W`: a ground color code supported by `K`, decided below some condition of
`C_l` (`exists_quot_witness`).  The property used is (`WProp`): whenever `c` (a pair whose word is
supported by `K`) forces, together with `a`, that a tuple `x` of point codes supported by `K` lies
in `F`, then `c` forces `x ∈ W`.

Ingredients: the projection `π : C_l * S_l → C_l * S[K]` (`OCA.L1.projP`, Lemma 1), the
pull-back of Boolean values along it (`OCA.L2.pull`, `OCA.L2.preF`), `S[K]` ccc in `V[H_l]`
(`OCA.Sec6.iccc`), and the decision of countably many Boolean values by countable sets of words
(`OCA.TwoStep.PairRep.exists_decide_code`).
-/

namespace OCA

open Classical

noncomputable section

namespace Sec6

attribute [local instance] wordOrderTop

/-! ## Codes read through their own words -/

section Congr

variable {W : Type}

open Classical in
theorem PtCode.eval_congr_words {g g' : Set W} {y : PtCode W}
    (h : ∀ w ∈ y.words, w ∈ g ↔ w ∈ g') : y.eval g = y.eval g' := by
  have key : ∀ (n : ℕ) (b : Bool), (∃ w ∈ g, (n, b, w) ∈ y.entries) ↔
      ∃ w ∈ g', (n, b, w) ∈ y.entries := by
    intro n b
    constructor
    · rintro ⟨w, hw, he⟩
      exact ⟨w, (h w ⟨n, b, he⟩).1 hw, he⟩
    · rintro ⟨w, hw, he⟩
      exact ⟨w, (h w ⟨n, b, he⟩).2 hw, he⟩
  funext n
  show (if ∃ w ∈ g, (n, false, w) ∈ y.entries then 0
      else if ∃ w ∈ g, (n, true, w) ∈ y.entries then 1 else 2) =
    (if ∃ w ∈ g', (n, false, w) ∈ y.entries then 0
      else if ∃ w ∈ g', (n, true, w) ∈ y.entries then 1 else 2)
  simp only [key]

theorem ColorCode.eval_congr_words {g g' : Set W} :
    ∀ {F : ColorCode W}, (∀ w ∈ F.words, w ∈ g ↔ w ∈ g') → F.eval g = F.eval g'
  | .tree d T, h => by
    show ColorCode.clean d (treeSet d {σ | ∃ w ∈ g, (σ, w) ∈ T}) =
      ColorCode.clean d (treeSet d {σ | ∃ w ∈ g', (σ, w) ∈ T})
    congr 3
    ext σ
    constructor
    · rintro ⟨w, hw, he⟩
      exact ⟨w, (h w ⟨σ, he⟩).1 hw, he⟩
    · rintro ⟨w, hw, he⟩
      exact ⟨w, (h w ⟨σ, he⟩).2 hw, he⟩
  | .dop F e σ τ, h => by
    show ColorCode.clean e (Dop F.dim e σ τ (F.eval g)) =
      ColorCode.clean e (Dop F.dim e σ τ (F.eval g'))
    rw [ColorCode.eval_congr_words (F := F) h]
  | .sec F e y, h => by
    show ColorCode.clean (F.dim \ e) (Sec e (evalTuple g y) (F.eval g)) =
      ColorCode.clean (F.dim \ e) (Sec e (evalTuple g' y) (F.eval g'))
    have h1 : F.eval g = F.eval g' :=
      ColorCode.eval_congr_words (F := F) fun w hw => h w (Or.inl hw)
    have h2 : evalTuple g y = evalTuple g' y := funext fun i =>
      PtCode.eval_congr_words fun w hw => h w (Or.inr (Set.mem_iUnion.2 ⟨i, hw⟩))
    rw [h1, h2]

variable {P : Type} [Preorder P]

/-- The values of `memF` depend on the atoms only through the words of the codes. -/
theorem val_memF_congr_atoms {atom atom' : W → Set P} {F : ColorCode W} {x : ℕ → PtCode W}
    (hF : ∀ w ∈ F.words, atom w = atom' w) (hx : ∀ i, ∀ w ∈ (x i).words, atom w = atom' w) :
    (memF atom F (fun i => (x i).bits atom)).val =
      (memF atom' F (fun i => (x i).bits atom')).val := by
  refine BForm.val_eq_of_holds fun G _ _ _ => ?_
  rw [holds_memF_bits, holds_memF_bits]
  have hg : ∀ w, (∃ i, w ∈ (x i).words) ∨ w ∈ F.words →
      (w ∈ genWords atom G ↔ w ∈ genWords atom' G) := by
    rintro w (⟨i, hw⟩ | hw)
    · show (G ∩ atom w).Nonempty ↔ (G ∩ atom' w).Nonempty
      rw [hx i w hw]
    · show (G ∩ atom w).Nonempty ↔ (G ∩ atom' w).Nonempty
      rw [hF w hw]
  have h1 : evalTuple (genWords atom G) x = evalTuple (genWords atom' G) x := funext fun i =>
    PtCode.eval_congr_words fun w hw => hg w (Or.inl ⟨i, hw⟩)
  rw [h1, ColorCode.eval_congr_words fun w hw => hg w (Or.inr hw)]

/-- Membership in a color implies that the color meets the box of the restriction. -/
theorem memF_inf_tupleStemF_le (atom : W → Set P) (F : ColorCode W) (x : ℕ → Bits P) (m : ℕ)
    (ρ : LevelStem F.dim m) :
    (memF atom F x).val ⊓ (tupleStemF x F.dim m ρ).val ≤ (meetsF atom F ρ.toStem).val := by
  have key := BForm.val_le_of_holds (φ := BForm.and (memF atom F x) (tupleStemF x F.dim m ρ))
    (ψ := meetsF atom F ρ.toStem) fun G _ _ _ h => by
      rw [BForm.holds_and, holds_memF, holds_tupleStemF] at h
      rw [holds_meetsF]
      refine ⟨readTuple x G, h.1, ?_⟩
      rw [← h.2]
      exact mem_boxSet_restr_self _ _ _
  simpa only [BForm.val_and] using key

end Congr

/-! ## `C_l * S[K]` and the projection onto it -/

section Base

variable {l : Th} {K : Set Node}

/-- `C_l * S[K]`. -/
abbrev PB (l : Th) (K : Set Node) : Type := PJ (l : WithTop Th) (l : WithTop Th) K

/-- `(p, s) ↦ (p, s|K)`. -/
def piB (hKd : DownClosed K) (z : PG spec l) : PB l K :=
  ⟨L1.projP hKd z, L1.supp_restrict_subset _ _⟩

theorem piB_val (hKd : DownClosed K) (z : PG spec l) :
    (piB hKd z).val.val = (z.val.1, z.val.2.restrict K) := rfl

theorem projP_eq (hKd : DownClosed K) {z : PG spec l} (hz : z.val.2.supp ⊆ K) :
    L1.projP hKd z = z :=
  L1.PT.ext' (by
    show (z.val.1, z.val.2.restrict K) = z.val
    rw [L1.restrict_eq_self hz])

theorem piB_eq (hKd : DownClosed K) {z : PG spec l} (hz : z.val.2.supp ⊆ K) :
    (piB hKd z).val = z :=
  projP_eq hKd hz

theorem piB_of_mem (hKd : DownClosed K) (b : PB l K) : piB hKd b.val = b :=
  Subtype.ext (piB_eq hKd b.prop)

theorem piB_isProj (hKd : DownClosed K) : L2.IsProj (piB (l := l) hKd) where
  mono _ _ h := (L1.projP_isProj le_rfl hKd).mono h
  lift z y hy := by
    have hπ := L1.projP_isProj (α := (l : WithTop Th)) (β := (l : WithTop Th)) le_rfl hKd
    obtain ⟨z₀, hz₀y, hz₀z⟩ := hπ.red (show y.val ≤ L1.projP hKd z from hy)
    refine ⟨z₀, hz₀z, ?_⟩
    show L1.projP hKd z₀ ≤ y.val
    have h1 := hπ.mono hz₀y
    rwa [hπ.idem, projP_eq hKd y.prop] at h1

/-- `C_l * S[K]` represents the two-step iteration `LI l K`. -/
def repB : TwoStep.PairRep (LI l K) (PB l K) where
  c x := ⟨x.val.val.1, x.val.mem.1⟩
  w x := x.val.val.2
  ok x := RO.subset_reg ⟨x.val.mem.2, x.prop⟩
  le_iff _ _ := Iff.rfl
  exists_rep p s h := by
    obtain ⟨r, hr, hrs⟩ := exists_sok_of_forces_legI h p le_rfl
    exact ⟨⟨⟨(r.val, s), r.mem, hrs⟩, supp_of_forces_legI h⟩, hr, rfl⟩

theorem pre_atom_eq (hKd : DownClosed K) {w : Word} (hw : w.supp ⊆ K) :
    L2.pre (piB (l := l) hKd) ((repB (l := l) (K := K)).atom w) = wordAtom w := by
  ext z
  constructor
  · rintro ⟨b, hb, hzb⟩
    have h1 : z.val.2 ≤ z.val.2.restrict K := L1.le_restrict _ _
    exact h1.trans (hzb.2.trans hb)
  · intro hz
    refine ⟨piB hKd z, ?_, le_rfl⟩
    show z.val.2.restrict K ≤ w
    have h1 := L1.restrict_mono (J := K) (show z.val.2 ≤ w from hz)
    rwa [L1.restrict_eq_self hw] at h1

/-- Pulled-back point codes supported by `K`. -/
theorem preBits_codeBits (hKd : DownClosed K) {y : PCode} (hy : y.nodes ⊆ K) :
    L2.preBits (piB (l := l) hKd) (y.bits (repB (l := l) (K := K)).atom) = codeBits y := by
  rw [L2.preBits_bits]
  funext n b
  show (⋃ w ∈ {w | (n, b, w) ∈ y.entries}, L2.pre (piB hKd) ((repB (l := l) (K := K)).atom w)) =
    ⋃ w ∈ {w | (n, b, w) ∈ y.entries}, (wordAtom w : Set (PG spec l))
  refine Set.iUnion₂_congr fun w hw => pre_atom_eq hKd fun m hm => hy ?_
  exact Set.mem_iUnion₂.2 ⟨w, ⟨n, b, hw⟩, hm⟩

/-- Forcing a pulled-back formula at `z` is forcing it at `π z`. -/
theorem forces_preF (hKd : DownClosed K) (φ : BForm (PB l K)) (z : PG spec l) :
    z ⊩ (L2.preF (piB hKd) φ).val ↔ piB hKd z ⊩ φ.val := by
  rw [L2.val_preF (piB_isProj hKd)]
  exact L2.forces_pull (piB_isProj hKd)

/-- The value of `x ∈ W` for codes supported by `K`, pulled back from `C_l * S[K]`. -/
theorem forces_memF_iff_B (hKd : DownClosed K) {W : CCode} (hW : W.nodes ⊆ K) {x : ℕ → PCode}
    (hx : ∀ i, (x i).nodes ⊆ K) (z : PG spec l) :
    z ⊩ (memF wordAtom W (fun i => codeBits (x i))).val ↔
      piB hKd z ⊩ (memF (repB (l := l) (K := K)).atom W
        (fun i => (x i).bits (repB (l := l) (K := K)).atom)).val := by
  rw [← forces_preF hKd, L2.preF_memF]
  simp only [L2.preBits_bits]
  rw [val_memF_congr_atoms (atom' := wordAtom) (fun w hw => pre_atom_eq hKd fun m hm =>
      hW (Set.mem_iUnion₂.2 ⟨w, hw, hm⟩))
    (fun i w hw => pre_atom_eq hKd fun m hm => hx i (Set.mem_iUnion₂.2 ⟨w, hw, hm⟩))]
  rfl

theorem forces_tupleStemF_iff_B (hKd : DownClosed K) {x : ℕ → PCode} (hx : ∀ i, (x i).nodes ⊆ K)
    (d : Finset ℕ) (m : ℕ) (ρ : LevelStem d m) (z : PG spec l) :
    z ⊩ (tupleStemF (fun i => codeBits (x i)) d m ρ).val ↔
      piB hKd z ⊩ (tupleStemF (fun i => (x i).bits (repB (l := l) (K := K)).atom) d m ρ).val := by
  rw [← forces_preF hKd, L2.preF_tupleStemF]
  simp only [preBits_codeBits hKd (hx _)]

end Base


/-! ## Formula helpers -/

section Helpers

variable {P : Type} [Preorder P]

/-- `⟦x ∈ N⟧` for box values given by formulas. -/
def boxMemF (d : Finset ℕ) (A : Stem → BForm P) (x : ℕ → Bits P) : BForm P :=
  .iInf fun m => BF.bigOr fun ρ : LevelStem d m => BF.and (tupleStemF x d m ρ) (A ρ.toStem)

theorem holds_boxMemF (d : Finset ℕ) (A : Stem → BForm P) (x : ℕ → Bits P) {G : Set P} :
    (boxMemF d A x).Holds G ↔ ∀ m, (A (restr d m (readTuple x G))).Holds G := by
  simp only [boxMemF, BForm.holds_iInf, BF.holds_bigOr, BF.holds_and, holds_tupleStemF]
  refine forall_congr' fun m => ⟨?_, fun h => ?_⟩
  · rintro ⟨ρ, hρ, h⟩
    rwa [hρ]
  · refine ⟨fun i k => readTuple x G i k, (toStem_restr _ m _).symm, ?_⟩
    rw [toStem_restr]
    exact h

theorem val_boxMemF (d : Finset ℕ) (A : Stem → BForm P) (x : ℕ → Bits P) :
    (boxMemF d A x).val = ⨅ m : ℕ, ⨆ ρ : LevelStem d m, (tupleStemF x d m ρ).val ⊓ (A ρ.toStem).val := by
  simp only [boxMemF, BForm.val_iInf, BF.val_bigOr, BF.val_and]

theorem tupleStem_cover (x : ℕ → Bits P) (d : Finset ℕ) (m : ℕ) :
    ⨆ ρ : LevelStem d m, (tupleStemF x d m ρ).val = ⊤ := by
  rw [← BF.val_bigOr]
  refine BForm.val_eq_top_of_holds fun G _ _ => ?_
  rw [BF.holds_bigOr]
  exact ⟨fun i k => readTuple x G i k, by rw [holds_tupleStemF, toStem_restr]⟩

theorem val_meets_mono {A B : Set P} (h : A ⊆ B) : (BForm.meets A).val ≤ (BForm.meets B).val := by
  rw [BForm.val_meets, BForm.val_meets]
  exact iSup₂_le fun a ha => le_iSup₂_of_le (f := fun a (_ : a ∈ B) => ι a) a (h ha) le_rfl

/-- A color does not meet two crossing boxes. -/
theorem meetsF_crossing_bot {W : Type} (atom : W → Set P) (F : ColorCode W) {σ τ : Stem}
    (h : Crossing F.dim σ τ) : (meetsF atom F σ).val ⊓ (meetsF atom F τ).val = ⊥ := by
  have key := BForm.val_le_of_holds (φ := BForm.and (meetsF atom F σ) (meetsF atom F τ))
    (ψ := BForm.bot) fun G _ _ _ hG => by
      rw [BForm.holds_and, holds_meetsF, holds_meetsF] at hG
      obtain ⟨⟨x, hxF, hxσ⟩, ⟨y, hyF, hyτ⟩⟩ := hG
      exact absurd (h.gAdjOn hxσ hyτ) ((isColor_eval _ F).2.2 x hxF y hyF)
  rw [BForm.val_and, BForm.val_bot] at key
  exact le_bot_iff.1 key

end Helpers

/-! ## The witness -/

section Wit

variable {l : Th} {K : Set Node}

/-- The witness property for a `K`-code `W` of the color `P_a(F)` of (2) over `S[K]`, below
`q'`: if `c` (with word supported by `K`) forces, together with `a`, that `x` (supported by `K`)
lies in `F`, then `c` forces `x ∈ W`. -/
def WProp (l : Th) (K : Set Node) (F : CCode) (a : Word) (q' : Cond) (W : CCode) : Prop :=
  W.dim = F.dim ∧ W.Ctbl ∧ (∀ w ∈ W.words, w.Fin) ∧ W.nodes ⊆ K ∧
  ∀ c : PG spec l, Cle l c.val.1 q' → c.val.2.supp ⊆ K → ∀ x : ℕ → PCode,
    (∀ i, (x i).nodes ⊆ K) →
    c ⊩ ((BForm.meets (wordAtom a : Set (PG spec l))).val ⇨
      (memF wordAtom F (fun i => codeBits (x i))).val) →
    c ⊩ (memF wordAtom W (fun i => codeBits (x i))).val

theorem WProp.mono {F : CCode} {a : Word} {q' q'' : Cond} {W : CCode} (h : WProp l K F a q' W)
    (hq : Cle l q'' q') : WProp l K F a q'' W :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun c hc => h.2.2.2.2 c (CLe.trans hc hq)⟩

/-- Names of colors have codes (PROOF.md §5「闭集有可数码」): a name `N` of a closed set on `d`,
given by its box values in `C_l * S[K]` and independent (no condition forces two crossing boxes), is
read, below some condition of `C_l`, by a ground `K`-code `W`. -/
theorem exists_tree_code (h2 : CCCin (l : WithTop Th) (l : WithTop Th)) (hK : K ⊆ Dlt l)
    (hKd : DownClosed K) (d : Finset ℕ) (N : Stem → RO (PB l K))
    (hcross : ∀ σ τ, Crossing d σ τ → ∀ b : PB l K, b ⊩ N σ → b ⊩ N τ → False)
    (q : Cond) (hq : q ∈ Cs l) :
    ∃ q', Cle l q' q ∧ ∃ W : CCode, W.dim = d ∧ W.Ctbl ∧ (∀ w ∈ W.words, w.Fin) ∧
      W.nodes ⊆ K ∧ ∀ b : PB l K, Cle l b.val.val.1 q' → ∀ x : ℕ → PCode,
        (∀ i, (x i).nodes ⊆ K) →
        b ⊩ (⨅ m : ℕ, ⨆ ρ : LevelStem d m,
          (tupleStemF (fun i => (x i).bits (repB (l := l) (K := K)).atom) d m ρ).val ⊓
            N ρ.toStem) →
        (b.val : PG spec l) ⊩ (memF wordAtom W (fun i => codeBits (x i))).val := by
  let R := repB (l := l) (K := K)
  have hcc : CountablyClosed (C l) := countablyClosed_C l
  have hccc : (LI l K).ICCC := iccc h2 hK hKd
  -- enumerate the level stems
  haveI : Nonempty (Σ m : ℕ, LevelStem d m) := ⟨⟨0, fun _ k => k.elim0⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Σ m : ℕ, LevelStem d m)
  obtain ⟨p', hp', U, hU, hdec⟩ :=
    R.exists_decide_code hcc hccc (fun n => N (e n).2.toStem) ⟨q, hq⟩ ⊤
  let T : Set (Stem × Word) := {t | ∃ n, t.1 = (e n).2.toStem ∧ t.2 ∈ U n}
  let W : CCode := ColorCode.tree d T
  have hUw : ∀ n, ∀ w ∈ U n, w.Fin ∧ w.supp ⊆ K := by
    intro n w hw
    have hl : p' ⊩ legI l K w := ((hU n).2 w hw).1
    obtain ⟨r, -, hr⟩ := exists_sok_of_forces_legI hl p' le_rfl
    exact ⟨hr.1, supp_of_forces_legI hl⟩
  have hWw : ∀ w ∈ W.words, ∃ n, w ∈ U n := by
    rintro w ⟨σ, n, -, hw⟩
    exact ⟨n, hw⟩
  have hWnodes : W.nodes ⊆ K := by
    intro m hm
    obtain ⟨w, hw, hm⟩ := Set.mem_iUnion₂.1 hm
    obtain ⟨n, hn⟩ := hWw w hw
    exact (hUw n w hn).2 hm
  refine ⟨p'.val, ⟨p'.mem, hq, hp'⟩, W, rfl, ?_, fun w hw => ?_, hWnodes, ?_⟩
  · refine (Set.countable_iUnion fun n => (hU n).1.image (fun w => ((e n).2.toStem, w))).mono ?_
    rintro ⟨σ, w⟩ ⟨n, h1, h2⟩
    refine Set.mem_iUnion.2 ⟨n, w, h2, ?_⟩
    simp only at h1
    rw [h1]
  · obtain ⟨n, hn⟩ := hWw w hw
    exact (hUw n w hn).1
  intro b hc x hxK hbN
  let xB : ℕ → Bits (PB l K) := fun i => (x i).bits R.atom
  have hbp : R.c b ≤ p' := by
    obtain ⟨_, _, hle⟩ := hc
    exact hle
  have hdec' : ∀ n, ∀ b' ≤ b, b' ⊩ ((N (e n).2.toStem ⇨
      (BForm.meets (⋃ w ∈ U n, R.atom w)).val) ⊓
      ((BForm.meets (⋃ w ∈ U n, R.atom w)).val ⇨ N (e n).2.toStem)) := fun n b' hb' =>
    hdec n b' ((R.c_le hb').trans hbp) le_top
  -- (a) membership in the box-valued set
  let A : Stem → BForm (PB l K) := fun σ =>
    BForm.meets (⋃ n, ⋃ (_ : (e n).2.toStem = σ), ⋃ w ∈ U n, R.atom w)
  have hmem : b ⊩ (boxMemF d A xB).val := by
    rw [val_boxMemF]
    refine forces_iInf.2 fun m => forces_iSup.2 fun b' hb' => ?_
    obtain ⟨b'', hb'', ρ, hρ⟩ := forces_iSup.1 ((forces_iInf.1 hbN m).mono hb') b' le_rfl
    obtain ⟨hρ1, hρ2⟩ := forces_inf.1 hρ
    obtain ⟨n, hn⟩ := he ⟨m, ρ⟩
    refine ⟨b'', hb'', ρ, forces_inf.2 ⟨hρ1, ?_⟩⟩
    have hNρ : b'' ⊩ N (e n).2.toStem := by rw [hn]; exact hρ2
    have hUn := (forces_inf.1 (hdec' n b'' (hb''.trans hb'))).1.mp hNρ
    refine hUn.of_le (val_meets_mono fun y hy => ?_)
    obtain ⟨w, hw, hyw⟩ := Set.mem_iUnion₂.1 hy
    exact Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨by rw [hn], Set.mem_iUnion₂.2 ⟨w, hw, hyw⟩⟩⟩
  -- (b) independence
  let indF : BForm (PB l K) := BF.bigAnd fun nn : ℕ × ℕ =>
    if Crossing d (e nn.1).2.toStem (e nn.2).2.toStem then
      BForm.not (BForm.and (BForm.meets (⋃ w ∈ U nn.1, R.atom w))
        (BForm.meets (⋃ w ∈ U nn.2, R.atom w)))
    else BForm.top
  have hind : b ⊩ indF.val := by
    rw [BF.val_bigAnd]
    refine forces_iInf.2 fun nn => ?_
    by_cases hcr : Crossing d (e nn.1).2.toStem (e nn.2).2.toStem
    · rw [if_pos hcr, BForm.val_not, BForm.val_and]
      refine forces_compl.2 fun b' hb' hboth => ?_
      obtain ⟨h1, h2⟩ := forces_inf.1 hboth
      exact hcross _ _ hcr b' ((forces_inf.1 (hdec' nn.1 b' hb')).2.mp h1)
        ((forces_inf.1 (hdec' nn.2 b' hb')).2.mp h2)
    · rw [if_neg hcr, BForm.val_top]
      exact forces_top b
  -- (c) the code reads the box-valued set, which is independent
  have hW : (BForm.and (boxMemF d A xB) indF).val ≤ (memF R.atom W xB).val := by
    refine BForm.val_le_of_holds fun G _ _ _ h => ?_
    rw [BForm.holds_and, holds_boxMemF] at h
    rw [holds_memF, ColorCode.eval_tree]
    have hmemS : readTuple xB G ∈
        treeSet d {σ | ∃ w ∈ genWords R.atom G, (σ, w) ∈ T} := by
      intro m
      obtain ⟨y, hyG, hy⟩ := h.1 m
      obtain ⟨n, hy⟩ := Set.mem_iUnion.1 hy
      obtain ⟨hn, hy⟩ := Set.mem_iUnion.1 hy
      obtain ⟨w, hw, hyw⟩ := Set.mem_iUnion₂.1 hy
      exact ⟨w, ⟨y, hyG, hyw⟩, n, hn.symm, hw⟩
    have hind' : IndepOn d (treeSet d {σ | ∃ w ∈ genWords R.atom G, (σ, w) ∈ T}) := by
      intro z1 hz1 z2 hz2 hadj
      obtain ⟨M', hcr⟩ := exists_crossing_restr hadj
      obtain ⟨w1, ⟨y1, hy1G, hy1⟩, n1, hn1, hw1⟩ := hz1 M'
      obtain ⟨w2, ⟨y2, hy2G, hy2⟩, n2, hn2, hw2⟩ := hz2 M'
      have h12 := h.2
      rw [BF.holds_bigAnd] at h12
      have h12' := h12 (n1, n2)
      have hcr' : Crossing d (e n1).2.toStem (e n2).2.toStem := by
        rw [← hn1, ← hn2]
        exact hcr
      rw [if_pos hcr', BForm.holds_not, BForm.holds_and] at h12'
      exact h12' ⟨⟨y1, hy1G, Set.mem_iUnion₂.2 ⟨w1, hw1, hy1⟩⟩,
        ⟨y2, hy2G, Set.mem_iUnion₂.2 ⟨w2, hw2, hy2⟩⟩⟩
    rw [clean_of_indepOn hind']
    exact hmemS
  have hbW : b ⊩ (memF R.atom W xB).val :=
    hW (by rw [BForm.val_and]; exact forces_inf.2 ⟨hmem, hind⟩)
  have := (forces_memF_iff_B hKd hWnodes hxK b.val).2 (by rw [piB_of_mem]; exact hbW)
  exact this

/-- 「证明的准备」, first kind: below every condition of `C_l` the color `P_a(F)` of (2) over
`S[K]` has a `K`-code, provided `a` is compatible with every condition of `S[K]`. -/
theorem exists_quot_witness (h2 : CCCin (l : WithTop Th) (l : WithTop Th)) (hK : K ⊆ Dlt l)
    (hKd : DownClosed K) (F : CCode) (a : Word)
    (hfree : ∀ c : PG spec l, c.val.2.supp ⊆ K → ∃ e ≤ c, e ∈ (wordAtom a : Set (PG spec l)))
    (q : Cond) (hq : q ∈ Cs l) : ∃ q', Cle l q' q ∧ ∃ W, WProp l K F a q' W := by
  set d := F.dim with hd
  let R := repB (l := l) (K := K)
  let ψ : Stem → RO (PG spec l) := fun σ =>
    (BForm.meets (wordAtom a : Set (PG spec l))).val ⇨ (meetsF wordAtom F σ).val
  let N : Stem → RO (PB l K) := fun σ => RO.reg {b | (b.val : PG spec l) ⊩ ψ σ}
  have hN1 : ∀ (z : PG spec l) σ, piB hKd z ⊩ N σ → z ⊩ ψ σ := by
    intro z σ hz
    refine forces_of_dense fun z' hz' => ?_
    obtain ⟨b, hb, t, ht, hbt⟩ := RO.mem_reg.1 hz (piB hKd z') ((piB_isProj hKd).mono hz')
    obtain ⟨z'', hz'', hz''b⟩ := (piB_isProj hKd).lift z' b hb
    refine ⟨z'', hz'', ?_⟩
    have h1 : z'' ≤ (piB hKd z'').val :=
      (L1.projP_isProj (α := (l : WithTop Th)) (β := (l : WithTop Th)) le_rfl hKd).le_proj z''
    have h2 : (piB hKd z'').val ≤ t.val := hz''b.trans hbt
    exact (show (t.val : PG spec l) ⊩ ψ σ from ht).mono (h1.trans h2)
  have hN2 : ∀ (b : PB l K) σ, (b.val : PG spec l) ⊩ ψ σ → b ⊩ N σ := fun _ _ h => RO.subset_reg h
  have hcross : ∀ σ τ, Crossing d σ τ → ∀ b : PB l K, b ⊩ N σ → b ⊩ N τ → False := by
    intro σ τ hcr b' h1 h2
    have hz1 := hN1 b'.val _ (by rw [piB_of_mem]; exact h1)
    have hz2 := hN1 b'.val _ (by rw [piB_of_mem]; exact h2)
    obtain ⟨e', he', hea⟩ := hfree b'.val b'.prop
    have hm1 := forces_himp.1 hz1 e' he' (forces_meets_of_mem hea)
    have hm2 := forces_himp.1 hz2 e' he' (forces_meets_of_mem hea)
    exact not_forces_bot e' ((forces_inf.2 ⟨hm1, hm2⟩).of_le (meetsF_crossing_bot wordAtom F hcr).le)
  obtain ⟨p', hp', W, hWd, hWc, hWw, hWK, hWprop⟩ := exists_tree_code h2 hK hKd d N hcross q hq
  refine ⟨p', hp', W, hWd, hWc, hWw, hWK, ?_⟩
  intro c hc hcK x hxK hcF
  set b := piB hKd c with hb
  have hbc : b.val = c := piB_eq hKd hcK
  let xB : ℕ → Bits (PB l K) := fun i => (x i).bits R.atom
  have hcb : Cle l b.val.val.1 p' := hc
  have := hWprop b hcb x hxK ?_
  · rwa [hbc] at this
  refine forces_iInf.2 fun m => forces_iSup.2 fun b' hb' => ?_
  obtain ⟨b'', hb'', ρ, hρ⟩ := forces_iSup.1
    (show b' ⊩ ⨆ ρ : LevelStem d m, (tupleStemF xB d m ρ).val by
      rw [tupleStem_cover]; exact forces_top b') b' le_rfl
  refine ⟨b'', hb'', ρ, forces_inf.2 ⟨hρ, hN2 b'' _ ?_⟩⟩
  have h1 : (b''.val : PG spec l) ⊩ (tupleStemF (fun i => codeBits (x i)) d m ρ).val :=
    (forces_tupleStemF_iff_B hKd hxK d m ρ b''.val).2 (by rw [piB_of_mem]; exact hρ)
  have h2 : (b''.val : PG spec l) ≤ c := by
    have : b'' ≤ b := hb''.trans hb'
    rw [← hbc]
    exact this
  refine forces_himp.2 fun z hz hza => ?_
  have h3 := forces_himp.1 (hcF.mono h2) z hz hza
  exact memF_inf_tupleStemF_le wordAtom F _ m ρ (forces_inf.2 ⟨h3, h1.mono hz⟩)

end Wit

end Sec6

end

end OCA
