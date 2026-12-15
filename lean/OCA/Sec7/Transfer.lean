import OCA.Sec7.Inputs

/-!
# PROOF.md §7: moving statements about `S[I]` between `C_κ * S[I]`, `C_κ * S_κ` and `ℙ`

Let `I ⊆ D_{<κ}` be downward closed and let `Q = C_κ * S[I]` be the pairs of `C_κ * S_κ` whose word
is supported by `I`.  The inclusions `Q → C_κ * S_κ` and `Q → ℙ = C_θ * S_θ` are complete
embeddings (Lemma 1 and the completeness of initial segments); the reductions are
`(p, s) ↦ (p, s|I)` and `(p, s) ↦ (p|κ, s|I)`.  A statement about point codes and color codes
supported by `I` has the same Boolean value in all three (`Corr`), so it can be moved up and down.
The same argument moves such statements along an admissible permutation fixing `I`.
-/

namespace OCA

open Cardinal BF

noncomputable section

namespace Sec7

/-! ## Words -/

open Classical in
theorem restrict_str' (w : Word) (J : Set Node) (i : Dl) :
    (w.restrict J).str i = if Node.cohen i ∈ J then w.str i else [] := rfl

open Classical in
theorem restrict_fin' (w : Word) (J : Set Node) (r : Node) (n : ℕ) :
    (w.restrict J).fin r n = if r ∈ J then w.fin r n else ∅ := rfl

theorem word_ext' {w v : Word} (h1 : ∀ i, w.str i = v.str i) (h2 : ∀ r n, w.fin r n = v.fin r n) :
    w = v := by
  obtain ⟨s₁, f₁⟩ := w
  obtain ⟨s₂, f₂⟩ := v
  congr 1
  · exact funext h1
  · funext r n
    exact h2 r n

theorem str_nil_of_not_mem' {w : Word} {i : Dl} (h : Node.cohen i ∉ w.supp) : w.str i = [] := by
  by_contra h'
  exact h (Or.inl ⟨i, rfl, h'⟩)

theorem fin_empty_of_not_mem' {w : Word} {r : Node} {n : ℕ} (h : r ∉ w.supp) : w.fin r n = ∅ := by
  by_contra h'
  exact h (Or.inr ⟨n, h'⟩)

theorem w_le_restrict (w : Word) (J : Set Node) : w ≤ w.restrict J := by
  refine ⟨fun i => ?_, fun r n => ?_⟩
  · rw [restrict_str']
    split_ifs
    · exact List.prefix_refl _
    · exact List.nil_prefix
  · rw [restrict_fin']
    split_ifs
    · exact subset_rfl
    · exact Finset.empty_subset _

theorem restrict_le_of_supp' {w v : Word} {J : Set Node} (h : w ≤ v) (hv : v.supp ⊆ J) :
    w.restrict J ≤ v := by
  refine ⟨fun i => ?_, fun r n => ?_⟩
  · rw [restrict_str']
    split_ifs with hi
    · exact h.1 i
    · rw [str_nil_of_not_mem' fun h' => hi (hv h')]
  · rw [restrict_fin']
    split_ifs with hr
    · exact h.2 r n
    · rw [fin_empty_of_not_mem' fun h' => hr (hv h')]

theorem supp_restrict_sub (w : Word) (J : Set Node) : (w.restrict J).supp ⊆ J := by
  rintro n (⟨i, rfl, hi⟩ | ⟨k, hk⟩)
  · rw [restrict_str'] at hi
    split_ifs at hi with h
    · exact h
    · exact absurd rfl hi
  · rw [restrict_fin'] at hk
    split_ifs at hk with h
    · exact h
    · exact absurd rfl hk

theorem supp_sub_of_le {v w : Word} (h : v ≤ w) : w.supp ⊆ v.supp := by
  rintro n (⟨i, rfl, hi⟩ | ⟨k, hk⟩)
  · refine Or.inl ⟨i, rfl, fun h0 => hi ?_⟩
    have := h.1 i
    rw [h0] at this
    exact List.prefix_nil.1 this
  · refine Or.inr ⟨k, fun h0 => hk ?_⟩
    have := h.2 n k
    rw [h0] at this
    exact Finset.subset_empty.1 this

theorem restrict_eq_empty_of {w : Word} {J : Set Node} (h : ∀ n ∈ w.supp, n ∉ J) :
    w.restrict J = Word.empty := by
  refine word_ext' (fun i => ?_) (fun r n => ?_)
  · rw [restrict_str']
    split_ifs with hi
    · exact str_nil_of_not_mem' fun h' => h _ h' hi
    · rfl
  · rw [restrict_fin']
    split_ifs with hr
    · exact fin_empty_of_not_mem' fun h' => h _ h' hr
    · rfl

theorem exists_of_atLayer_ne {w : Word} {ρ : Th} (h : w.atLayer ρ ≠ Word.empty) :
    ∃ n ∈ w.supp, n.layer = ρ := by
  by_contra h'
  push Not at h'
  exact h (restrict_eq_empty_of fun n hn hnJ => h' n hn hnJ)

theorem empty_supp : Word.empty.supp = ∅ := by
  ext n
  constructor
  · rintro (⟨i, -, hi⟩ | ⟨k, hk⟩)
    · exact absurd rfl hi
    · exact absurd rfl hk
  · intro h
    exact h.elim

theorem empty_fin' : Word.empty.Fin := ⟨by simp [Word.empty], by simp [Word.empty]⟩

/-! ## Layers and restriction of conditions -/

theorem rank_le_rank' {ξ η : Th} : ξ.rank ≤ η.rank ↔ ξ ≤ η := by
  rw [← not_lt, ← not_lt, rank_lt_rank']

theorem succ_le_of_lt' {η γ : Th} (h : η < γ) : η.succ ≤ γ := by
  rw [← rank_le_rank', rank_succ', Order.succ_le_iff, rank_lt_rank']
  exact h

theorem Dlt_mono' {α β : WithTop Th} (h : α ≤ β) : Dlt α ⊆ Dlt β :=
  fun _ ⟨η, hη, hn⟩ => ⟨η, lt_of_lt_of_le hη h, hn⟩

theorem crestrict_restrict {p : Cond} {η κ : Th} (h : η ≤ κ) :
    (p.restrict κ).restrict η = p.restrict η := by
  funext ξ
  simp only [Cond.restrict]
  by_cases h1 : ξ < η
  · simp [h1, lt_of_lt_of_le h1 h]
  · simp [h1]

theorem crestrict_self {κ : Th} {p : Cond} (hp : p ∈ Cs κ) : p.restrict κ = p := by
  funext ξ
  simp only [Cond.restrict]
  split_ifs with h
  · rfl
  · exact (hp.2.1 ξ fun h' => h (WithTop.coe_lt_coe.1 h')).symm

theorem Cs_of_top {κ : Th} {p : Cond} (hp : p ∈ Cs ⊤) (h : ∀ ξ, ¬ ξ < κ → p ξ = LDatum.empty) :
    p ∈ Cs κ :=
  ⟨hp.1, fun η hη => h η fun h' => hη (WithTop.coe_lt_coe.2 h'),
    fun η _ => hp.2.2 η (WithTop.coe_lt_top η)⟩

theorem Cs_supp {κ : Th} {p : Cond} (hp : p ∈ Cs κ) : p.supp ⊆ Set.Iio κ := by
  intro ξ hξ
  by_contra h
  exact hξ (hp.2.1 ξ fun h' => h (WithTop.coe_lt_coe.1 h'))

theorem cle_trans {α : WithTop Th} {p q r : Cond} (h1 : Cle α p q) (h2 : Cle α q r) : Cle α p r :=
  ⟨h1.1, h2.2.1, le_trans h1.2.2 h2.2.2⟩

theorem cle_refl {α : WithTop Th} {p : Cond} (hp : p ∈ Cs α) : Cle α p p := ⟨hp, hp, le_rfl⟩

theorem cle_of_le {α β : WithTop Th} {x y : Pt α β} (h : x ≤ y) : Cle α x.val.1 y.val.1 :=
  ⟨x.mem.1, y.mem.1, h.1⟩

theorem le_of_cle {α β : WithTop Th} {x y : Pt α β} (h1 : Cle α x.val.1 y.val.1)
    (h2 : x.val.2 ≤ y.val.2) : x ≤ y := by
  obtain ⟨_, _, h⟩ := h1
  exact ⟨h, h2⟩

/-! ## Legality of words below `κ` -/

section Sok

variable {Aut : NodeEquiv → Prop} (H : Inputs Aut)

include H in
theorem Sok_top {κ : Th} {p : Cond} {s : Word} (hp : p ∈ Sok κ s) : p ∈ Sok ⊤ s := by
  obtain ⟨hf, hs, hr, hc⟩ := hp
  refine ⟨hf, hs.trans (Dlt_mono' le_top), hr, fun ρ hR _ hne => ?_⟩
  obtain ⟨n, hn, hnl⟩ := exists_of_atLayer_ne hne
  obtain ⟨η, hη, hnη⟩ := hs hn
  have hl : n.layer = η := H.mem_D_layer hnη
  exact hc ρ hR (by rw [← hnl, hl]; exact hη) hne

theorem Sok_restrict' {κ : Th} {p : Cond} {w : Word} (hw : w.supp ⊆ Dlt κ) (hp : p ∈ Sok ⊤ w) :
    p.restrict κ ∈ Sok κ w := by
  obtain ⟨hf, -, hr, hc⟩ := hp
  refine ⟨hf, hw, hr, fun ρ hR hρ hne => ?_⟩
  rw [crestrict_restrict (succ_le_of_lt' (WithTop.coe_lt_coe.1 hρ))]
  exact hc ρ hR (WithTop.coe_lt_top ρ) hne

theorem Sok_empty (α : WithTop Th) (p : Cond) : p ∈ Sok α Word.empty := by
  refine ⟨empty_fin', by rw [empty_supp]; exact Set.empty_subset _, fun r n h => absurd rfl h,
    fun ρ _ _ hne => absurd ?_ hne⟩
  exact restrict_eq_empty_of fun n hn => by rw [empty_supp] at hn; exact hn.elim

end Sok

/-! ## Boolean formulas with corresponding atoms -/

section Corr

variable {Q P : Type} [Preorder Q] [Preorder P]

/-- A map of regular open algebras commuting with complements and countable meets and joins. -/
structure RHom (L : RO Q → RO P) : Prop where
  compl : ∀ φ, L φᶜ = (L φ)ᶜ
  iInf : ∀ φ : ℕ → RO Q, L (⨅ n, φ n) = ⨅ n, L (φ n)
  iSup : ∀ φ : ℕ → RO Q, L (⨆ n, φ n) = ⨆ n, L (φ n)

/-- Two formulas of the same shape whose atoms correspond under `L`. -/
inductive Corr (L : RO Q → RO P) : BForm Q → BForm P → Prop
  | meets {A : Set Q} {B : Set P} : L (BForm.meets A).val = (BForm.meets B).val →
      Corr L (.meets A) (.meets B)
  | not {φ : BForm Q} {ψ : BForm P} : Corr L φ ψ → Corr L (.not φ) (.not ψ)
  | iInf {φ : ℕ → BForm Q} {ψ : ℕ → BForm P} : (∀ n, Corr L (φ n) (ψ n)) →
      Corr L (.iInf φ) (.iInf ψ)
  | iSup {φ : ℕ → BForm Q} {ψ : ℕ → BForm P} : (∀ n, Corr L (φ n) (ψ n)) →
      Corr L (.iSup φ) (.iSup ψ)

variable {L : RO Q → RO P}

theorem Corr.val_eq (hL : RHom L) {φ : BForm Q} {ψ : BForm P} (h : Corr L φ ψ) :
    L φ.val = ψ.val := by
  induction h with
  | meets h => exact h
  | not _ ih => rw [BForm.val_not, BForm.val_not, hL.compl, ih]
  | iInf _ ih =>
    rw [BForm.val_iInf, BForm.val_iInf, hL.iInf]
    exact iInf_congr ih
  | iSup _ ih =>
    rw [BForm.val_iSup, BForm.val_iSup, hL.iSup]
    exact iSup_congr ih

theorem Corr.and' {φ ψ : BForm Q} {φ' ψ' : BForm P} (h1 : Corr L φ φ') (h2 : Corr L ψ ψ') :
    Corr L (BF.and φ ψ) (BF.and φ' ψ') := by
  unfold BF.and
  refine Corr.iInf fun n => ?_
  split_ifs
  · exact h1
  · exact h2

theorem Corr.or' {φ ψ : BForm Q} {φ' ψ' : BForm P} (h1 : Corr L φ φ') (h2 : Corr L ψ ψ') :
    Corr L (BF.or φ ψ) (BF.or φ' ψ') := by
  unfold BF.or
  refine Corr.iSup fun n => ?_
  split_ifs
  · exact h1
  · exact h2

variable (h0 : L (BForm.meets (∅ : Set Q)).val = (BForm.meets (∅ : Set P)).val)
include h0

theorem Corr.bot' : Corr L (BF.bot : BForm Q) (BF.bot : BForm P) := Corr.meets h0

theorem Corr.top' : Corr L (BF.top : BForm Q) (BF.top : BForm P) := Corr.not (Corr.meets h0)

theorem Corr.ofProp' (h : Prop) : Corr L (BF.ofProp h : BForm Q) (BF.ofProp h : BForm P) := by
  unfold BF.ofProp
  split_ifs
  · exact Corr.top' h0
  · exact Corr.bot' h0

theorem Corr.bigAnd' {ι : Type} [Countable ι] {f : ι → BForm Q} {g : ι → BForm P}
    (h : ∀ i, Corr L (f i) (g i)) : Corr L (BF.bigAnd f) (BF.bigAnd g) := by
  unfold BF.bigAnd
  refine Corr.iInf fun n => ?_
  split
  · next i hi => exact h i
  · next hi => exact Corr.top' h0

theorem Corr.bigOr' {ι : Type} [Countable ι] {f : ι → BForm Q} {g : ι → BForm P}
    (h : ∀ i, Corr L (f i) (g i)) : Corr L (BF.bigOr f) (BF.bigOr g) := by
  unfold BF.bigOr
  refine Corr.iSup fun n => ?_
  split
  · next i hi => exact h i
  · next hi => exact Corr.bot' h0

omit h0 in
theorem Corr.bitF' {x : Bits Q} {x' : Bits P} {n : ℕ}
    (hx : ∀ b, L (BForm.meets (x n b)).val = (BForm.meets (x' n b)).val) (v : Fin 3) :
    Corr L (bitF x n v) (bitF x' n v) := by
  unfold bitF
  split_ifs
  · exact Corr.meets (hx false)
  · exact Corr.and' (Corr.not (Corr.meets (hx false))) (Corr.meets (hx true))
  · exact Corr.and' (Corr.not (Corr.meets (hx false))) (Corr.not (Corr.meets (hx true)))

theorem Corr.tupleStemF' {x : ℕ → Bits Q} {x' : ℕ → Bits P}
    (hx : ∀ i n b, L (BForm.meets (x i n b)).val = (BForm.meets (x' i n b)).val)
    (d : Finset ℕ) (m : ℕ) (ρ : LevelStem d m) :
    Corr L (tupleStemF x d m ρ) (tupleStemF x' d m ρ) :=
  Corr.bigAnd' h0 fun _ => Corr.bitF' (hx _ _) _

theorem Corr.indepOf' {d : Finset ℕ} {M : Stem → BForm Q} {M' : Stem → BForm P}
    (h : ∀ σ, Corr L (M σ) (M' σ)) : Corr L (indepOf d M) (indepOf d M') := by
  unfold indepOf
  refine Corr.bigAnd' h0 fun στ => ?_
  split_ifs
  · exact Corr.not (Corr.and' (h _) (h _))
  · exact Corr.top' h0

end Corr

/-! ### Codes -/

section Codes

variable {Q P : Type} [Preorder Q] [Preorder P] {L : RO Q → RO P}

/-- The atoms of a family of words correspond. -/
def AtomCorr (L : RO Q → RO P) (a : Word → Set Q) (a' : Word → Set P) (S : Set Word) : Prop :=
  ∀ T ⊆ S, L (BForm.meets (⋃ w ∈ T, a w)).val = (BForm.meets (⋃ w ∈ T, a' w)).val

variable {a : Word → Set Q} {a' : Word → Set P}

theorem AtomCorr.mono {S T : Set Word} (h : AtomCorr L a a' S) (hT : T ⊆ S) : AtomCorr L a a' T :=
  fun U hU => h U (hU.trans hT)

theorem AtomCorr.empty {S : Set Word} (h : AtomCorr L a a' S) :
    L (BForm.meets (∅ : Set Q)).val = (BForm.meets (∅ : Set P)).val := by
  have := h ∅ (Set.empty_subset _)
  simpa using this

theorem corr_bits {y : PCode} (h : AtomCorr L a a' y.words) (n : ℕ) (b : Bool) :
    L (BForm.meets (y.bits a n b)).val = (BForm.meets (y.bits a' n b)).val :=
  h _ fun w hw => ⟨n, b, hw⟩

theorem corr_rawTreeMeetsF {d : Finset ℕ} {T : Set (Stem × Word)}
    (h : AtomCorr L a a' {w | ∃ σ, (σ, w) ∈ T}) (σ : Stem) :
    Corr L (rawTreeMeetsF a d T σ) (rawTreeMeetsF a' d T σ) := by
  have h0 := h.empty
  unfold rawTreeMeetsF
  refine Corr.bigAnd' h0 fun m => Corr.bigOr' h0 fun ρ => Corr.and' (Corr.ofProp' h0 _)
    (Corr.bigAnd' h0 fun k => Corr.meets ?_)
  exact h _ fun w hw => ⟨_, hw⟩

theorem corr_meetsF : ∀ {F : CCode}, AtomCorr L a a' F.words → ∀ σ : Stem,
    Corr L (meetsF a F σ) (meetsF a' F σ)
  | .tree d T, h, σ => by
    have h0 := h.empty
    simp only [meetsF]
    exact Corr.and' (corr_rawTreeMeetsF h σ) (Corr.indepOf' h0 fun σ₁ => corr_rawTreeMeetsF h σ₁)
  | .dop F e σ' τ', h, σ => by
    have h0 := h.empty
    have hF : AtomCorr L a a' (ColorCode.words F) := h
    have IH := corr_meetsF hF
    simp only [meetsF]
    refine Corr.and' (Corr.bigAnd' h0 fun m => Corr.bigOr' h0 fun ρ => Corr.and'
      (Corr.ofProp' h0 _) (Corr.and' (IH _) (IH _))) (Corr.indepOf' h0 fun σ₁ =>
        Corr.bigAnd' h0 fun m => Corr.bigOr' h0 fun ρ => Corr.and' (Corr.ofProp' h0 _)
          (Corr.and' (IH _) (IH _)))
  | .sec F e y, h, σ => by
    have h0 := h.empty
    have hF : AtomCorr L a a' (ColorCode.words F) := h.mono fun w hw => Or.inl hw
    have hy : ∀ i, AtomCorr L a a' (y i).words := fun i =>
      h.mono fun w hw => Or.inr (Set.mem_iUnion.2 ⟨i, hw⟩)
    have IH := corr_meetsF hF
    have hx : ∀ i n b, L (BForm.meets ((y i).bits a n b)).val =
        (BForm.meets ((y i).bits a' n b)).val := fun i n b => corr_bits (hy i) n b
    simp only [meetsF]
    refine Corr.and' (Corr.bigAnd' h0 fun m => Corr.bigOr' h0 fun ρ => Corr.and'
      (Corr.tupleStemF' h0 hx _ _ _) (IH _)) (Corr.indepOf' h0 fun σ₁ =>
        Corr.bigAnd' h0 fun m => Corr.bigOr' h0 fun ρ => Corr.and'
          (Corr.tupleStemF' h0 hx _ _ _) (IH _))

theorem corr_memF {F : CCode} {y : PCode} (h : AtomCorr L a a' (F.words ∪ y.words)) :
    Corr L (memF a F (fun _ => y.bits a)) (memF a' F (fun _ => y.bits a')) := by
  have h0 := h.empty
  have hF : AtomCorr L a a' F.words := h.mono fun w hw => Or.inl hw
  have hy : AtomCorr L a a' y.words := h.mono fun w hw => Or.inr hw
  unfold memF
  exact Corr.bigAnd' h0 fun m => Corr.bigOr' h0 fun ρ =>
    Corr.and' (Corr.tupleStemF' h0 (fun _ n b => corr_bits hy n b) _ _ _) (corr_meetsF hF _)

/-- The value of `⋀_j y ∉ E_j` is carried along by `L`. -/
theorem corr_avoid (hL : RHom L) {E : ℕ → CCode} {y : PCode}
    (h : ∀ j, AtomCorr L a a' ((E j).words ∪ y.words)) :
    L (⨅ j, (memF a (E j) (fun _ => y.bits a)).valᶜ) =
      ⨅ j, (memF a' (E j) (fun _ => y.bits a')).valᶜ := by
  rw [hL.iInf]
  refine iInf_congr fun j => ?_
  rw [hL.compl, (corr_memF (h j)).val_eq hL]

end Codes

/-! ## Complete embeddings -/

section Emb

variable {Q P : Type} [Preorder Q] [Preorder P] {e : Q → P}

theorem rhom_lift (h : CompleteEmb e) : RHom h.lift :=
  ⟨h.lift_compl, fun φ => h.lift_iInf φ, fun φ => h.lift_iSup φ⟩

theorem lift_meets (h : CompleteEmb e) (A : Set Q) :
    h.lift (BForm.meets A).val = (BForm.meets (e '' A)).val := by
  rw [BForm.val_meets, BForm.val_meets, h.lift_iSup]
  simp only [h.lift_iSup, h.lift_ι]
  rw [iSup_image]

theorem meets_val_eq_of {A B : Set P} (hAB : A ⊆ B) (hBA : ∀ b ∈ B, ∃ a ∈ A, b ≤ a) :
    (BForm.meets A).val = (BForm.meets B).val := by
  rw [BForm.val_meets, BForm.val_meets]
  refine le_antisymm (biSup_mono hAB) (iSup₂_le fun b hb => ?_)
  obtain ⟨a, ha, hba⟩ := hBA b hb
  exact (ι_mono hba).trans (le_iSup₂ (f := fun a (_ : a ∈ A) => ι a) a ha)

theorem atomCorr_lift (h : CompleteEmb e) {a : Word → Set Q} {a' : Word → Set P} {S : Set Word}
    (h1 : ∀ w ∈ S, ∀ q ∈ a w, e q ∈ a' w) (h2 : ∀ w ∈ S, ∀ b ∈ a' w, ∃ q ∈ a w, b ≤ e q) :
    AtomCorr h.lift a a' S := by
  intro T hT
  rw [lift_meets]
  apply meets_val_eq_of
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨w, hw, hq⟩ := Set.mem_iUnion₂.1 hq
    exact Set.mem_iUnion₂.2 ⟨w, hw, h1 w (hT hw) q hq⟩
  · intro b hb
    obtain ⟨w, hw, hb⟩ := Set.mem_iUnion₂.1 hb
    obtain ⟨q, hq, hbq⟩ := h2 w (hT hw) b hb
    exact ⟨e q, ⟨q, Set.mem_iUnion₂.2 ⟨w, hw, hq⟩, rfl⟩, hbq⟩

theorem cemb_of_iso (f : Q ≃o P) : CompleteEmb f where
  mono _ _ h := f.monotone h
  incompat a b hab hc := hab (by
    obtain ⟨z, h1, h2⟩ := hc
    exact ⟨f.symm z, by simpa using f.symm.monotone h1, by simpa using f.symm.monotone h2⟩)
  reduction p := ⟨f.symm p, fun q hq => ⟨f q, le_rfl, by simpa using f.monotone hq⟩⟩

end Emb

/-! ## `C_κ * S[I]` -/

/-- `C_κ * S[I]`. -/
abbrev QI (κ : Th) (I : Set Node) : Type := {x : PG spec κ // x.val.2.supp ⊆ I}

/-- `[w ∈ Ġ]` in `C_κ * S[I]`. -/
def wordAtomQ {κ : Th} {I : Set Node} (w : Word) : Set (QI κ I) := {q | q.val.val.2 ≤ w}

section QI

variable {Aut : NodeEquiv → Prop} (H : Inputs Aut) {κ : Th} {I : Set Node} (hI : I ⊆ Dlt κ)
  (hId : DownClosed I)

/-- The reduction of a pair of `C_κ * S_κ`. -/
def red1 (x : PG spec κ) : QI κ I :=
  ⟨⟨(x.val.1, x.val.2.restrict I), x.mem.1, H.lemma1_restrict hI hId x.mem.1 x.mem.2⟩,
    supp_restrict_sub _ _⟩

/-- The reduction of a pair of `ℙ`. -/
def red2 (c : PP) : QI κ I :=
  ⟨⟨(c.val.1.restrict κ, c.val.2.restrict I), H.restrict_mem c.mem.1,
    Sok_restrict' ((supp_restrict_sub _ _).trans hI)
      (H.lemma1_restrict (hI.trans (Dlt_mono' le_top)) hId c.mem.1 c.mem.2)⟩,
    supp_restrict_sub _ _⟩

/-- `C_κ * S[I] → C_κ * S_κ`. -/
def emb1 (q : QI κ I) : PG spec κ := q.val

/-- `C_κ * S[I] → ℙ`. -/
def emb2 (q : QI κ I) : PP := ⟨q.val.val, H.Cs_top q.val.mem.1, Sok_top H q.val.mem.2⟩

include H hI hId

theorem le_red1 (x : PG spec κ) : x ≤ emb1 (red1 H hI hId x) :=
  ⟨le_rfl, w_le_restrict _ _⟩

theorem le_red2 (c : PP) : c ≤ emb2 H (red2 H hI hId c) := by
  obtain ⟨_, _, h⟩ := H.le_restrict (κ := κ) c.mem.1
  exact ⟨h, w_le_restrict _ _⟩

theorem cemb1 : CompleteEmb (emb1 (κ := κ) (I := I)) where
  mono _ _ h := h
  incompat a b hab hc := by
    apply hab
    obtain ⟨z, hza, hzb⟩ := hc
    exact ⟨red1 H hI hId z, ⟨hza.1, restrict_le_of_supp' hza.2 a.prop⟩,
      ⟨hzb.1, restrict_le_of_supp' hzb.2 b.prop⟩⟩
  reduction x := by
    refine ⟨red1 H hI hId x, fun q hq => ?_⟩
    have hcle : Cle κ q.val.val.1 x.val.1 := ⟨q.val.mem.1, x.mem.1, hq.1⟩
    obtain ⟨hm, hle1, hle2⟩ := H.lemma1_reduction hI hId q.val.mem.1
      (H.Sok_mono hcle x.mem.2) q.val.mem.2 q.prop hq.2
    refine ⟨⟨(q.val.val.1, q.val.val.2.merge x.val.2), q.val.mem.1, hm⟩, ⟨le_rfl, hle1⟩,
      ⟨hq.1, hle2⟩⟩

theorem cemb2 : CompleteEmb (emb2 H (κ := κ) (I := I)) where
  mono a b h := by
    obtain ⟨_, _, h'⟩ := H.Cle_top (⟨a.val.mem.1, b.val.mem.1, h.1⟩ : Cle κ a.val.val.1 b.val.val.1)
    exact ⟨h', h.2⟩
  incompat a b hab hc := by
    apply hab
    obtain ⟨z, hza, hzb⟩ := hc
    have key : ∀ c : QI κ I, z ≤ emb2 H c → red2 H hI hId z ≤ c := by
      intro c hzc
      have h1 := H.restrict_mono (κ := κ) (cle_of_le hzc)
      have h2 : (c.val.val.1).restrict κ = c.val.val.1 := crestrict_self c.val.mem.1
      obtain ⟨_, _, h3⟩ := h1
      refine ⟨?_, restrict_le_of_supp' hzc.2 c.prop⟩
      have h4 : Cle κ (z.val.1.restrict κ) c.val.val.1 := by
        rw [← h2]
        exact ⟨_, _, h3⟩
      exact h4.2.2
    exact ⟨red2 H hI hId z, key a hza, key b hzb⟩
  reduction c := by
    refine ⟨red2 H hI hId c, fun q hq => ?_⟩
    have hcle : Cle κ q.val.val.1 (c.val.1.restrict κ) :=
      ⟨q.val.mem.1, (red2 H hI hId c).val.mem.1, hq.1⟩
    obtain ⟨hsp1, hsp2⟩ := H.splice c.mem.1 hcle
    have hw : q.val.val.1.splice c.val.1 κ ∈ Sok ⊤ c.val.2 := H.Sok_mono hsp2 c.mem.2
    have hv : q.val.val.1.splice c.val.1 κ ∈ Sok ⊤ q.val.val.2 :=
      H.Sok_mono hsp1 (Sok_top H q.val.mem.2)
    obtain ⟨hm, hle1, hle2⟩ := H.lemma1_reduction (hI.trans (Dlt_mono' le_top)) hId hsp2.1 hw hv
      q.prop hq.2
    exact ⟨⟨(q.val.val.1.splice c.val.1 κ, q.val.val.2.merge c.val.2), hsp2.1, hm⟩,
      ⟨hsp1.2.2, hle1⟩, ⟨hsp2.2.2, hle2⟩⟩

theorem atomCorr2 {S : Set Word} (hS : ∀ w ∈ S, w.supp ⊆ I) :
    AtomCorr (cemb2 H hI hId).lift wordAtomQ (wordAtom (H := spec) (cv := cliqueVal spec)
      (α := ⊤) (β := ⊤)) S :=
  atomCorr_lift _ (fun _ _ _ hq => hq) fun w hw b hb =>
    ⟨red2 H hI hId b, restrict_le_of_supp' hb (hS w hw), le_red2 H hI hId b⟩

theorem atomCorr1 {S : Set Word} (hS : ∀ w ∈ S, w.supp ⊆ I) :
    AtomCorr (cemb1 H hI hId).lift wordAtomQ (wordAtom (H := spec) (cv := cliqueVal spec)
      (α := κ) (β := κ)) S :=
  atomCorr_lift _ (fun _ _ _ hq => hq) fun w hw b hb =>
    ⟨red1 H hI hId b, restrict_le_of_supp' hb (hS w hw), le_red1 H hI hId b⟩

/-- Moving `⋀_j y ∉ E_j` down from `ℙ` to `C_κ * S[I]` inside `C_κ * S_κ`: a condition of `ℙ`
forcing it has a strengthening of its reduction in `C_κ * S[I]` forcing it in `C_κ * S_κ`. -/
theorem transfer_down {y : PCode} {E : ℕ → CCode} (hy : ∀ w ∈ y.words, w.supp ⊆ I)
    (hE : ∀ j, ∀ w ∈ (E j).words, w.supp ⊆ I) (c : PP) (hc : c ⊩ avoidP y E) :
    ∃ q : QI κ I, q ≤ red2 H hI hId c ∧
      emb1 q ⊩ ⨅ j, (memF wordAtom (E j) (fun _ => codeBits y)).valᶜ := by
  have hS : ∀ j, ∀ w ∈ (E j).words ∪ y.words, w.supp ⊆ I := fun j w hw =>
    hw.elim (hE j w) (hy w)
  set φQ : RO (QI κ I) := ⨅ j, (memF wordAtomQ (E j) (fun _ => y.bits wordAtomQ)).valᶜ
  have hL2 : (cemb2 H hI hId).lift φQ = avoidP y E :=
    corr_avoid (rhom_lift _) fun j => atomCorr2 H hI hId (hS j)
  have hL1 : (cemb1 H hI hId).lift φQ =
      ⨅ j, (memF (P := PG spec κ) wordAtom (E j) (fun _ => codeBits y)).valᶜ :=
    corr_avoid (rhom_lift _) fun j => atomCorr1 H hI hId (hS j)
  by_cases hex : ∃ q ≤ red2 H hI hId c, q ⊩ φQ
  · obtain ⟨q, hq, hqφ⟩ := hex
    refine ⟨q, hq, ?_⟩
    have := (cemb1 H hI hId).forces_lift_iff.2 hqφ
    rw [hL1] at this
    exact this
  · push Not at hex
    have h1 : red2 H hI hId c ⊩ φQᶜ := forces_compl.2 hex
    have h2 := (cemb2 H hI hId).forces_lift_iff.2 h1
    rw [(cemb2 H hI hId).lift_compl, hL2] at h2
    exact absurd hc (forces_compl.1 (h2.mono (le_red2 H hI hId c)) c le_rfl)

end QI

/-! ## Moving statements along an admissible permutation -/

section Perm

variable {Aut : NodeEquiv → Prop} (H : Inputs Aut)

include H in
/-- An admissible permutation fixing the words of `y` and of the `E_j` preserves the forcing of
`⋀_j y ∉ E_j` in `C_κ * S_κ`. -/
theorem forces_avoid_map {π : NodeEquiv} (hπ : Aut π) {κ : Th} {y : PCode} {E : ℕ → CCode}
    (hfix : ∀ j, ∀ w ∈ (E j).words ∪ y.words, w.map π = w) :
    ∃ f : PG spec κ ≃o PG spec κ, (∀ x, (f x).val = (x.val.1.map π, x.val.2.map π)) ∧
      ∀ x : PG spec κ, x ⊩ ⨅ j, (memF wordAtom (E j) (fun _ => codeBits y)).valᶜ →
        f x ⊩ ⨅ j, (memF wordAtom (E j) (fun _ => codeBits y)).valᶜ := by
  obtain ⟨f, hf⟩ := H.aut_PG hπ κ
  refine ⟨f, hf, fun x hx => ?_⟩
  have hc := cemb_of_iso f
  have hA : ∀ j, AtomCorr hc.lift (wordAtom (H := spec) (cv := cliqueVal spec) (α := κ) (β := κ))
      (wordAtom (H := spec) (cv := cliqueVal spec) (α := κ) (β := κ)) ((E j).words ∪ y.words) := by
    intro j
    refine atomCorr_lift hc (fun w hw q hq => ?_) fun w hw b hb => ⟨f.symm b, ?_, ?_⟩
    · show (f q).val.2 ≤ w
      rw [hf, ← hfix j w hw]
      exact Word.map_le_map_of_le π hq
    · show (f.symm b).val.2 ≤ w
      have hb' : (f (f.symm b)).val.2 = b.val.2 := by rw [OrderIso.apply_symm_apply]
      rw [hf] at hb'
      have : (f.symm b).val.2 = b.val.2.map π.symm := by
        rw [← hb', Word.map_symm_map]
      rw [this]
      have hw' : w.map π.symm = w := by
        conv_rhs => rw [← Word.map_symm_map π w, hfix j w hw]
      rw [← hw']
      exact Word.map_le_map_of_le π.symm hb
    · simp
  have key : hc.lift (⨅ j, (memF wordAtom (E j) (fun _ => codeBits y)).valᶜ) =
      ⨅ j, (memF (P := PG spec κ) wordAtom (E j) (fun _ => codeBits y)).valᶜ :=
    corr_avoid (rhom_lift hc) hA
  have := hc.forces_lift_iff.2 hx
  rwa [key] at this

end Perm

end Sec7

end

end OCA
