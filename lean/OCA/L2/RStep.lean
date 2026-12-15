import OCA.L2.Steps
import OCA.L2.Tree
import OCA.L2.TwoStepInst
import OCA.Layers.R

/-!
# Lemma 2: the `R` layers

For `γ` a `T` layer, `ρ = γ + 1` and `ρ + 1 ≤ α`: if `S_γ` is ccc in `V[H_α]` then so is `S_{ρ+1}`.
(PROOF.md 引理 2 的证明第二段.)
-/

namespace OCA

noncomputable section

open Classical

set_option linter.unusedSectionVars false

namespace L2

section Transfer

variable {α : WithTop Th} {γ : Th}

theorem zero_lt_of_isT (hγ : γ.IsT) : Th.zero < γ :=
  lt_of_le_of_ne (Th.zero_le γ) (Ne.symm (Th.ne_zero_of_isT hγ))

theorem pred_succ' (hγ : γ.IsT) : Th.pred γ.succ = γ := Th.pred_succ hγ

/-- The clique statement at `ρ = γ+1` in `C_{ρ+1} * S_ρ` is pulled back from `C_{ρ+1} * S_γ`. -/
theorem clqF_cut (hγ : γ.IsT) (w : Word) :
    (clqF γ.succ w : RO (Pt γ.succ.succ γ.succ)) =
      pull (isProj_cutW (α := (γ.succ.succ : WithTop Th)) (β := (γ.succ : WithTop Th))
        (Th.coe_le_coe.2 (Th.lt_succ _).le) (zero_lt_of_isT hγ)
        (Th.coe_le_coe.2 (Th.lt_succ γ).le)) (clqF γ.succ w) := by
  have hR : γ.succ.IsR := Th.isR_succ hγ
  have hp := pred_succ' hγ
  refine (pull_clqF _ γ.succ (fun r ξ => ?_) (fun t ξ => ?_) (fun t ξ => ?_) w).symm
  · exact pre_cutW_inAAtom (Th.coe_le_coe.2 (Th.lt_succ _).le) (zero_lt_of_isT hγ) _ hR
      (Th.coe_lt_coe.2 (Th.lt_succ _)) r ξ
  · rw [hp]
    exact pre_cutW_filledAtom (Th.coe_le_coe.2 (Th.lt_succ _).le) (zero_lt_of_isT hγ) _ hγ
      (Th.coe_lt_coe.2 ((Th.lt_succ γ).trans (Th.lt_succ _))) t ξ
  · rw [hp]
    exact preBits_cutW_slotBits _ hγ (Th.coe_lt_coe.2 ((Th.lt_succ γ).trans (Th.lt_succ _)))
      le_rfl t ξ

/-- The clique statement in `C_α * S_γ` is pulled back from `C_{ρ+1} * S_γ`. -/
theorem clqF_res (hγ : γ.IsT) (hα : (γ.succ.succ : WithTop Th) ≤ α) (w : Word) :
    (clqF γ.succ w : RO (Pt α γ)) =
      pull (isProj_resC (α := α) (β := (γ : WithTop Th)) (α' := γ.succ.succ) hα
        (Th.coe_le_coe.2 ((Th.lt_succ γ).trans (Th.lt_succ _)).le)) (clqF γ.succ w) := by
  have hR : γ.succ.IsR := Th.isR_succ hγ
  have hp := pred_succ' hγ
  refine (pull_clqF _ γ.succ (fun r ξ => ?_) (fun t ξ => ?_) (fun t ξ => ?_) w).symm
  · exact pre_resC_inAAtom _ _ hR (Th.lt_succ _) r ξ
  · rw [hp]
    exact pre_resC_filledAtom _ _ hγ ((Th.lt_succ γ).trans (Th.lt_succ _)) t ξ
  · rw [hp]
    exact preBits_resC_slotBits _ _ hγ ((Th.lt_succ γ).trans (Th.lt_succ _)) t ξ

/-- The clique statement of a word at `ρ` from its legality: a pair of `C_α * S_γ` whose word is
below the part of `a` below `γ` and whose condition forces `a` legal forces the clique statement of
`a`. -/
theorem forces_clqF_of_legal (hγ : γ.IsT) (hα : (γ.succ.succ : WithTop Th) ≤ α) {a : Word}
    {z : Pt α γ} (hz : z.val.2 ≤ a.below γ)
    (hleg : fstC z ⊩ legalRO α (γ.succ.succ : WithTop Th) a) : z ⊩ clqF γ.succ a := by
  have hγα : (γ : WithTop Th) ≤ α :=
    (Th.coe_le_coe.2 ((Th.lt_succ γ).trans (Th.lt_succ _)).le).trans hα
  refine forces_of_dense fun z' hz' => ?_
  obtain ⟨p, hp, hpa⟩ := legalRO_exists hα (hleg.mono (fstC_mono hz'))
  refine ⟨Pt.withC hγα z' p hp, Pt.withC_le hγα z' p hp, ?_⟩
  rw [clqF_res hγ hα, forces_pull]
  by_cases hne : a.atLayer γ.succ = Word.empty
  · rw [clqF_of_empty]
    · exact forces_top _
    · intro r n hr
      have := congrArg (fun v : Word => v.fin r n) hne
      simp only [W.atLayer_fin, if_pos hr] at this
      exact this
  obtain ⟨-, -, -, hcl⟩ := (Sok_iff hα p.mem).1 hpa
  have hmem : (p.val.restrict γ.succ.succ, a.below γ.succ) ∈
      PSet spec (cliqueVal spec) γ.succ.succ γ.succ :=
    (mem_cliqueVal (Th.isR_succ hγ)).1 (((Sok_def).1 hpa).2.2.2 γ.succ (Th.isR_succ hγ)
      (Th.coe_lt_coe.2 (Th.lt_succ _)) hne) |>.1
  have h1 := hcl γ.succ (Th.isR_succ hγ) (Th.coe_lt_coe.2 (Th.lt_succ _)) hne hmem
  rw [cliqueRO_eq_clqF, clqF_cut hγ, forces_pull] at h1
  refine h1.mono (Pt.le_iff.2 ⟨CLe.refl (restrict_mem_Cset p.mem hα), ?_⟩)
  show z'.val.2 ≤ (a.below γ.succ).below γ
  rw [W.below_below a (Th.lt_succ γ).le]
  exact (Pt.le_iff.1 hz').2.trans hz

theorem Pt.eq_of_val {α β : WithTop Th} {x y : Pt α β} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  simp only at h
  subst h
  rfl

theorem forces_congr_val {α β : WithTop Th} {x y : Pt α β} (h : x.val = y.val) {φ : RO (Pt α β)} :
    x ⊩ φ ↔ y ⊩ φ := by
  rw [Pt.eq_of_val h]

/-- Gluing two legal words of `S_{ρ+1}` above a pair of `C_α * S_γ` whose word is below both parts
below `γ`, when the pair forces the clique statement of the union of their sets at `ρ`. -/
theorem legal_glue_R (hγ : γ.IsT) (hα : (γ.succ.succ : WithTop Th) ≤ α) {a a' : Word}
    {z : Pt α γ} (ha : z.val.1 ∈ Sok γ.succ.succ a) (ha' : z.val.1 ∈ Sok γ.succ.succ a')
    (hcl : z ⊩ clqF γ.succ (glue z.val.2 a a' γ)) :
    z.val.1 ∈ Sok γ.succ.succ (glue z.val.2 a a' γ) := by
  have hγα : (γ : WithTop Th) ≤ α :=
    (Th.coe_le_coe.2 ((Th.lt_succ γ).trans (Th.lt_succ _)).le).trans hα
  have hγβ : (γ : WithTop Th) ≤ (γ.succ.succ : WithTop Th) :=
    Th.coe_le_coe.2 ((Th.lt_succ γ).trans (Th.lt_succ _)).le
  have hz2 : z.val.1 ∈ Sok γ z.val.2 := z.mem.2
  have hzb : z.val.2.below γ = z.val.2 := W.below_eq_self le_rfl (Sok.supp hz2)
  obtain ⟨-, -, -, hcl2⟩ := (Sok_iff hγα z.mem.1).1 hz2
  refine (Sok_iff hα z.mem.1).2 ⟨glue_Fin (Sok.Fin hz2) (Sok.Fin ha) (Sok.Fin ha') γ,
    (glue_supp γ).trans (Set.union_subset (Set.union_subset
      ((Sok.supp hz2).trans (Dlt_mono hγβ)) (Sok.supp ha)) (Sok.supp ha')),
    glue_onR (Sok.onR hz2) (Sok.onR ha) (Sok.onR ha') γ, fun ρ' hR hρ' hne h => ?_⟩
  have hρ'le : ρ' ≤ γ.succ := Th.lt_succ_iff.1 (Th.coe_lt_coe.1 hρ')
  rcases lt_or_eq_of_le hρ'le with hlt | heq
  · -- below `γ`
    have hlt' : ρ' < γ := lt_of_le_of_ne (Th.lt_succ_iff.1 hlt) fun h' =>
      Th.not_isR_of_isT hγ (h' ▸ hR)
    have hfin : ∀ r n, r.layer = ρ' → (glue z.val.2 a a' γ).fin r n = z.val.2.fin r n :=
      fun r n hr => glue_fin_lt (hr ▸ hlt') n
    have hne' : z.val.2.atLayer ρ' ≠ Word.empty := by
      obtain ⟨r, n, hr, hrn⟩ := (W.atLayer_ne_empty (Th.ne_zero_of_isR hR)).1 hne
      exact (W.atLayer_ne_empty (Th.ne_zero_of_isR hR)).2 ⟨r, n, hr, by rwa [← hfin r n hr]⟩
    have hb : (glue z.val.2 a a' γ).below ρ' = z.val.2.below ρ' := glue_below hlt'.le
    have hmem : (z.val.1.restrict ρ'.succ, z.val.2.below ρ') ∈
        PSet spec (cliqueVal spec) ρ'.succ ρ' := by rw [← hb]; exact h
    have := hcl2 ρ' hR (Th.coe_lt_coe.2 hlt') hne' hmem
    rw [cliqueRO_congr hfin]
    exact (forces_congr_val (show (z.val.1.restrict ρ'.succ, (glue z.val.2 a a' γ).below ρ') =
      (z.val.1.restrict ρ'.succ, z.val.2.below ρ') by rw [hb])).2 this
  · -- the `R` layer `γ+1`
    subst heq
    have h1 : resC hα hγβ z ⊩ clqF γ.succ (glue z.val.2 a a' γ) := by
      have := hcl
      rwa [clqF_res hγ hα, forces_pull] at this
    rw [cliqueRO_eq_clqF, clqF_cut hγ, forces_pull]
    refine (forces_congr_val ?_).2 h1
    show (z.val.1.restrict γ.succ.succ, ((glue z.val.2 a a' γ).below γ.succ).below γ) =
      (z.val.1.restrict γ.succ.succ, z.val.2)
    rw [W.below_below _ (Th.lt_succ γ).le, glue_below le_rfl, hzb]

end Transfer

/-! ## Combinatorial data of the words at the `R` layer -/

section Comb

/-- The factors `(r, n)` at the layer `ρ` used by a word. -/
def fsupp (ρ : Th) (w : Word) : Finset (Node × ℕ) :=
  if h : w.Fin then h.2.toFinset.filter (fun f => f.1.layer = ρ) else ∅

theorem mem_fsupp {ρ : Th} {w : Word} (h : w.Fin) {f : Node × ℕ} :
    f ∈ fsupp ρ w ↔ w.fin f.1 f.2 ≠ ∅ ∧ f.1.layer = ρ := by
  rw [fsupp, dif_pos h, Finset.mem_filter, Set.Finite.mem_toFinset]
  rfl

/-- The slots of a factor. -/
def fslots (w : Word) (f : Node × ℕ) : Finset (Node × Om1) :=
  (w.fin f.1 f.2).image (fun ζ => (f.1.par, ζ))

theorem mem_fslots {w : Word} {f : Node × ℕ} {s : Node × Om1} :
    s ∈ fslots w f ↔ s.1 = f.1.par ∧ s.2 ∈ w.fin f.1 f.2 := by
  rw [fslots, Finset.mem_image]
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    exact ⟨rfl, hζ⟩
  · rintro ⟨h1, h2⟩
    exact ⟨s.2, h2, by rw [← h1]⟩

/-- The slots of the factors of `R₀`. -/
def slots (R₀ : Finset (Node × ℕ)) (w : Word) : Finset (Node × Om1) := R₀.biUnion (fslots w)

theorem mem_slots {R₀ : Finset (Node × ℕ)} {w : Word} {s : Node × Om1} :
    s ∈ slots R₀ w ↔ ∃ f ∈ R₀, s ∈ fslots w f := by
  rw [slots, Finset.mem_biUnion]

/-- The residual slots, listed. -/
def resL (R₀ : Finset (Node × ℕ)) (S₀ : Finset (Node × Om1)) (w : Word) : List (Node × Om1) :=
  (slots R₀ w \ S₀).toList

theorem mem_resL {R₀ : Finset (Node × ℕ)} {S₀ : Finset (Node × Om1)} {w : Word}
    {s : Node × Om1} : s ∈ resL R₀ S₀ w ↔ s ∈ slots R₀ w ∧ s ∉ S₀ := by
  rw [resL, Finset.mem_toList, Finset.mem_sdiff]

theorem nodup_resL (R₀ : Finset (Node × ℕ)) (S₀ : Finset (Node × Om1)) (w : Word) :
    (resL R₀ S₀ w).Nodup := Finset.nodup_toList _

/-- The pattern: which residual positions and which root slots occur in which factor of `R₀`. -/
def patt (R₀ : Finset (Node × ℕ)) (S₀ : Finset (Node × Om1)) (w : Word) :
    List (List Bool) × List (List Bool) :=
  ((resL R₀ S₀ w).map (fun s => R₀.toList.map (fun f => decide (s ∈ fslots w f))),
    S₀.toList.map (fun s => R₀.toList.map (fun f => decide (s ∈ fslots w f))))

theorem iff_of_map_decide {β' : Type} {L : List β'} {P Q : β' → Prop}
    (h : L.map (fun f => decide (P f)) = L.map (fun f => decide (Q f))) {f : β'} (hf : f ∈ L) :
    P f ↔ Q f := by
  have := List.map_inj_left.1 h f hf
  simpa using this

variable {R₀ : Finset (Node × ℕ)} {S₀ : Finset (Node × Om1)}

theorem patt_length {w w' : Word} (h : patt R₀ S₀ w = patt R₀ S₀ w') :
    (resL R₀ S₀ w).length = (resL R₀ S₀ w').length := by
  have := congrArg (fun x => x.1.length) h
  simpa [patt] using this

theorem patt_res {w w' : Word} (h : patt R₀ S₀ w = patt R₀ S₀ w') {i : ℕ}
    (hi : i < (resL R₀ S₀ w).length) (hi' : i < (resL R₀ S₀ w').length) {f : Node × ℕ}
    (hf : f ∈ R₀) : (resL R₀ S₀ w)[i] ∈ fslots w f ↔ (resL R₀ S₀ w')[i] ∈ fslots w' f := by
  have h1 := congrArg (fun x => x.1[i]?) h
  simp only [patt, List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hi', Option.map_some, Option.some.injEq] at h1
  have h2 := List.map_inj_left.1 h1 f (Finset.mem_toList.2 hf)
  simpa using h2

theorem patt_root {w w' : Word} (h : patt R₀ S₀ w = patt R₀ S₀ w') {s : Node × Om1}
    (hs : s ∈ S₀) {f : Node × ℕ} (hf : f ∈ R₀) : s ∈ fslots w f ↔ s ∈ fslots w' f := by
  have h1 := congrArg (fun x => x.2) h
  simp only [patt] at h1
  have h2 := List.map_inj_left.1 h1 s (Finset.mem_toList.2 hs)
  have h3 := List.map_inj_left.1 h2 f (Finset.mem_toList.2 hf)
  simpa using h3

/-- The parent of a residual position does not depend on the word with a given pattern. -/
theorem patt_par {w w' : Word} (h : patt R₀ S₀ w = patt R₀ S₀ w') {i : ℕ}
    (hi : i < (resL R₀ S₀ w).length) (hi' : i < (resL R₀ S₀ w').length) :
    ((resL R₀ S₀ w)[i]).1 = ((resL R₀ S₀ w')[i]).1 := by
  obtain ⟨f, hf, hs⟩ := mem_slots.1 (mem_resL.1 (List.getElem_mem hi)).1
  have hs' := (patt_res h hi hi' hf).1 hs
  rw [(mem_fslots.1 hs).1, (mem_fslots.1 hs').1]

end Comb

/-! ## Forcing helpers -/

section Helpers

variable {P : Type} [Preorder P]

/-- Finitely many choices made at once. -/
theorem forces_iSup_pi {I : Type} [Finite I] {ι' : Type} [Nonempty ι']
    (φ : I → ι' → RO P) {z : P} (h : ∀ i, z ⊩ ⨆ c, φ i c) :
    z ⊩ ⨆ c : I → ι', ⨅ i, φ i (c i) := by
  classical
  haveI := Fintype.ofFinite I
  suffices H : ∀ S : Finset I, z ⊩ ⨆ c : I → ι', ⨅ i ∈ S, φ i (c i) by
    have := H Finset.univ
    refine this.of_le (iSup_mono fun c => le_iInf fun i => iInf₂_le i (Finset.mem_univ i))
  intro S
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨c₀⟩ := (inferInstance : Nonempty ι')
    refine forces_iSup_of (fun _ => c₀) ?_
    exact forces_iInf.2 fun i => forces_iInf.2 fun hi => absurd hi (by simp)
  | @insert a S ha ih =>
    refine forces_of_dense fun z' hz' => ?_
    obtain ⟨z1, hz1, c, hc⟩ := (ih.mono hz').iSup_elim
    obtain ⟨z2, hz2, c', hc'⟩ := ((h a).mono (hz1.trans hz')).iSup_elim
    refine ⟨z2, hz2.trans hz1, forces_iSup_of (Function.update c a c') ?_⟩
    refine forces_iInf.2 fun i => forces_iInf.2 fun hi => ?_
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [Function.update_self]
      exact hc'
    · have hia : i ≠ a := fun h' => ha (h' ▸ hi)
      rw [Function.update_of_ne hia]
      exact (forces_iInf.1 (forces_iInf.1 hc i) hi).mono hz2

/-- Pigeonhole: an uncountable set covered by countably many pieces has an uncountable piece. -/
theorem exists_uncountable_piece {X Q : Type} [Nonempty X] [Countable Q] [Nonempty Q]
    (B : Q → SName X P) {A : SName X P} {z : P} (hz : z ⊩ SName.uncountable A)
    (hcov : ∀ x, ∀ z' ≤ z, z' ⊩ A x → z' ⊩ ⨆ q, B q x) :
    ∃ z' ≤ z, ∃ q, z' ⊩ SName.uncountable (B q) := by
  by_contra hne
  push_neg at hne
  obtain ⟨e, he⟩ := exists_surjective_nat Q
  have hall : z ⊩ ⨅ n, SName.countable (B (e n)) :=
    forces_iInf.2 fun n => forces_of_not_exists_compl fun ⟨z', hz', hc⟩ => hne z' hz' (e n) hc
  have hcov' : z ⊩ ⨅ x, A x ⇨ ⨆ n, B (e n) x := by
    refine forces_iInf.2 fun x => forces_himp.2 fun z' hz' hA => ?_
    have h1 := hcov x z' hz' hA
    refine forces_of_dense fun z1 hz1 => ?_
    obtain ⟨z2, hz2, q, hq⟩ := (h1.mono hz1).iSup_elim
    obtain ⟨n, rfl⟩ := he q
    exact ⟨z2, hz2, forces_iSup_of n hq⟩
  exact ((forces_inf.2 ⟨hall, hcov'⟩).of_le (SName.countable_iUnion (A := A) _)).not_compl hz

theorem val_bit01_le_adjF (x y : Bits P) (n : ℕ) :
    (bitF x n 0).val ⊓ (bitF y n 1).val ≤ (adjF x y).val := by
  rw [← BForm.val_and]
  refine BForm.val_le_of_holds fun G _ _ _ hG => ?_
  rw [BForm.holds_and, holds_bitF, holds_bitF] at hG
  rw [holds_adjF]
  exact ⟨n, Or.inl hG⟩

theorem val_bit10_le_adjF (x y : Bits P) (n : ℕ) :
    (bitF x n 1).val ⊓ (bitF y n 0).val ≤ (adjF x y).val := by
  rw [← BForm.val_and]
  refine BForm.val_le_of_holds fun G _ _ _ hG => ?_
  rw [BForm.holds_and, holds_bitF, holds_bitF] at hG
  rw [holds_adjF]
  exact ⟨n, Or.inr hG⟩

theorem val_adjF_comm (x y : Bits P) : (adjF x y).val = (adjF y x).val :=
  BForm.val_eq_of_holds fun G _ _ _ => by
    rw [holds_adjF, holds_adjF]
    constructor
    · rintro ⟨n, h | h⟩
      · exact ⟨n, Or.inr ⟨h.2, h.1⟩⟩
      · exact ⟨n, Or.inl ⟨h.2, h.1⟩⟩
    · rintro ⟨n, h | h⟩
      · exact ⟨n, Or.inr ⟨h.2, h.1⟩⟩
      · exact ⟨n, Or.inl ⟨h.2, h.1⟩⟩

/-- The value of a bit as `0` (for `false`) or `1` (for `true`). -/
def bv (o : Bool) : Fin 3 := if o then 1 else 0

theorem val_adjF_le (x y : Bits P) :
    (adjF x y).val ≤ ⨆ no : ℕ × Bool, (bitF x no.1 (bv no.2)).val ⊓ (bitF y no.1 (bv !no.2)).val := by
  simp only [adjF, BForm.val_iSup, BF.val_or, BF.val_and]
  refine iSup_le fun n => sup_le ?_ ?_
  · exact le_iSup_of_le (n, false) le_rfl
  · exact le_iSup_of_le (n, true) le_rfl

open Cardinal in
theorem Om1.countable_Iio' (i : Om1) : (Set.Iio i).Countable := by
  have hmk : #Om1 = ℵ₁ := by
    show #((aleph 1).ord.ToType) = _
    rw [mk_toType, card_ord]
  rw [← le_aleph0_iff_set_countable, ← lt_aleph_one_iff]
  have h := mk_Iio_lt i (by rw [hmk]; exact (Ordinal.type_toType _).symm)
  rwa [hmk] at h

end Helpers

/-! ## Interfaces (two-step facts: oca-names; `T`-layer side items: oca-layers) -/

namespace I

/-- (oca-names, TwoStep) `S_γ` ccc in `V[H_α]`: a countable set in `V[H_α][G_γ]` has countably many
possible members in `V[H_α]`. -/
theorem cover {α : WithTop Th} {γ : Th} (hγα : (γ : WithTop Th) ≤ α) (h : CCCin α γ) {X : Type}
    [Nonempty X] (B : SName X (Pt α γ)) (q : C α) (hq : embC α γ q ⊩ SName.countable B) :
    q ⊩ SName.countable (fun x => projC α γ (B x)) := by
  letI := wordTop
  have h1 := (pairRep (α := α) (β := γ) hγα).countable_proj (countablyClosed_C α) (iccc_of h) B q
    (fun z hz _ => hq.mono (le_embC.2 (Cle.of_le hz)))
  simp only [proj_eq hγα] at h1
  exact h1

/-- (oca-names, TwoStep) `S_γ` ccc in `V[H_α]` and `C_α` countably closed: countably many values of
`C_α * S_γ` are, below some `(q', ∅)`, given by countable ground sets of `S_γ` words. -/
theorem codes {α : WithTop Th} {γ : Th} (hγα : (γ : WithTop Th) ≤ α) (h : CCCin α γ)
    (φ : ℕ → RO (Pt α γ)) (q : C α) :
    ∃ q' ≤ q, ∃ W : ℕ → Set Word, (∀ n, (W n).Countable ∧ ∀ w ∈ W n, w.Fin ∧ w.supp ⊆ Dlt γ) ∧
      ∀ n, embC α γ q' ⊩ (φ n ⇨ (BForm.meets (⋃ w ∈ W n, wordAtom w : Set (Pt α γ))).val) ⊓
        ((BForm.meets (⋃ w ∈ W n, wordAtom w : Set (Pt α γ))).val ⇨ φ n) := by
  letI := wordTop
  obtain ⟨p', hp', U, hU, hφ⟩ := (pairRep (α := α) (β := γ) hγα).exists_decide_code
    (countablyClosed_C α) (iccc_of h) φ q ⊤
  refine ⟨p', hp', U, fun n => ⟨(hU n).1, fun w hw => ?_⟩, fun n => ?_⟩
  · obtain ⟨r, -, hr⟩ := legalRO_exists hγα ((hU n).2 w hw).1
    exact ⟨Sok.Fin hr, Sok.supp hr⟩
  · exact hφ n (embC α γ p') le_rfl le_top

/-- (oca-layers: `Layers.T.side_item`) PROOF.md §2.3, first corollary: a side item for the parent list `par` on `d` and
the color code `F` bounds the slots: from some height on, every tuple of pairwise distinct filled
slots avoids `F`. -/
theorem side_item {γ : Th} (hγ : γ.IsT) {α : WithTop Th} (hα : (γ : WithTop Th) < α)
    (d : Finset ℕ) (hd : d.Nonempty) (par : ℕ → Node) (hpar : ∀ i ∈ d, par i ∈ D γ) (F : CCode)
    (hF : F.dim = d ∧ F.Ctbl ∧ (∀ w ∈ F.words, w.Fin) ∧ F.nodes ⊆ Dlt γ) (p : C α) :
    ∃ p' ≤ p, ∃ τ : Om1, ∀ ζ : ℕ → Om1, (∀ i ∈ d, τ ≤ ζ i) →
      (∀ i ∈ d, ∀ j ∈ d, i ≠ j → (par i, ζ i) ≠ (par j, ζ j)) →
      ∀ x : Pt α γ, Cle α x.val.1 p'.val →
        x ⊩ (⨅ i ∈ d, (BForm.meets (filledAtom γ (par i) (ζ i) : Set (Pt α γ))).val) ⇨
          (memF wordAtom F (fun i => slotBits γ (par i) (ζ i))).valᶜ :=
  Layers.T.side_item hγ hα d hd par hpar F hF p

end I

/-! ## Reading the clique formula -/

section ClqRead

variable {α β : WithTop Th}

theorem clqF_mem {ρ : Th} {w : Word} {z : Pt α β} (h : z ⊩ clqF ρ w) {r : Node} {n : ℕ}
    (hr : r.layer = ρ) {ξ : Om1} (hξ : ξ ∈ w.fin r n) :
    z ⊩ (BForm.meets (inAAtom ρ r ξ : Set (Pt α β))).val ⊓
      (BForm.meets (filledAtom ρ.pred r.par ξ : Set (Pt α β))).val :=
  forces_iInf.1 (forces_iInf.1 (forces_inf.1 (forces_iInf.1 (forces_iInf.1
    (forces_iInf.1 h r) n) hr)).1 ξ) hξ

theorem clqF_adj {ρ : Th} {w : Word} {z : Pt α β} (h : z ⊩ clqF ρ w) {r : Node} {n : ℕ}
    (hr : r.layer = ρ) {ξ ξ' : Om1} (hξ : ξ ∈ w.fin r n) (hξ' : ξ' ∈ w.fin r n) (hne : ξ ≠ ξ') :
    z ⊩ (adjF (slotBits ρ.pred r.par ξ : Bits (Pt α β)) (slotBits ρ.pred r.par ξ')).val :=
  forces_iInf.1 (forces_iInf.1 (forces_iInf.1 (forces_iInf.1 (forces_iInf.1
    (forces_inf.1 (forces_iInf.1 (forces_iInf.1 (forces_iInf.1 h r) n) hr)).2 ξ) hξ) ξ') hξ') hne

theorem clqF_intro {ρ : Th} {w : Word} {z : Pt α β}
    (h1 : ∀ r n, r.layer = ρ → ∀ ξ ∈ w.fin r n,
      z ⊩ (BForm.meets (inAAtom ρ r ξ : Set (Pt α β))).val ⊓
        (BForm.meets (filledAtom ρ.pred r.par ξ : Set (Pt α β))).val)
    (h2 : ∀ r n, r.layer = ρ → ∀ ξ ∈ w.fin r n, ∀ ξ' ∈ w.fin r n, ξ ≠ ξ' →
      z ⊩ (adjF (slotBits ρ.pred r.par ξ : Bits (Pt α β)) (slotBits ρ.pred r.par ξ')).val) :
    z ⊩ clqF ρ w :=
  forces_iInf.2 fun r => forces_iInf.2 fun n => forces_iInf.2 fun hr => forces_inf.2
    ⟨forces_iInf.2 fun ξ => forces_iInf.2 fun hξ => h1 r n hr ξ hξ,
      forces_iInf.2 fun ξ => forces_iInf.2 fun hξ => forces_iInf.2 fun ξ' =>
        forces_iInf.2 fun hξ' => forces_iInf.2 fun hne => h2 r n hr ξ hξ ξ' hξ' hne⟩

end ClqRead

theorem tupleStemF_congr {P : Type} [Preorder P] {x y : ℕ → Bits P} {d : Finset ℕ}
    (h : ∀ i ∈ d, x i = y i) (m : ℕ) (ρ : LevelStem d m) :
    tupleStemF x d m ρ = tupleStemF y d m ρ := by
  unfold tupleStemF
  congr 1
  funext ik
  rw [h ik.1 ik.1.2]

theorem memF_congr {P : Type} [Preorder P] {W : Type} (atom : W → Set P) (F : ColorCode W)
    {x y : ℕ → Bits P} (h : ∀ i ∈ F.dim, x i = y i) : memF atom F x = memF atom F y := by
  unfold memF
  congr 1
  funext m
  congr 1
  funext ρ
  rw [tupleStemF_congr h]

/-! ## The words of the antichain as objects of `C_α * S_γ` -/

/-- The sets at the layer `γ+1` of two words, joined. -/
def unionK (x x' : Word) : Word := ⟨fun _ => [], fun r n => x.fin r n ∪ x'.fin r n⟩

/-- The tuple of the points in the residual slots of a word. -/
def tupOf {α : WithTop Th} (γ : Th) (R₀ : Finset (Node × ℕ)) (S₀ : Finset (Node × Om1))
    (x : Word) : ℕ → Bits (Pt α γ) := fun i =>
  if h : i < (resL R₀ S₀ x).length then
    slotBits γ ((resL R₀ S₀ x)[i]).1 ((resL R₀ S₀ x)[i]).2
  else fun _ _ => ∅

theorem tupOf_eq {α : WithTop Th} {γ : Th} {R₀ : Finset (Node × ℕ)} {S₀ : Finset (Node × Om1)}
    {x : Word} {i : ℕ} (h : i < (resL R₀ S₀ x).length) :
    (tupOf γ R₀ S₀ x i : Bits (Pt α γ)) =
      slotBits γ ((resL R₀ S₀ x)[i]).1 ((resL R₀ S₀ x)[i]).2 := dif_pos h

/-- The crossing coordinates chosen for the pairs of positions in `I`. -/
def boxOf {α : WithTop Th} (γ : Th) (R₀ : Finset (Node × ℕ)) (S₀ : Finset (Node × Om1)) {k : ℕ}
    (I : Set (Fin k × Fin k)) (c : I → ℕ × Bool) (x : Word) : RO (Pt α γ) :=
  ⨅ ij : I, (bitF (tupOf γ R₀ S₀ x ij.1.1.1) (c ij).1 (bv (c ij).2)).val ⊓
    (bitF (tupOf γ R₀ S₀ x ij.1.2.1) (c ij).1 (bv !(c ij).2)).val

set_option maxHeartbeats 1000000 in
theorem CCCin_R {α : WithTop Th} {γ : Th} (hγ : γ.IsT) (hα : (γ.succ.succ : WithTop Th) ≤ α)
    (ih : CCCin α γ) : CCCin α γ.succ.succ := by
  have hγβ : (γ : WithTop Th) ≤ (γ.succ.succ : WithTop Th) :=
    Th.coe_le_coe.2 ((Th.lt_succ γ).trans (Th.lt_succ _)).le
  have hγα : (γ : WithTop Th) ≤ α := hγβ.trans hα
  have hγlt : (γ : WithTop Th) < α :=
    lt_of_lt_of_le (Th.coe_lt_coe.2 ((Th.lt_succ γ).trans (Th.lt_succ _))) hα
  have h0 : Th.zero < γ := zero_lt_of_isT hγ
  have hp : Th.pred γ.succ = γ := pred_succ' hγ
  refine CCCin_of fun q A hsub hanti hunc => ?_
  /- Δ-system on the factors at `γ+1` -/
  obtain ⟨q1, hq1, R₀, h⟩ := (hunc.of_le (delta_system_name_gen (fsupp γ.succ) A)).iSup_elim
  obtain ⟨q1', hq1', A₁, h⟩ := h.iSup_elim
  obtain ⟨h, hΔ₁⟩ := forces_inf.1 h
  obtain ⟨hA₁A, hA₁unc⟩ := forces_inf.1 h
  /- Δ-system on the slots of the factors of the root -/
  obtain ⟨q2, hq2, S₀, h⟩ := (hA₁unc.of_le (delta_system_name_gen (slots R₀) A₁)).iSup_elim
  obtain ⟨q2', hq2', A₂, h⟩ := h.iSup_elim
  obtain ⟨h, hΔ₂⟩ := forces_inf.1 h
  obtain ⟨hA₂A₁, hA₂unc⟩ := forces_inf.1 h
  /- the pattern -/
  obtain ⟨q3, hq3, π, hA₃unc⟩ :=
    (hA₂unc.of_le (SName.uncountable_fiber (patt R₀ S₀) A₂)).iSup_elim
  set A₃ : SName Word (C α) := fun x => A₂ x ⊓ SName.check {x | patt R₀ S₀ x = π} x with hA₃
  have hq3_1 : q3 ≤ q1' := hq3.trans (hq2'.trans hq2)
  have hq3_0 : q3 ≤ q := hq3_1.trans (hq1'.trans hq1)
  have mem3 : ∀ x, ∀ r ≤ q3, r ⊩ A₃ x →
      r ⊩ A x ∧ r ⊩ A₁ x ∧ r ⊩ A₂ x ∧ patt R₀ S₀ x = π ∧ x.Fin := by
    intro x r hr hx
    obtain ⟨h2, hc⟩ := forces_inf.1 hx
    have h1 := SName.forces_subset.1 hA₂A₁ x r (hr.trans hq3) h2
    have hA := SName.forces_subset.1 hA₁A x r (hr.trans hq3_1) h1
    obtain ⟨r', -, hl⟩ :=
      legalRO_exists hα (forces_legal_of_subset (hsub.mono (hr.trans hq3_0)) hA)
    exact ⟨hA, h1, h2, SName.forces_check.1 hc, Sok.Fin hl⟩
  have pair3 : ∀ x x', x ≠ x' → ∀ r ≤ q3, r ⊩ A₃ x → r ⊩ A₃ x' →
      fsupp γ.succ x ∩ fsupp γ.succ x' = R₀ ∧ slots R₀ x ∩ slots R₀ x' = S₀ := by
    intro x x' hxx' r hr hx hx'
    obtain ⟨-, h1, h2, -⟩ := mem3 x r hr hx
    obtain ⟨-, h1', h2', -⟩ := mem3 x' r hr hx'
    exact ⟨forces_deltaVal.1 hΔ₁ x x' hxx' r (hr.trans hq3_1) h1 h1',
      forces_deltaVal.1 hΔ₂ x x' hxx' r (hr.trans hq3) h2 h2'⟩
  /- a reference member -/
  obtain ⟨r0, hr0, x₀, h⟩ := (hA₃unc.of_le (SName.uncountable_le_pair A₃)).iSup_elim
  obtain ⟨r0', hr0', x₀', h⟩ := h.iSup_elim
  obtain ⟨r0'', hr0'', hx₀x₀', h⟩ := h.iSup_elim
  have hr0q : r0'' ≤ q3 := hr0''.trans (hr0'.trans hr0)
  obtain ⟨hA₀, -, -, hπ₀, hfin₀⟩ := mem3 x₀ r0'' hr0q (forces_inf.1 h).1
  have hR₀sub : ∀ f ∈ R₀, f ∈ fsupp γ.succ x₀ := fun f hf => by
    have := (pair3 x₀ x₀' hx₀x₀' r0'' hr0q (forces_inf.1 h).1 (forces_inf.1 h).2).1
    rw [← this] at hf
    exact (Finset.mem_inter.1 hf).1
  have hR₀layer : ∀ f ∈ R₀, f.1.layer = γ.succ := fun f hf =>
    ((mem_fsupp hfin₀).1 (hR₀sub f hf)).2
  obtain ⟨r1, -, hl₀⟩ :=
    legalRO_exists hα (forces_legal_of_subset (hsub.mono (hr0q.trans hq3_0)) hA₀)
  have hfacD : ∀ f ∈ R₀, f.1.par ∈ D γ := by
    intro f hf
    obtain ⟨hne, hl⟩ := (mem_fsupp hfin₀).1 (hR₀sub f hf)
    have hD := mem_Dlt_iff.1 (Sok.supp hl₀ (Or.inr ⟨f.2, hne⟩))
    rw [hl] at hD
    obtain ⟨j, i, k', heq, hpar⟩ := (mem_spec_nodes_succ hγ).1 hD.2
    rw [heq]
    exact hpar
  set k := (resL R₀ S₀ x₀).length with hk
  /- passing to `C_α * S_γ` -/
  set A' : SName Word (Pt α γ) := fun x => pull (isProj_fstC hγα) (A₃ x) ⊓
    (BForm.meets (wordAtom (x.below γ) : Set (Pt α γ))).val with hA'
  have hA'C : ∀ x (z : Pt α γ), z ⊩ A' x → fstC z ⊩ A₃ x := fun x z h => (forces_inf.1 h).1
  have hA'W : ∀ x (z : Pt α γ), z ⊩ A' x → ∀ z' ≤ z, ∃ z'' ≤ z', z''.val.2 ≤ x.below γ := by
    intro x z h z' hz'
    have h2 := (forces_inf.1 h).2
    rw [BForm.val_meets] at h2
    obtain ⟨z'', hz'', a, ha, hza⟩ := forces_iSup_ι.1 h2 z' hz'
    exact ⟨z'', hz'', (Pt.le_iff.1 hza).2.trans ha⟩
  have hzq : ∀ z : Pt α γ, z ≤ embC α γ q3 → fstC z ≤ q3 := fun z hz => Cle.le (le_embC.1 hz)
  obtain ⟨z3, hz3, hz3unc⟩ : ∃ z ≤ embC α γ q3, z ⊩ SName.uncountable A' := by
    by_contra hne
    push_neg at hne
    have hc : embC α γ q3 ⊩ SName.countable A' :=
      forces_of_not_exists_compl fun ⟨z, hz, hzc⟩ => hne z hz hzc
    have hsub3 : q3 ⊩ SName.subset A₃ (fun x => projC α γ (A' x)) := by
      refine SName.forces_subset.2 fun x r hr hx => forces_reg.2 fun q' hq' => ?_
      obtain ⟨hA, -⟩ := mem3 x q' (hq'.trans hr) (hx.mono hq')
      obtain ⟨r', hr', hl⟩ := legalRO_exists hα
        (forces_legal_of_subset (hsub.mono ((hq'.trans hr).trans hq3_0)) hA)
      refine ⟨r', hr', r', ⟨x.below γ, Sok_below hl hγβ, ?_⟩, le_rfl⟩
      refine forces_inf.2 ⟨hx.mono (hr'.trans hq'), ?_⟩
      rw [BForm.val_meets]
      exact forces_iSup_ι.2 fun z hz => ⟨z, le_rfl, z, (Pt.le_iff.1 hz).2, le_rfl⟩
    exact ((forces_inf.2 ⟨hsub3, I.cover hγα ih A' q3 hc⟩).of_le
      SName.countable_mono).not_compl hA₃unc
  /- the clique statement of a member -/
  have hcl : ∀ x (z : Pt α γ), z ≤ embC α γ q3 → z ⊩ A' x → z ⊩ clqF γ.succ x := by
    intro x z hz hx
    refine forces_of_dense fun z' hz' => ?_
    obtain ⟨z'', hz'', hw⟩ := hA'W x z hx z' hz'
    refine ⟨z'', hz'', forces_clqF_of_legal hγ hα hw ?_⟩
    have hzq'' : fstC z'' ≤ q3 := hzq z'' ((hz''.trans hz').trans hz)
    obtain ⟨hA, -⟩ := mem3 x (fstC z'') hzq'' (hA'C x z'' (hx.mono (hz''.trans hz')))
    exact forces_legal_of_subset (hsub.mono (hzq''.trans hq3_0)) hA
  /- two members whose sets at `γ+1` together form a clique are compatible -/
  have hmerge : ∀ x x', x ≠ x' → ∀ z : Pt α γ, z ≤ embC α γ q3 → z ⊩ A' x → z ⊩ A' x' →
      z ⊩ clqF γ.succ (unionK x x') → False := by
    intro x x' hxx' z hz hx hx' hc
    obtain ⟨z1, hz1, hw1⟩ := hA'W x z hx z le_rfl
    obtain ⟨z2, hz2, hw2⟩ := hA'W x' z hx' z1 hz1
    have hw1' : z2.val.2 ≤ x.below γ := (Pt.le_iff.1 hz2).2.trans hw1
    have hzq2 : fstC z2 ≤ q3 := hzq z2 ((hz2.trans hz1).trans hz)
    obtain ⟨hA, -⟩ := mem3 x (fstC z2) hzq2 (hA'C x z2 (hx.mono (hz2.trans hz1)))
    obtain ⟨hA', -⟩ := mem3 x' (fstC z2) hzq2 (hA'C x' z2 (hx'.mono (hz2.trans hz1)))
    obtain ⟨p1, hp1, hl1⟩ :=
      legalRO_exists hα (forces_legal_of_subset (hsub.mono (hzq2.trans hq3_0)) hA)
    obtain ⟨p2, hp2, hl2⟩ := legalRO_exists hα
      (forces_legal_of_subset (hsub.mono ((hp1.trans hzq2).trans hq3_0)) (hA'.mono hp1))
    have hz3'z : Pt.withC hγα z2 p2 (hp2.trans hp1) ≤ z :=
      (Pt.withC_le hγα z2 p2 _).trans (hz2.trans hz1)
    have hcl3 : Pt.withC hγα z2 p2 (hp2.trans hp1) ⊩
        clqF γ.succ (glue z2.val.2 x x' γ) := by
      rw [clqF_congr (w' := unionK x x') fun r n hr =>
        glue_fin_ge (by rw [hr]; exact not_lt.2 (Th.lt_succ γ).le) n]
      exact hc.mono hz3'z
    have hlg := legal_glue_R hγ hα (z := Pt.withC hγα z2 p2 (hp2.trans hp1))
      (Sok_mono hα (Cle.of_le hp2) hl1) hl2 hcl3
    exact not_compat_of_anti (hanti.mono ((hp2.trans hp1).trans (hzq2.trans hq3_0))) hxx'
      (hA.mono (hp2.trans hp1)) (hA'.mono (hp2.trans hp1)) (glue_le_left h0 hw1')
      (glue_le_right h0 hw2) hlg
  /- the lengths and parents of residual positions -/
  have hlen : ∀ x, patt R₀ S₀ x = π → (resL R₀ S₀ x).length = k := fun x hx =>
    patt_length (hx.trans hπ₀.symm)
  /- crossing coordinates for the pairs of residual positions in a common factor -/
  set I₀ : Set (Fin k × Fin k) := {ij | ij.1 ≠ ij.2 ∧ ∃ f ∈ R₀,
    (resL R₀ S₀ x₀)[ij.1.1]'ij.1.2 ∈ fslots x₀ f ∧
      (resL R₀ S₀ x₀)[ij.2.1]'ij.2.2 ∈ fslots x₀ f} with hI₀
  have hcov5 : ∀ x, ∀ z' ≤ z3, z' ⊩ A' x →
      z' ⊩ ⨆ c : I₀ → ℕ × Bool, A' x ⊓ boxOf γ R₀ S₀ I₀ c x := by
    intro x z' hz' hx
    have hπx := (mem3 x (fstC z') (hzq z' (hz'.trans hz3)) (hA'C x z' hx)).2.2.2.1
    have hcl' := hcl x z' (hz'.trans hz3) hx
    have hpair : ∀ ij : I₀, z' ⊩ ⨆ no : ℕ × Bool,
        (bitF (tupOf γ R₀ S₀ x ij.1.1.1 : Bits (Pt α γ)) no.1 (bv no.2)).val ⊓
          (bitF (tupOf γ R₀ S₀ x ij.1.2.1 : Bits (Pt α γ)) no.1 (bv !no.2)).val := by
      rintro ⟨⟨i, j⟩, hij, f, hf, hi, hj⟩
      have hi' : i.1 < (resL R₀ S₀ x).length := by rw [hlen x hπx]; exact i.2
      have hj' : j.1 < (resL R₀ S₀ x).length := by rw [hlen x hπx]; exact j.2
      have hix := (patt_res (hπx.trans hπ₀.symm) hi' i.2 hf).2 hi
      have hjx := (patt_res (hπx.trans hπ₀.symm) hj' j.2 hf).2 hj
      obtain ⟨hpi, hξi⟩ := mem_fslots.1 hix
      obtain ⟨hpj, hξj⟩ := mem_fslots.1 hjx
      have hne : ((resL R₀ S₀ x)[i.1]).2 ≠ ((resL R₀ S₀ x)[j.1]).2 := fun h' => hij
        (Fin.ext ((List.Nodup.getElem_inj_iff (nodup_resL R₀ S₀ x)).1
          (Prod.ext (hpi.trans hpj.symm) h')))
      have hadj := clqF_adj hcl' (hR₀layer f hf) hξi hξj hne
      rw [hp] at hadj
      show z' ⊩ ⨆ no : ℕ × Bool, (bitF (tupOf γ R₀ S₀ x i.1 : Bits (Pt α γ)) no.1 (bv no.2)).val ⊓
          (bitF (tupOf γ R₀ S₀ x j.1 : Bits (Pt α γ)) no.1 (bv !no.2)).val
      rw [tupOf_eq hi', tupOf_eq hj', hpi, hpj]
      exact hadj.of_le (val_adjF_le _ _)
    have hall := forces_iSup_pi _ hpair
    refine forces_of_dense fun z1 hz1 => ?_
    obtain ⟨z2, hz2, c, hc⟩ := (hall.mono hz1).iSup_elim
    exact ⟨z2, hz2, forces_iSup_of c (forces_inf.2 ⟨hx.mono (hz2.trans hz1), hc⟩)⟩
  obtain ⟨z5, hz5, c, hz5unc⟩ := exists_uncountable_piece
    (fun c x => A' x ⊓ boxOf γ R₀ S₀ I₀ c x) hz3unc hcov5
  set A₅ : SName Word (Pt α γ) := fun x => A' x ⊓ boxOf γ R₀ S₀ I₀ c x with hA₅
  /- independence of the residual tuples -/
  have hind : ∀ x x', x ≠ x' → ∀ z : Pt α γ, z ≤ z5 → z ⊩ A₅ x → z ⊩ A₅ x' →
      (∀ i < k, z ⊩ (adjF (tupOf γ R₀ S₀ x i : Bits (Pt α γ)) (tupOf γ R₀ S₀ x' i)).val) →
      False := by
    intro x x' hxx' z hz hx hx' hadj
    have hz3' : z ≤ embC α γ q3 := hz.trans (hz5.trans hz3)
    have hxA := (forces_inf.1 hx).1
    have hx'A := (forces_inf.1 hx').1
    have hbx := (forces_inf.1 hx).2
    have hbx' := (forces_inf.1 hx').2
    obtain ⟨-, -, -, hπx, hfx⟩ := mem3 x (fstC z) (hzq z hz3') (hA'C x z hxA)
    obtain ⟨-, -, -, hπx', hfx'⟩ := mem3 x' (fstC z) (hzq z hz3') (hA'C x' z hx'A)
    obtain ⟨hfs, -⟩ := pair3 x x' hxx' (fstC z) (hzq z hz3') (hA'C x z hxA) (hA'C x' z hx'A)
    have hclx := hcl x z hz3' hxA
    have hclx' := hcl x' z hz3' hx'A
    have caseA : ∀ (r : Node) (n : ℕ), r.layer = γ.succ → ∀ ξ ξ', ξ ∈ x.fin r n →
        ξ ∉ x'.fin r n → ξ' ∈ x'.fin r n → ξ' ∉ x.fin r n →
        z ⊩ (adjF (slotBits γ r.par ξ : Bits (Pt α γ)) (slotBits γ r.par ξ')).val := by
      intro r n hr ξ ξ' hξ hξn hξ' hξ'n
      have hf : (r, n) ∈ R₀ := by
        rw [← hfs]
        exact Finset.mem_inter.2 ⟨(mem_fsupp hfx).2 ⟨Finset.ne_empty_of_mem hξ, hr⟩,
          (mem_fsupp hfx').2 ⟨Finset.ne_empty_of_mem hξ', hr⟩⟩
      have hs : (r.par, ξ) ∈ fslots x (r, n) := mem_fslots.2 ⟨rfl, hξ⟩
      have hs' : (r.par, ξ') ∈ fslots x' (r, n) := mem_fslots.2 ⟨rfl, hξ'⟩
      have hsS : (r.par, ξ) ∉ S₀ := fun hS =>
        hξn (mem_fslots.1 ((patt_root (hπx.trans hπx'.symm) hS hf).1 hs)).2
      have hs'S : (r.par, ξ') ∉ S₀ := fun hS =>
        hξ'n (mem_fslots.1 ((patt_root (hπx.trans hπx'.symm) hS hf).2 hs')).2
      obtain ⟨i, hi, hiq⟩ := List.mem_iff_getElem.1 (mem_resL.2 ⟨mem_slots.2 ⟨_, hf, hs⟩, hsS⟩)
      obtain ⟨j, hj, hjq⟩ := List.mem_iff_getElem.1 (mem_resL.2 ⟨mem_slots.2 ⟨_, hf, hs'⟩, hs'S⟩)
      have hlx := hlen x hπx
      have hlx' := hlen x' hπx'
      have ht1 : (tupOf γ R₀ S₀ x i : Bits (Pt α γ)) = slotBits γ r.par ξ := by
        rw [tupOf_eq hi, hiq]
      have ht2 : (tupOf γ R₀ S₀ x' j : Bits (Pt α γ)) = slotBits γ r.par ξ' := by
        rw [tupOf_eq hj, hjq]
      by_cases hij : i = j
      · subst hij
        rw [← ht1, ← ht2]
        exact hadj i (hlx ▸ hi)
      · have hjx0 : j < (resL R₀ S₀ x).length := by rw [hlx]; rw [hlx'] at hj; exact hj
        have hjx : (resL R₀ S₀ x)[j] ∈ fslots x (r, n) :=
          (patt_res (hπx.trans hπx'.symm) hjx0 hj hf).2 (by rw [hjq]; exact hs')
        have hik : i < k := hlx ▸ hi
        have hjk : j < k := hlx ▸ hjx0
        have hmem : ((⟨i, hik⟩ : Fin k), (⟨j, hjk⟩ : Fin k)) ∈ I₀ := by
          refine ⟨fun h' => hij (congrArg Fin.val h'), (r, n), hf, ?_, ?_⟩
          · exact (patt_res (hπx.trans hπ₀.symm) hi hik hf).1 (by rw [hiq]; exact hs)
          · exact (patt_res (hπx.trans hπ₀.symm) hjx0 hjk hf).1 hjx
        have hb := forces_iInf.1 hbx ⟨_, hmem⟩
        have hb' := forces_iInf.1 hbx' ⟨_, hmem⟩
        rw [← ht1, ← ht2]
        have e1 := (forces_inf.1 hb).1
        have e2 := (forces_inf.1 hb').2
        cases ho : (c ⟨_, hmem⟩).2
        · rw [ho] at e1 e2
          exact (forces_inf.2 ⟨e1, e2⟩).of_le (val_bit01_le_adjF _ _ _)
        · rw [ho] at e1 e2
          exact (forces_inf.2 ⟨e1, e2⟩).of_le (val_bit10_le_adjF _ _ _)
    refine hmerge x x' hxx' z hz3' hxA hx'A (clqF_intro (fun r n hr ξ hξ => ?_)
      (fun r n hr ξ hξ ξ' hξ' hne => ?_))
    · rcases Finset.mem_union.1 hξ with h | h
      · exact clqF_mem hclx hr h
      · exact clqF_mem hclx' hr h
    · rw [hp]
      have hξ1 := Finset.mem_union.1 hξ
      have hξ'1 := Finset.mem_union.1 hξ'
      by_cases h1 : ξ ∈ x.fin r n ∧ ξ' ∈ x.fin r n
      · have := clqF_adj hclx hr h1.1 h1.2 hne
        rwa [hp] at this
      by_cases h2 : ξ ∈ x'.fin r n ∧ ξ' ∈ x'.fin r n
      · have := clqF_adj hclx' hr h2.1 h2.2 hne
        rwa [hp] at this
      by_cases hx1 : ξ ∈ x.fin r n
      · have hξ'x : ξ' ∉ x.fin r n := fun h => h1 ⟨hx1, h⟩
        have hξ'x' : ξ' ∈ x'.fin r n := hξ'1.resolve_left hξ'x
        exact caseA r n hr ξ ξ' hx1 (fun h => h2 ⟨h, hξ'x'⟩) hξ'x' hξ'x
      · have hξx' : ξ ∈ x'.fin r n := hξ1.resolve_left hx1
        have hξ'x' : ξ' ∉ x'.fin r n := fun h => h2 ⟨hξx', h⟩
        have hξ'x : ξ' ∈ x.fin r n := hξ'1.resolve_right hξ'x'
        rw [val_adjF_comm]
        exact caseA r n hr ξ' ξ hξ'x hξ'x' hξx' hx1
  /- no residual slot: two members contradict -/
  by_cases hk0 : k = 0
  · obtain ⟨z6, hz6, x, h⟩ := (hz5unc.of_le (SName.uncountable_le_pair _)).iSup_elim
    obtain ⟨z7, hz7, x', h⟩ := h.iSup_elim
    obtain ⟨z8, hz8, hxx', h⟩ := h.iSup_elim
    exact hind x x' hxx' z8 (hz8.trans (hz7.trans hz6)) (forces_inf.1 h).1 (forces_inf.1 h).2
      fun i hi => absurd hi (by omega)
  set d : Finset ℕ := Finset.range k with hd
  have hdne : d.Nonempty := Finset.nonempty_range_iff.2 hk0
  /- the closure of the residual tuples, coded -/
  set M : FStem d → RO (Pt α γ) := fun σ =>
    ⨆ x, A₅ x ⊓ (boxF (tupOf γ R₀ S₀ x) d σ.toStem).val with hM
  obtain ⟨e, he⟩ := exists_surjective_nat (FStem d)
  obtain ⟨q6, hq6, W, hW, hiff⟩ := I.codes hγα ih (fun n => M (e n)) (fstC z5)
  choose nof hnof using he
  set z6 := Pt.withC hγα z5 q6 hq6 with hz6
  have hz6z5 : z6 ≤ z5 := Pt.withC_le hγα z5 q6 hq6
  have hMiff : ∀ z ≤ z6, ∀ σ : FStem d, z ⊩ M σ →
      z ⊩ (BForm.meets (⋃ w ∈ W (nof σ), wordAtom w : Set (Pt α γ))).val := by
    intro z hz σ hσ
    have h1 := (forces_inf.1 ((hiff (nof σ)).mono (hz.trans (Pt.withC_le_embC hγα z5 q6 hq6)))).1
    rw [hnof σ] at h1
    exact h1.mp hσ
  have hMiff' : ∀ z ≤ z6, ∀ σ : FStem d,
      z ⊩ (BForm.meets (⋃ w ∈ W (nof σ), wordAtom w : Set (Pt α γ))).val → z ⊩ M σ := by
    intro z hz σ hσ
    have h1 := (forces_inf.1 ((hiff (nof σ)).mono (hz.trans (Pt.withC_le_embC hγα z5 q6 hq6)))).2
    rw [hnof σ] at h1
    exact h1.mp hσ
  set T : Set (Stem × Word) := {sw | ∃ σ : FStem d, sw.1 = σ.toStem ∧ sw.2 ∈ W (nof σ)} with hTdef
  have hT : ∀ σ : FStem d, {w | (σ.toStem, w) ∈ T} = W (nof σ) := by
    intro σ
    ext w
    constructor
    · rintro ⟨σ', h1, h2⟩
      have : σ = σ' := FStem.toStem_injective h1
      subst this
      exact h2
    · intro hw
      exact ⟨σ, rfl, hw⟩
  set F : CCode := ColorCode.tree d T with hFdef
  have hF : F.dim = d ∧ F.Ctbl ∧ (∀ w ∈ F.words, w.Fin) ∧ F.nodes ⊆ Dlt γ := by
    refine ⟨rfl, ?_, ?_, ?_⟩
    · show T.Countable
      refine (Set.countable_iUnion fun σ : FStem d =>
        ((hW (nof σ)).1.image fun w => (σ.toStem, w))).mono ?_
      rintro ⟨s', w⟩ ⟨σ, h1, h2⟩
      exact Set.mem_iUnion.2 ⟨σ, w, h2, Prod.ext h1.symm rfl⟩
    · rintro w ⟨s', σ, -, hw⟩
      exact ((hW (nof σ)).2 w hw).1
    · intro n hn
      obtain ⟨w, hw, hn⟩ := Set.mem_iUnion₂.1 hn
      obtain ⟨s', σ, -, hw'⟩ := hw
      exact ((hW (nof σ)).2 w hw').2 hn
  /- the side item -/
  set par : ℕ → Node := fun i =>
    if h : i < k then ((resL R₀ S₀ x₀)[i]'h).1 else Node.cohen (∅ : Set Th) with hpardef
  have hparx : ∀ x (hx : patt R₀ S₀ x = π) i (hi : i < k),
      par i = ((resL R₀ S₀ x)[i]'(by rw [hlen x hx]; exact hi)).1 := by
    intro x hx i hi
    rw [hpardef]
    simp only [dif_pos hi]
    exact patt_par (hπ₀.trans hx.symm) _ _
  have hpar : ∀ i ∈ d, par i ∈ D γ := by
    intro i hi
    have hik : i < k := Finset.mem_range.1 hi
    rw [hpardef]
    simp only [dif_pos hik]
    obtain ⟨f, hf, hs⟩ := mem_slots.1 (mem_resL.1 (List.getElem_mem hik)).1
    rw [(mem_fslots.1 hs).1]
    exact hfacD f hf
  obtain ⟨q7, hq7, τ, hside⟩ := I.side_item hγ hγlt d hdne par hpar F hF q6
  set z7 := Pt.withC hγα z6 q7 hq7 with hz7
  have hz7z6 : z7 ≤ z6 := Pt.withC_le hγα z6 q7 hq7
  have hz7unc : z7 ⊩ SName.uncountable A₅ := hz5unc.mono (hz7z6.trans hz6z5)
  /- only countably many members use a slot below `τ` -/
  set L : Set (Node × Om1) := {s | s.2 < τ ∧ ∃ i < k, s.1 = par i} with hL
  have hLc : L.Countable := by
    refine (Set.countable_iUnion fun i : Fin k =>
      ((Om1.countable_Iio' τ).image fun ζ => (par i, ζ))).mono ?_
    rintro ⟨t, ζ⟩ ⟨hζ, i, hi, rfl⟩
    exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, ζ, hζ, rfl⟩
  haveI : Nonempty (Node × Om1) := ⟨(Node.cohen (∅ : Set Th), Om1.zero)⟩
  obtain ⟨g, hg⟩ := SName.exists_range_superset hLc
  set C₀ : SName Word (Pt α γ) := fun x =>
    A₅ x ⊓ SName.check {x | ∃ s ∈ resL R₀ S₀ x, s ∈ L} x with hC₀
  have hC₀c : z7 ⊩ SName.countable C₀ := by
    refine (forces_inf.2 ⟨forces_iInf.2 fun n => ?_, forces_iInf.2 fun x =>
      forces_himp.2 fun z hz hx => ?_⟩).of_le (SName.countable_iUnion (A := C₀)
        (fun n x => A₅ x ⊓ SName.check {x | g n ∈ resL R₀ S₀ x} x))
    · refine (forces_compl.2 fun z hz h => ?_).of_le (SName.countable_of_subsingleton _)
      obtain ⟨z1, hz1, x, h⟩ := h.iSup_elim
      obtain ⟨z2, hz2, x', h⟩ := h.iSup_elim
      obtain ⟨z3', hz3', hxx', h⟩ := h.iSup_elim
      obtain ⟨h1, h2⟩ := forces_inf.1 h
      have hzz : z3' ≤ embC α γ q3 :=
        hz3'.trans (hz2.trans (hz1.trans (hz.trans ((hz7z6.trans hz6z5).trans (hz5.trans hz3)))))
      have hgx := SName.forces_check.1 (forces_inf.1 h1).2
      have hgx' := SName.forces_check.1 (forces_inf.1 h2).2
      have hS := (pair3 x x' hxx' (fstC z3') (hzq _ hzz) (hA'C x _ (forces_inf.1 (forces_inf.1 h1).1).1)
        (hA'C x' _ (forces_inf.1 (forces_inf.1 h2).1).1)).2
      have : g n ∈ S₀ := by
        rw [← hS]
        exact Finset.mem_inter.2 ⟨(mem_resL.1 hgx).1, (mem_resL.1 hgx').1⟩
      exact (mem_resL.1 hgx).2 this
    · obtain ⟨h1, h2⟩ := forces_inf.1 hx
      obtain ⟨s', hs', hsL⟩ := SName.forces_check.1 h2
      obtain ⟨n, hn⟩ := hg hsL
      exact forces_iSup_of n (forces_inf.2 ⟨h1, SName.forces_check.2 (by rw [hn]; exact hs')⟩)
  obtain ⟨z8, hz8, x₁, h⟩ := ((forces_inf.2 ⟨hz7unc, hC₀c⟩).of_le
    (SName.exists_not_mem A₅ C₀)).iSup_elim
  obtain ⟨hx₁, hx₁C⟩ := forces_inf.1 h
  have hz8z3 : z8 ≤ embC α γ q3 := hz8.trans ((hz7z6.trans hz6z5).trans (hz5.trans hz3))
  have hx₁A := (forces_inf.1 hx₁).1
  obtain ⟨-, -, -, hπ₁, -⟩ := mem3 x₁ (fstC z8) (hzq z8 hz8z3) (hA'C x₁ z8 hx₁A)
  have hl₁ := hlen x₁ hπ₁
  have hnotL : ∀ s ∈ resL R₀ S₀ x₁, s ∉ L := by
    intro s hs hsL
    have hmemK : x₁ ∈ {x | ∃ s ∈ resL R₀ S₀ x, s ∈ L} := ⟨s, hs, hsL⟩
    exact Forces.not_compl (forces_inf.2 ⟨hx₁, SName.forces_check.2 hmemK⟩) hx₁C
  set ζ : ℕ → Om1 := fun i =>
    if h : i < (resL R₀ S₀ x₁).length then ((resL R₀ S₀ x₁)[i]).2 else Om1.zero with hζdef
  have hpz : ∀ i (hi : i < k), (par i, ζ i) = (resL R₀ S₀ x₁)[i]'(hl₁ ▸ hi) := by
    intro i hi
    rw [hparx x₁ hπ₁ i hi, hζdef]
    simp only [dif_pos (hl₁ ▸ hi : i < (resL R₀ S₀ x₁).length)]
  have hτ : ∀ i ∈ d, τ ≤ ζ i := by
    intro i hi
    have hik := Finset.mem_range.1 hi
    by_contra hlt
    refine hnotL _ (List.getElem_mem (hl₁ ▸ hik)) ⟨?_, i, hik, ?_⟩
    · rw [← hpz i hik]
      exact not_le.1 hlt
    · rw [← hpz i hik]
  have hdist : ∀ i ∈ d, ∀ j ∈ d, i ≠ j → (par i, ζ i) ≠ (par j, ζ j) := by
    intro i hi j hj hij heq
    rw [hpz i (Finset.mem_range.1 hi), hpz j (Finset.mem_range.1 hj)] at heq
    exact hij ((List.Nodup.getElem_inj_iff (nodup_resL R₀ S₀ x₁)).1 heq)
  have hside8 := hside ζ hτ hdist z8 (le_embC.1 (hz8.trans (Pt.withC_le_embC hγα z6 q7 hq7)))
  /- the members of the tuple are filled -/
  have hfill : z8 ⊩ ⨅ i ∈ d, (BForm.meets (filledAtom γ (par i) (ζ i) : Set (Pt α γ))).val := by
    refine forces_iInf.2 fun i => forces_iInf.2 fun hi => ?_
    have hik := Finset.mem_range.1 hi
    have hcl₁ := hcl x₁ z8 hz8z3 hx₁A
    obtain ⟨f, hf, hs⟩ := mem_slots.1 (mem_resL.1 (List.getElem_mem (hl₁ ▸ hik))).1
    rw [← hpz i hik] at hs
    obtain ⟨h1, h2⟩ := mem_fslots.1 hs
    have := (forces_inf.1 (clqF_mem hcl₁ (hR₀layer f hf) h2)).2
    rw [hp] at this
    simp only at h1
    rw [h1]
    exact this
  have hnot := hside8.mp hfill
  rw [memF_congr wordAtom F (y := tupOf γ R₀ S₀ x₁) fun i hi => by
    have hik : i < k := Finset.mem_range.1 hi
    rw [tupOf_eq (hl₁ ▸ hik), ← hpz i hik]] at hnot
  /- but the tuple lies in the coded closed set -/
  refine Forces.not_compl ((forces_inf.2 ⟨?_, ?_⟩).of_le (memF_tree_le wordAtom _ d T)) hnot
  · -- every restriction of the tuple is in the tree
    rw [treeHyp, BF.val_bigAnd]
    refine forces_iInf.2 fun nρ => ?_
    rw [BF.val_imp]
    refine forces_himp.2 fun z hz hts => ?_
    have hbox := hts.of_le (val_tupleStemF_le_boxF _ d nρ.1 nρ.2)
    have hMz : z ⊩ M (lvl nρ.2) := by
      refine forces_iSup_of x₁ (forces_inf.2 ⟨hx₁.mono hz, ?_⟩)
      rw [lvl_toStem]
      exact hbox
    have := hMiff z (hz.trans (hz8.trans hz7z6)) _ hMz
    rw [← hT, lvl_toStem] at this
    exact this
  · -- the tree is independent
    rw [indepOf, BF.val_bigAnd]
    refine forces_iInf.2 fun στ => ?_
    split_ifs with hcr
    · rw [BForm.val_not, BF.val_and]
      refine forces_compl.2 fun z hz hboth => ?_
      have hzz6 : z ≤ z6 := hz.trans (hz8.trans hz7z6)
      set m := d.sup (fun i => (στ.1.toStem i).length + (στ.2.toStem i).length) with hm
      have hm1 : ∀ i ∈ d, (στ.1.toStem i).length ≤ m := fun i hi =>
        le_trans (Nat.le_add_right _ _) (Finset.le_sup (f := fun i =>
          (στ.1.toStem i).length + (στ.2.toStem i).length) hi)
      have hm2 : ∀ i ∈ d, (στ.2.toStem i).length ≤ m := fun i hi =>
        le_trans (Nat.le_add_left _ _) (Finset.le_sup (f := fun i =>
          (στ.1.toStem i).length + (στ.2.toStem i).length) hi)
      -- a member in the first box
      obtain ⟨z1, hz1, ρ₁, h⟩ := ((forces_inf.1 hboth).1.of_le
        (val_rawTreeMeetsF_le wordAtom d T _ m)).iSup_elim
      obtain ⟨z2, hz2, hc₁, h⟩ := h.iSup_elim
      rw [← lvl_toStem, hT] at h
      obtain ⟨z3'', hz3'', x, h⟩ := (hMiff' z2 ((hz2.trans hz1).trans hzz6) _ h).iSup_elim
      obtain ⟨hx, hbx⟩ := forces_inf.1 h
      have hbx1 : z3'' ⊩ (boxF (tupOf γ R₀ S₀ x) d στ.1.toStem).val :=
        hbx.of_le (val_boxF_mono _ d (σ := στ.1.toStem) (σ' := (lvl ρ₁).toStem)
          (fun i hi => by rw [lvl_toStem]; exact prefix_of_consistent hc₁ hm1 i hi))
      -- a member in the second box
      have hz3z : z3'' ≤ z := hz3''.trans (hz2.trans hz1)
      obtain ⟨z4, hz4, ρ₂, h⟩ := (((forces_inf.1 hboth).2.mono hz3z).of_le
        (val_rawTreeMeetsF_le wordAtom d T _ m)).iSup_elim
      obtain ⟨z5', hz5', hc₂, h⟩ := h.iSup_elim
      rw [← lvl_toStem, hT] at h
      have hz5z : z5' ≤ z := (hz5'.trans hz4).trans hz3z
      obtain ⟨z6', hz6', x', h⟩ := (hMiff' z5' (hz5z.trans hzz6) _ h).iSup_elim
      obtain ⟨hx', hbx'⟩ := forces_inf.1 h
      have hbx2 : z6' ⊩ (boxF (tupOf γ R₀ S₀ x') d στ.2.toStem).val :=
        hbx'.of_le (val_boxF_mono _ d (σ := στ.2.toStem) (σ' := (lvl ρ₂).toStem)
          (fun i hi => by rw [lvl_toStem]; exact prefix_of_consistent hc₂ hm2 i hi))
      have hz6z : z6' ≤ z3'' := hz6'.trans (hz5'.trans hz4)
      by_cases hxx' : x = x'
      · subst hxx'
        have hb := forces_inf.2 ⟨hbx1.mono hz6z, hbx2⟩
        rw [val_boxF_cross_self _ hdne hcr] at hb
        exact not_forces_bot _ hb
      · refine hind x x' hxx' z6' ((hz6z.trans hz3z).trans (hzz6.trans hz6z5)) (hx.mono hz6z) hx'
          fun i hi => (forces_inf.2 ⟨hbx1.mono hz6z, hbx2⟩).of_le
            (val_boxF_cross_adj _ _ hcr (Finset.mem_range.2 hi))
    · rw [BF.val_top]
      exact forces_top _

end L2

end

end OCA
