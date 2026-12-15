import OCA.Completion.SuccLoc
import OCA.Pair.Chain

/-!
# §6.1, second kind of witness: antichains of concrete pairs deciding the boxes of a color

For a color `F` on `J' = J ∪ L` (`L` the nodes of `F` outside `J`) and a box `σ`, a set `𝒜` of
words with truth values is *valid below `q`* (`V2`) if its words are legal densely below `q`, each
of them decides `⟦F meets σ⟧` with its value, and they are predense below `q` in `C_γ * S[J']`.
The statement only speaks about `C_γ * S_γ`, so it passes to stronger conditions (`V2.mono`), is
decided densely (`V2.of_dense`), and is carried by admissible permutations (`V2.map`).
`antiQ`/`qAnti` is the question asking for such families for all boxes; it is dense
(`anti_dense`), from the ccc of `S[J']` (Proposition 4.2, Lemma 4.1 (ii)) and the countable closure
of `C_γ`.
-/

namespace OCA

namespace Succ

open Classical Transport

noncomputable section

attribute [local instance] Pair.wordTop

/-! ## Boxes only read the coordinates of the dimension -/

/-- The stem `σ` cut down to the coordinates `d`. -/
def normStem (d : Finset ℕ) (σ : Stem) : Stem := fun i => if i ∈ d then σ i else []

theorem boxSet_normStem (d : Finset ℕ) (σ : Stem) : boxSet d (normStem d σ) = boxSet d σ := by
  ext z
  simp only [boxSet, Set.mem_ofPred_eq, normStem]
  constructor
  · intro h i hi k hk
    have := h i hi k (by rw [ite_eq_left hi]; exact hk)
    simpa [hi] using this
  · intro h i hi k hk
    have hk' : k < (σ i).length := by rw [ite_eq_left hi] at hk; exact hk
    have := h i hi k hk'
    simpa [hi] using this

theorem val_meetsF_normStem {P W : Type} [Preorder P] (atom : W → Set P) (F : ColorCode W)
    (σ : Stem) : (meetsF atom F (normStem F.dim σ)).val = (meetsF atom F σ).val :=
  BForm.val_eq_of_holds fun G _ _ _ => by rw [holds_meetsF, holds_meetsF, boxSet_normStem]

theorem countable_range_normStem (d : Finset ℕ) : (Set.range (normStem d)).Countable := by
  refine (Set.countable_range (fun s : FStem d => s.toStem)).mono ?_
  rintro _ ⟨σ, rfl⟩
  refine ⟨fun i => σ i, funext fun i => ?_⟩
  by_cases hi : i ∈ d <;> simp [FStem.toStem, normStem, hi]

/-! ## Valid families -/

/-- `(w, t) ↦ (π w, t)`. -/
def mapQ (π : NodeEquiv) (𝒜 : Set (Word × Bool)) : Set (Word × Bool) :=
  (fun wt => (wt.1.map π, wt.2)) '' 𝒜

/-- The words of `𝒜` (with truth values) decide `⟦G meets σ⟧` below `q` and are predense there, in
`C_γ * S[J']`. -/
structure V2 (γ : Th) (J' : Set Node) (G : CCode) (σ : Stem) (𝒜 : Set (Word × Bool)) (q : Cond) :
    Prop where
  supp : ∀ wt ∈ 𝒜, wt.1.supp ⊆ J'
  leg : ∀ wt ∈ 𝒜, ∀ q₁, Cle (γ : WithTop Th) q₁ q →
    ∃ q₂, Cle (γ : WithTop Th) q₂ q₁ ∧ q₂ ∈ Sok (γ : WithTop Th) wt.1
  dec : ∀ wt ∈ 𝒜, ∀ z : PG spec γ, Cle (γ : WithTop Th) z.val.1 q → z.val.2 ≤ wt.1 →
    z ⊩ cond wt.2 (meetsF wordAtom G σ).val (meetsF wordAtom G σ).valᶜ
  pre : ∀ z : PG spec γ, Cle (γ : WithTop Th) z.val.1 q → z.val.2.supp ⊆ J' →
    ∃ wt ∈ 𝒜, ∃ z' ≤ z, z'.val.2 ≤ wt.1

variable {γ : Th} {J' : Set Node} {G : CCode} {σ : Stem} {𝒜 : Set (Word × Bool)}

theorem cleT {α : WithTop Th} {p q r : Cond} (h1 : Cle α p q) (h2 : Cle α q r) : Cle α p r :=
  Comp.cle_trans h1 h2

theorem V2.mono {q q' : Cond} (h : V2 γ J' G σ 𝒜 q) (hq : Cle (γ : WithTop Th) q' q) :
    V2 γ J' G σ 𝒜 q' :=
  ⟨h.supp, fun wt hwt q₁ hq₁ => h.leg wt hwt q₁ (cleT hq₁ hq),
    fun wt hwt z hz => h.dec wt hwt z (cleT hz hq), fun z hz => h.pre z (cleT hz hq)⟩

/-- Validity is decided densely. -/
theorem V2.of_dense {q : Cond} (hq : q ∈ Cs (γ : WithTop Th))
    (h : ∀ r, Cle (γ : WithTop Th) r q → ∃ s, Cle (γ : WithTop Th) s r ∧ V2 γ J' G σ 𝒜 s) :
    V2 γ J' G σ 𝒜 q := by
  refine ⟨?_, fun wt hwt q₁ hq₁ => ?_, fun wt hwt z hz hzw => ?_, fun z hz hzs => ?_⟩
  · obtain ⟨s, -, hs⟩ := h q (Comp.cle_refl hq)
    exact hs.supp
  · obtain ⟨s, hsq, hs⟩ := h q₁ hq₁
    obtain ⟨q₂, hq₂, hok⟩ := hs.leg wt hwt s (Comp.cle_refl hsq.1)
    exact ⟨q₂, cleT hq₂ hsq, hok⟩
  · refine forces_of_dense fun z' hz' => ?_
    obtain ⟨s, hsz, hs⟩ := h z'.val.1 (cleT ⟨z'.mem.1, z.mem.1, hz'.1⟩ hz)
    have hm : (s, z'.val.2) ∈ PSet spec (cliqueVal spec) (γ : WithTop Th) (γ : WithTop Th) :=
      ⟨hsz.1, inS_mono le_rfl hsz z'.mem.2⟩
    refine ⟨⟨(s, z'.val.2), hm⟩, ⟨hsz.2.2, le_rfl⟩, ?_⟩
    exact hs.dec wt hwt ⟨(s, z'.val.2), hm⟩ (Comp.cle_refl hsz.1) (hz'.2.trans hzw)
  · obtain ⟨s, hsz, hs⟩ := h z.val.1 hz
    have hm : (s, z.val.2) ∈ PSet spec (cliqueVal spec) (γ : WithTop Th) (γ : WithTop Th) :=
      ⟨hsz.1, inS_mono le_rfl hsz z.mem.2⟩
    obtain ⟨wt, hwt, z', hz', hzw⟩ := hs.pre ⟨(s, z.val.2), hm⟩ (Comp.cle_refl hsz.1) hzs
    exact ⟨wt, hwt, z', hz'.trans ⟨hsz.2.2, le_rfl⟩, hzw⟩

theorem roMap_cond {P P' : Type} [Preorder P] [Preorder P'] (e : P ≃o P') (t : Bool)
    (a : RO P) : roMap e (cond t a aᶜ) = cond t (roMap e a) (roMap e a)ᶜ := by
  cases t
  · exact roMap_compl e a
  · rfl

theorem roMap_meetsF_ctx {π : NodeEquiv}
    (c : Ctx spec (cliqueVal spec) π (γ : WithTop Th) (γ : WithTop Th)) (F : CCode) (σ : Stem) :
    roMap c.ptMap (meetsF (wordAtom : Word → Set (PG spec γ)) F σ).val =
      (meetsF wordAtom (F.map π) σ).val := by
  rw [← val_bmap, bmap_meetsF]
  have : (fun w => c.ptMap '' (wordAtom w : Set (PG spec γ))) = wordAtom ∘ Word.map π :=
    funext fun w => c.wordAtom_image w
  rw [this, meetsF_comp]
  rfl

/-- Admissible permutations carry valid families. -/
theorem V2.map {π : NodeEquiv} (hπ : Relab π) {q : Cond} (h : V2 γ J' G σ 𝒜 q) :
    V2 γ (π.toEquiv '' J') (G.map π) σ (mapQ π 𝒜) (q.map π) := by
  have c : Ctx spec (cliqueVal spec) π (γ : WithTop Th) (γ : WithTop Th) := hπ.ctx le_top le_top
  have hπs : Relab π.symm := hπ.symm
  have hback : ∀ q₁ : Cond, Cle (γ : WithTop Th) q₁ (q.map π) →
      Cle (γ : WithTop Th) (q₁.map π.symm) q := fun q₁ hq₁ => by
    have := (hπs.Cle_iff le_top q₁ (q.map π)).2 hq₁
    rwa [Cond.map_symm_map] at this
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨wt, hwt, rfl⟩
    show (wt.1.map π).supp ⊆ _
    rw [Word.supp_map]
    exact Set.image_mono (h.supp wt hwt)
  · rintro _ ⟨wt, hwt, rfl⟩ q₁ hq₁
    obtain ⟨q₂, hq₂, hs⟩ := h.leg wt hwt (q₁.map π.symm) (hback q₁ hq₁)
    refine ⟨q₂.map π, ?_, (hπ.Sok_iff le_top wt.1 q₂).2 hs⟩
    have := (hπ.Cle_iff le_top q₂ (q₁.map π.symm)).2 hq₂
    rwa [Cond.map_map_symm] at this
  · rintro _ ⟨wt, hwt, rfl⟩ z hz hzw
    set z₀ := c.ptMap.symm z with hz₀
    have hz₀v : z₀.val = (z.val.1.map π.symm, z.val.2.map π.symm) := c.ptMap_symm_val z
    have h1 : Cle (γ : WithTop Th) z₀.val.1 q := by rw [hz₀v]; exact hback _ hz
    have h2 : z₀.val.2 ≤ wt.1 := by
      rw [hz₀v]
      have : z.val.2.map π.symm ≤ (wt.1.map π).map π.symm := Word.map_le_map_of_le π.symm hzw
      rwa [Word.map_symm_map] at this
    have h3 := h.dec wt hwt z₀ h1 h2
    have h4 := (forces_roMap_apply c.ptMap _ z₀).2 h3
    rw [hz₀, OrderIso.apply_symm_apply, roMap_cond, roMap_meetsF_ctx] at h4
    exact h4
  · intro z hz hzs
    set z₀ := c.ptMap.symm z with hz₀
    have hz₀v : z₀.val = (z.val.1.map π.symm, z.val.2.map π.symm) := c.ptMap_symm_val z
    have h1 : Cle (γ : WithTop Th) z₀.val.1 q := by rw [hz₀v]; exact hback _ hz
    have h2 : z₀.val.2.supp ⊆ J' := by
      rw [hz₀v]
      show (z.val.2.map π.symm).supp ⊆ J'
      rw [Word.supp_map]
      rintro _ ⟨n, hn, rfl⟩
      obtain ⟨m, hm, rfl⟩ := hzs hn
      show π.symm.toEquiv (π.toEquiv m) ∈ J'
      rw [NodeEquiv.symm_toEquiv, Equiv.symm_apply_apply]
      exact hm
    obtain ⟨wt, hwt, z', hz', hz'w⟩ := h.pre z₀ h1 h2
    refine ⟨(wt.1.map π, wt.2), ⟨wt, hwt, rfl⟩, c.ptMap z', ?_, ?_⟩
    · have := c.ptMap.monotone hz'
      rwa [hz₀, OrderIso.apply_symm_apply] at this
    · rw [c.ptMap_val]
      exact Word.map_le_map_of_le π hz'w

/-- Permutations agreeing on `J'` move a family of words on `J'` alike. -/
theorem mapQ_congr {π π' : NodeEquiv} (hs : ∀ wt ∈ 𝒜, wt.1.supp ⊆ J')
    (h : ∀ n ∈ J', π.toEquiv n = π'.toEquiv n) : mapQ π 𝒜 = mapQ π' 𝒜 := by
  refine Set.image_congr fun wt hwt => ?_
  rw [Word.map_congr (π := π) (σ := π') fun n hn => h n (hs wt hwt hn)]

/-! ## The question -/

/-- The question of the second kind of witness: families deciding all boxes of `F` on
`J ∪ F.nodes`. -/
def antiQ (γ : Th) (J : Set Node) (F : CCode) : Comp.Question where
  lev := (γ : WithTop Th)
  W := Stem → Set (Word × Bool)
  objs _ := ∅
  good 𝒜 := {q | q ∈ Cs (γ : WithTop Th) ∧ ∀ σ, V2 γ (J ∪ F.nodes) F σ (𝒜 σ) q}

/-- The family of questions of the second kind. -/
def qAnti : Comp.QFam
  | [Comp.Obj.lay ℓ, Comp.Obj.nset J, Comp.Obj.ccode F] =>
      WithTop.recTopCoe (Comp.unitQ ⊤ ∅) (fun γ => antiQ γ J F) ℓ
  | _ => Comp.unitQ ⊤ ∅

theorem qAnti_apply (γ : Th) (J : Set Node) (F : CCode) :
    qAnti [Comp.Obj.lay (γ : WithTop Th), Comp.Obj.nset J, Comp.Obj.ccode F] = antiQ γ J F := rfl

theorem forces_meets_elim {P : Type} [Preorder P] {A : Set P} {b : P}
    (h : b ⊩ (BForm.meets A).val) : ∃ b' ≤ b, ∃ a ∈ A, b' ≤ a := by
  rw [BForm.val_meets] at h
  exact forces_iSup_ι.1 h b le_rfl

theorem forces_meets_mem {P : Type} [Preorder P] {A : Set P} {b : P} (h : b ∈ A) :
    b ⊩ (BForm.meets A).val := by
  rw [BForm.val_meets]
  exact forces_iSup_ι.2 fun c hc => ⟨c, le_rfl, b, h, hc⟩

/-- Deciding families exist densely: `S[J ∪ F.nodes]` is ccc in `V[H_γ]` and `C_γ` is countably
closed. -/
theorem anti_dense {J : Set Node} {F : CCode} (hKd : DownClosed (J ∪ F.nodes)) :
    (antiQ γ J F).Dense := by
  intro q hq
  set J₁ := J ∪ F.nodes with hJ₁
  have hFJ : F.nodes ⊆ J₁ := Set.subset_union_right
  let R := Pair.repB γ J₁
  obtain ⟨e, he⟩ := (countable_range_normStem F.dim).exists_eq_range
    ⟨normStem F.dim (fun _ => []), ⟨_, rfl⟩⟩
  let φ : ℕ → RO (Pair.PB γ J₁) := fun k =>
    if k % 2 = 0 then (meetsF Pair.pjAtom F (e (k / 2))).val
    else (meetsF Pair.pjAtom F (e (k / 2))).valᶜ
  obtain ⟨p', hp', U, hU, hdec⟩ := R.exists_decide_code (countablyClosed_C (γ : WithTop Th))
    (Pair.LJ_iccc' hKd) φ ⟨q, hq⟩ ⊤
  have hidx : ∀ σ, ∃ n, e n = normStem F.dim σ := fun σ => by
    have : normStem F.dim σ ∈ Set.range e := by rw [← he]; exact ⟨σ, rfl⟩
    exact this
  let nx : Stem → ℕ := fun σ => Classical.choose (hidx σ)
  have hnx : ∀ σ, e (nx σ) = normStem F.dim σ := fun σ => Classical.choose_spec (hidx σ)
  have hφ0 : ∀ σ, φ (2 * nx σ) = (meetsF Pair.pjAtom F σ).val := fun σ => by
    have h1 : (2 * nx σ) % 2 = 0 := by omega
    have h2' : (2 * nx σ) / 2 = nx σ := by omega
    simp only [φ, ite_eq_left h1, h2', hnx]
    exact val_meetsF_normStem _ F σ
  have hφ1 : ∀ σ, φ (2 * nx σ + 1) = (meetsF Pair.pjAtom F σ).valᶜ := fun σ => by
    have h1 : ¬ (2 * nx σ + 1) % 2 = 0 := by omega
    have h2' : (2 * nx σ + 1) / 2 = nx σ := by omega
    simp only [φ, ite_eq_right h1, h2', hnx]
    rw [val_meetsF_normStem _ F σ]
  let 𝒬 : Stem → Set (Word × Bool) := fun σ =>
    {wt | (wt.2 = true ∧ wt.1 ∈ U (2 * nx σ)) ∨ (wt.2 = false ∧ wt.1 ∈ U (2 * nx σ + 1))}
  have hleg : ∀ k, ∀ w ∈ U k, p' ⊩ Pair.legJ γ J₁ w := fun k w hw => ((hU k).2 w hw).1
  have hsuppU : ∀ k, ∀ w ∈ U k, w.supp ⊆ J₁ := fun k w hw =>
    Pair.supp_of_forces_legJ (hleg k w hw)
  have hpiB : ∀ (z : PG spec γ), Cle (γ : WithTop Th) z.val.1 p'.val →
      R.c (projPJ hKd z) ≤ p' := fun z hz => by
    obtain ⟨_, _, hle⟩ := hz
    exact hle
  have htop : ∀ b : Pair.PB γ J₁, R.w b ≤ ⊤ := fun _ => le_top
  -- what a word of `U k` forces
  have hU_forces : ∀ k, ∀ w ∈ U k, ∀ z : PG spec γ, Cle (γ : WithTop Th) z.val.1 p'.val →
      z.val.2 ≤ w → projPJ hKd z ⊩ φ k := by
    intro k w hw z hz hzw
    have hb : projPJ hKd z ∈ ⋃ w ∈ U k, R.atom w := by
      refine Set.mem_iUnion₂.2 ⟨w, hw, ?_⟩
      show z.val.2.restrict J₁ ≤ w
      exact Fac.restrict_le_of_supp hzw (hsuppU k w hw)
    exact (forces_inf.1 (hdec k (projPJ hKd z) (hpiB z hz) (htop _))).2.mp
      (forces_meets_mem hb)
  -- a condition forcing `φ k` meets a word of `U k`
  have hU_meet : ∀ k, ∀ b : Pair.PB γ J₁, R.c b ≤ p' → b ⊩ φ k →
      ∃ w ∈ U k, ∃ b' ≤ b, R.w b' ≤ w := by
    intro k b hb hφ
    have hm := (forces_inf.1 (hdec k b hb (htop b))).1.mp hφ
    obtain ⟨b', hb', a, ha, hb'a⟩ := forces_meets_elim hm
    obtain ⟨w, hw, haw⟩ := Set.mem_iUnion₂.1 ha
    exact ⟨w, hw, b', hb', (R.w_le hb'a).trans haw⟩
  refine ⟨p'.val, 𝒬, ⟨p'.mem, hq, hp'⟩, ⟨p'.mem, fun σ => ⟨?_, ?_, ?_, ?_⟩⟩, Set.countable_empty⟩
  · rintro ⟨w, t⟩ (⟨-, hw⟩ | ⟨-, hw⟩)
    · exact hsuppU _ w hw
    · exact hsuppU _ w hw
  · rintro ⟨w, t⟩ hwt q₁ hq₁
    have hl : p' ⊩ Pair.legJ γ J₁ w := by
      rcases hwt with ⟨-, hw⟩ | ⟨-, hw⟩
      · exact hleg _ w hw
      · exact hleg _ w hw
    obtain ⟨m1, _, le1⟩ := hq₁
    obtain ⟨r, hr, t', ht', hrt⟩ := RO.mem_reg.1 hl ⟨q₁, m1⟩ le1
    exact ⟨r.val, ⟨r.mem, m1, hr⟩, L2.Sok_mono le_rfl ⟨r.mem, t'.mem, hrt⟩ ht'.1⟩
  · rintro ⟨w, t⟩ hwt z hz hzw
    rcases hwt with ⟨ht, hw⟩ | ⟨ht, hw⟩
    · simp only at ht
      subst ht
      have h1 := hU_forces _ w hw z hz hzw
      rw [hφ0] at h1
      exact (forces_meetsF_loc hKd hFJ σ).2 h1
    · simp only at ht
      subst ht
      have h1 := hU_forces _ w hw z hz hzw
      rw [hφ1] at h1
      exact (forces_not_meetsF_loc hKd hFJ σ).2 h1
  · intro z hz hzs
    have hbz : (projPJ hKd z).val = z := congrArg Subtype.val (projPJ_of_mem hKd ⟨z, hzs⟩)
    by_cases hex : ∃ b' ≤ projPJ hKd z, b' ⊩ φ (2 * nx σ)
    · obtain ⟨b', hb', hφb⟩ := hex
      obtain ⟨w, hw, b'', hb'', hw''⟩ :=
        hU_meet _ b' ((R.c_le hb').trans (hpiB z hz)) hφb
      refine ⟨(w, true), Or.inl ⟨rfl, hw⟩, b''.val, ?_, hw''⟩
      rw [← hbz]
      exact hb''.trans hb'
    · have hc : projPJ hKd z ⊩ φ (2 * nx σ + 1) := by
        rw [hφ1, ← hφ0]
        exact forces_compl_of_not_exists hex
      obtain ⟨w, hw, b'', hb'', hw''⟩ := hU_meet _ (projPJ hKd z) (hpiB z hz) hc
      refine ⟨(w, false), Or.inr ⟨rfl, hw⟩, b''.val, ?_, hw''⟩
      rw [← hbz]
      exact hb''

end

end Succ

end OCA
