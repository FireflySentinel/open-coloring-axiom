import OCA.Final.OCAConcl
import OCA.Final.TwoStepFinal
import OCA.Final.Choice
import OCA.Final.Continuum
import OCA.MainGround

/-!
# `OCA` is forced (PROOF.md §1 and §7)

Below a condition forcing the hypotheses of `OCA` for `R`, `X`, `U`, every name `x` is mapped to
the point `fbits x` of `Z` (§1), so that `U`-edges are exactly `G`-edges of the images.  Given a
condition `c`:

* either some `d ≤ c` forces that the images of the points of `X` lie in countably many ground
  unary colors `E j`, and then the preimages are `U`-independent and cover `X` (`cover_case`);
* or no `d ≤ c` does, which is the hypothesis of `main_ground_local` (§7, with `hZ`: `Z` itself is
  not covered by countably many colors, since the ground `2^ω` is an uncountable clique and `ω₁` is
  preserved) for the table of all (condition, code) pairs coding images of points of `X`; it gives
  an unbounded `Q ⊆ ω₁` and points `y ξ` pairwise adjacent, and choosing names `x_ξ ∈ X` with image
  `y ξ` (maximum principle) gives an uncountable `U`-clique (`clique_case`).
-/

namespace OCA

namespace OF

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames Tk Fn
open OAI.PartitionConsistency.SetForcingNames.SymmetricSystem (Forces)
open scoped symmDiff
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
    (Set.countable_singleton Word.empty))).mono fun e he =>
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
  simp only [PtCode.eval, constCode, PtCode.const, Set.mem_setOf_eq]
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

/-- `hZ` of `main_ground_local`. -/
theorem hZ_proof (c₀ : PP) (E : ℕ → CCode) (hE : ∀ j, UnaryColor (E j)) :
    ∃ c ≤ c₀, ∃ y : PCode, y.Ctbl ∧ (∀ w ∈ y.words, w.Fin) ∧
      c ⊩ ⨅ j, (memF wordAtom (E j) (fun _ => (codeBits y : Bits PP))).valᶜ := by
  by_contra hno
  push Not at hno
  let v : K2 → ℕ → RO PP := fun z j =>
    (memF (wordAtom : Word → Set PP) (E j) (fun _ => (codeBits (constCode z) : Bits PP))).val
  refine Cont.omega1_values K2_uncountable v (ι_ne_bot c₀) (fun z => ?_) (fun j z z' hzz' => ?_)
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

/-! ## The case without a countable cover: an uncountable clique -/

theorem eqF_refl_val (a : Bits PP) : (eqF a a).val = ⊤ :=
  BForm.val_eq_top_of_holds fun G _ _ => (holds_eqF a a).mpr rfl

theorem clique_case (v : Fin 4 → sys.Name) {q : PO} (h : Hyp q (v 1) (v 2) (v 3))
    (hw : sys.atomic.EqF q (v 0) omegaN) {c : PO} (hc : c ≤ q)
    (hno : ∀ d : PO, d ≤ c → ∀ E : ℕ → CCode, (∀ j, UnaryColor (E j)) →
      ¬ CovBy (v 1) (v 2) (v 3) d E) :
    ∃ d : PO, d ≤ c ∧ ∃ C : sys.Name,
      sys.Forces (Fin.snoc v C) d ((Sent.clique 4 2 3).conj (Sent.injects 4 0).neg) := by
  set R := v 1
  set X := v 2
  set U := v 3
  let fb : sys.Name → Bits PP := fbits R X U
  obtain ⟨c₁, hc₁⟩ := exists_forces_of_ne_bot c.2
  have hc₁' : ι c₁ ≤ c.1 := forces_iff_ι_le.mp hc₁
  -- the table of codes of images of points of `X`
  let 𝒳 : Set (PP × PCode) := {e | (e.2.Ctbl ∧ ∀ w ∈ e.2.words, w.Fin) ∧
    ∃ x : sys.Name, ι e.1 ≤ Xv X x ⊓ (eqF (fb x) (codeBits e.2 : Bits PP)).val}
  have h𝒳 : ∀ e ∈ 𝒳, e.2.Ctbl ∧ ∀ w ∈ e.2.words, w.Fin := fun e he => he.1
  have hX : ∀ c₀ ≤ c₁, ∀ E : ℕ → CCode, (∀ j, UnaryColor (E j)) →
      ∃ c' ≤ c₀, ∃ e ∈ 𝒳, c' ≤ e.1 ∧
        c' ⊩ ⨅ j, (memF wordAtom (E j) (fun _ => (codeBits e.2 : Bits PP))).valᶜ := by
    intro c₀ hc₀ E hE
    have hd : PO.of c₀ ≤ c := PO.le_def.mpr (le_trans (ι_mono hc₀) hc₁')
    have hnc := hno (PO.of c₀) hd E hE
    simp only [CovBy, not_forall] at hnc
    obtain ⟨x, hx⟩ := hnc
    have hne : ι c₀ ⊓ Xv X x ⊓ (⨆ j, (memF (wordAtom : Word → Set PP) (E j)
        (fun _ => fb x)).val)ᶜ ≠ ⊥ := by
      intro h0
      apply hx
      rw [← sdiff_eq, sdiff_eq_bot_iff] at h0
      exact h0
    obtain ⟨c₂, hc₂⟩ := exists_forces_of_ne_bot hne
    obtain ⟨c₃, hc₃c₂, hc₃c₀⟩ :=
      (forces_ι_iff.mp (forces_inf.mp (forces_inf.mp hc₂).1).1) c₂ le_rfl
    have hc₃ : ι c₃ ≤ ι c₀ ⊓ Xv X x ⊓ (⨆ j, (memF (wordAtom : Word → Set PP) (E j)
        (fun _ => fb x)).val)ᶜ := forces_iff_ι_le.mp (hc₂.mono hc₃c₂)
    obtain ⟨c₄, hc₄, y, hyc, hyf, hy⟩ := exists_code_PP (fb x) c₃
    have hc₄' : ι c₄ ≤ ι c₃ := ι_mono hc₄
    refine ⟨c₄, hc₄.trans hc₃c₀, (c₄, y), ⟨⟨hyc, hyf⟩, x, le_inf ?_ (forces_iff_ι_le.mp hy)⟩,
      le_rfl, ?_⟩
    · exact le_trans hc₄' (le_trans hc₃ (le_trans inf_le_left inf_le_right))
    · rw [forces_iff_ι_le]
      refine le_iInf fun j => ?_
      apply le_compl_iff_disjoint_right.mpr
      rw [disjoint_iff]
      apply le_bot_iff.mp
      have hm : ι c₄ ⊓ (memF (wordAtom : Word → Set PP) (E j) (fun _ => (codeBits y : Bits PP))).val
          ≤ (memF (wordAtom : Word → Set PP) (E j) (fun _ => fb x)).val :=
        le_trans (le_inf inf_le_right (le_trans inf_le_left (le_trans (forces_iff_ι_le.mp hy)
          (eqF_symm_le _ _)))) (memF_congr_le _ _ _ _)
      have hnm : ι c₄ ≤ (memF (wordAtom : Word → Set PP) (E j) (fun _ => fb x)).valᶜ :=
        le_trans hc₄' (le_trans hc₃ (le_trans inf_le_right (compl_le_compl
          (le_iSup (fun j => (memF (wordAtom : Word → Set PP) (E j) (fun _ => fb x)).val) j))))
      calc ι c₄ ⊓ (memF (wordAtom : Word → Set PP) (E j) (fun _ => (codeBits y : Bits PP))).val
          ≤ (memF (wordAtom : Word → Set PP) (E j) (fun _ => fb x)).val ⊓
            (memF (wordAtom : Word → Set PP) (E j) (fun _ => fb x)).valᶜ :=
            le_inf hm (le_trans inf_le_left hnm)
        _ = ⊥ := inf_compl_eq_bot
  obtain ⟨c₂, hc₂, y, Q, hunb, hQ, hadjQ⟩ := main_ground_local 𝒳 h𝒳 c₁ hX hZ_proof c₁ le_rfl
  let d : PO := PO.of c₂
  have hdc : d ≤ c := PO.le_def.mpr (le_trans (ι_mono hc₂) hc₁')
  have hdq : d ≤ q := hdc.trans hc
  -- names of points of `X` with images `y ξ`
  have hpt : ∀ ξ : Om1, ∃ x : sys.Name, Q ξ ≤ Xv X x ⊓ (eqF (fb x) (y ξ)).val := by
    intro ξ
    by_cases hQ0 : Q ξ = ⊥
    · exact ⟨omegaN, by rw [hQ0]; exact bot_le⟩
    · obtain ⟨x, hx⟩ := ChoiceProof.exists_name_of_dense
        (fun a x => a.1 ≤ Xv X x ⊓ (eqF (fb x) (y ξ)).val)
        (fun a b _ hba h => le_trans (PO.le_def.mp hba) h)
        (fun a ν ν' he h => by
          refine le_inf (memF_iff_le.mp ((memF_congr_left he).mp
            (memF_iff_le.mpr (le_trans h inf_le_left)))) ?_
          have h1 : a.1 ≤ (eqF (fb ν') (fb ν)).val := by
            have := eqV_le_eqF_fbits R X U ν' ν
            refine le_trans ?_ this
            rw [eqV_comm]
            exact eqF_iff_le.mp he
          exact le_trans (le_inf h1 (le_trans h inf_le_right)) (eqF_trans_le _ _ _))
        (fun a ν hd => PO.le_of_dense fun b hb => by
          obtain ⟨c', hc', h'⟩ := hd b hb
          exact ⟨c', hc', h'⟩)
        ⟨Q ξ, hQ0⟩ (fun b hb => by
          obtain ⟨r, hr, e, he⟩ := le_iSup_iff_dense.mp (le_trans (PO.le_def.mp hb) (hQ ξ)) b le_rfl
          obtain ⟨r', hr', he𝒳, he'⟩ := le_iSup_iff_dense.mp he r le_rfl
          obtain ⟨x, hx⟩ := he𝒳.2
          refine ⟨r', hr'.trans hr, x, le_inf (le_trans he' (le_trans inf_le_left
            (le_trans hx inf_le_left))) ?_⟩
          exact le_trans (le_inf (le_trans he' (le_trans inf_le_left (le_trans hx inf_le_right)))
            (le_trans he' (le_trans inf_le_right (eqF_symm_le _ _)))) (eqF_trans_le _ _ _))
      exact ⟨x, hx⟩
  choose xs hxs using hpt
  let C : sys.Name := coll (fun ξ : ULift.{1} Om1 => xs ξ.down) (fun ξ a => a.1 ≤ Q ξ.down)
  have memC : ∀ {p : PO} {ν : sys.Name}, sys.atomic.MemF p ν C ↔ ∀ q', q' ≤ p → ∃ r, r ≤ q' ∧
      ∃ ξ : ULift.{1} Om1, r.1 ≤ Q ξ.down ∧ sys.atomic.EqF r ν (xs ξ.down) :=
    mem_coll_of_down (fun ξ : ULift.{1} Om1 => xs ξ.down) (fun ξ a => a.1 ≤ Q ξ.down)
      (fun _ _ _ h hba => le_trans (PO.le_def.mp hba) h) _ _
  have xs_memC : ∀ (p : PO) (ξ : Om1), p.1 ≤ Q ξ → sys.atomic.MemF p (xs ξ) C := fun p ξ hp =>
    memC.mpr fun q' hq' => ⟨q', le_rfl, ⟨ξ⟩, le_trans (PO.le_def.mp hq') hp,
      sys.atomic.eq_refl _ _⟩
  refine ⟨d, hdc, C, ?_⟩
  rw [SymmetricSystem.Forces, ForcingQuotient.AtomicData.forceFormula_conj]
  refine ⟨forces_clique_intro (Fin.snoc v C) d 4 2 3 ?_ ?_, ?_⟩
  · -- `C ⊆ X`
    intro ν q' _ hν
    apply memF_of_dense
    intro r hr
    obtain ⟨s, hs, ξ, hsQ, he⟩ := memC.mp hν r hr
    exact ⟨s, hs, (memF_congr_left he).mpr (memF_iff_le.mpr
      (le_trans hsQ (le_trans (hxs ξ.down) inf_le_left)))⟩
  · -- clique
    intro x0 y0 q' hq' hx hy hne
    apply PO.le_of_dense
    intro e he
    obtain ⟨r1, hr1, ξ, hr1Q, hx1⟩ := memC.mp hx e he
    obtain ⟨r2, hr2, ξ', hr2Q, hy2⟩ := memC.mp (sys.atomic.mem_mono (hr1.trans he) hy) r1 le_rfl
    refine ⟨r2, hr2.trans hr1, ?_⟩
    have hr2q' : r2 ≤ q' := hr2.trans (hr1.trans he)
    have hx2 : sys.atomic.EqF r2 x0 (xs ξ.down) := sys.atomic.eq_mono hr2 hx1
    by_cases hξ : ξ = ξ'
    · subst hξ
      have : r2.1 ≤ eqV x0 y0 := eqF_iff_le.mp (sys.atomic.eq_trans hx2 (sys.atomic.eq_symm hy2))
      exact absurd (le_bot_iff.mp (le_trans (le_inf this
        (le_trans (PO.le_def.mp hr2q') hne)) inf_compl_eq_bot.le)) r2.2
    · have hξξ : ξ.down ≠ ξ'.down := fun h' => hξ (ULift.ext h')
      have hr2Q1 : r2.1 ≤ Q ξ.down := le_trans (PO.le_def.mp hr2) hr1Q
      have hA : r2.1 ≤ (adjF (y ξ.down) (y ξ'.down)).val :=
        le_trans (le_inf hr2Q1 hr2Q) (hadjQ _ _ hξξ)
      have hE1 : r2.1 ≤ (eqF (y ξ.down) (fb (xs ξ.down))).val :=
        le_trans hr2Q1 (le_trans (hxs ξ.down) (le_trans inf_le_right (eqF_symm_le _ _)))
      have hE2 : r2.1 ≤ (eqF (y ξ'.down) (fb (xs ξ'.down))).val :=
        le_trans hr2Q (le_trans (hxs ξ'.down) (le_trans inf_le_right (eqF_symm_le _ _)))
      have hadj : r2.1 ≤ (adjF (fb (xs ξ.down)) (fb (xs ξ'.down))).val :=
        le_trans (le_inf (le_inf hA hE1) hE2) (adjF_congr_le _ _ _ _)
      rw [val_adjF_fbits] at hadj
      have hr2qq : r2.1 ≤ q.1 := PO.le_def.mp (hr2q'.trans (hq'.trans hdq))
      have hU := le_trans (le_inf (le_inf (le_inf hr2qq
        (le_trans hr2Q1 (le_trans (hxs ξ.down) inf_le_left)))
        (le_trans hr2Q (le_trans (hxs ξ'.down) inf_le_left))) hadj) (adj_le_Uv h _ _)
      exact le_Uv_iff.mpr ((memF_congr_left (eq_pair_congr (sys.atomic.eq_symm hx2)
        (sys.atomic.eq_symm hy2))).mp (le_Uv_iff.mp hU))
  · -- uncountable
    apply forces_not_injects_intro (Fin.snoc v C) d 4 0
    intro f r hr hf
    have hm := injection_mapsTo hf
    have hwr : sys.atomic.EqF r (v 0) omegaN := sys.atomic.eq_mono (hr.trans hdq) hw
    let vv : Om1 → ℕ → RO PP := fun ξ n => appV f (xs ξ) (natN n) ⊓ Q ξ
    refine omega1_Q Q vv r.2 ?_ (fun ξ => ?_) (fun n ξ ξ' hξξ => ?_)
    · exact le_trans (PO.le_def.mp hr) (forces_iff_ι_le.mp hunb)
    · apply ro_le_of_forall
      intro dd hdd
      have hddr : dd ≤ r := PO.le_def.mpr (le_trans hdd inf_le_left)
      have hddQ : dd.1 ≤ Q ξ := le_trans hdd inf_le_right
      apply le_iSup_iff_dense.mpr
      intro e he
      obtain ⟨t, ht, yv, hyv, happ⟩ := mapsTo_total hm (he.trans hddr)
        (xs_memC e ξ (le_trans (PO.le_def.mp he) hddQ)) e le_rfl
      obtain ⟨u, hu, n, hn⟩ := exists_natN_of_memF hwr (ht.trans (he.trans hddr)) hyv t le_rfl
      exact ⟨u, hu.trans ht, n, le_inf (app_iff_le_appV.mp ((app_congr (sys.atomic.eq_refl _ _)
        (sys.atomic.eq_refl _ _) hn).mp (app_mono hu happ)))
        (le_trans (PO.le_def.mp (hu.trans (ht.trans he))) hddQ)⟩
    · by_contra hne0
      let e : PO := ⟨_, hne0⟩
      have her : e ≤ r := PO.le_def.mpr inf_le_right
      have h1 : e.1 ≤ vv ξ n := le_trans inf_le_left inf_le_left
      have h2 : e.1 ≤ vv ξ' n := le_trans inf_le_left inf_le_right
      have heq := injection_one hf her (xs_memC e ξ (le_trans h1 inf_le_right))
        (xs_memC e ξ' (le_trans h2 inf_le_right)) (app_iff_le_appV.mpr (le_trans h1 inf_le_left))
        (app_iff_le_appV.mpr (le_trans h2 inf_le_left))
      have hfb : e.1 ≤ (eqF (fb (xs ξ)) (fb (xs ξ'))).val :=
        le_trans (eqF_iff_le.mp heq) (eqV_le_eqF_fbits R X U _ _)
      have hyy : e.1 ≤ (eqF (y ξ) (y ξ')).val := by
        refine le_trans (le_inf (le_inf ?_ hfb) ?_) (le_trans (inf_le_inf_right _
          (eqF_trans_le _ _ _)) (eqF_trans_le _ _ _))
        · exact le_trans (le_trans h1 inf_le_right) (le_trans (hxs ξ) (le_trans inf_le_right
            (eqF_symm_le _ _)))
        · exact le_trans (le_trans h2 inf_le_right) (le_trans (hxs ξ') inf_le_right)
      have hA : e.1 ≤ (adjF (y ξ) (y ξ')).val :=
        le_trans (le_inf (le_trans h1 inf_le_right) (le_trans h2 inf_le_right)) (hadjQ _ _ hξξ)
      have : e.1 ≤ (adjF (y ξ) (y ξ)).val := by
        refine le_trans (le_inf (le_inf hA ?_) (le_trans hyy (eqF_symm_le _ _)))
          (adjF_congr_le _ _ _ _)
        rw [eqF_refl_val]
        exact le_top
      rw [adjF_self] at this
      exact e.2 (le_bot_iff.mp this)

/-! ## `OCA` -/

theorem oca_core (v : Fin 4 → sys.Name) {q : PO} (h : Hyp q (v 1) (v 2) (v 3))
    (hw : sys.atomic.EqF q (v 0) omegaN) : sys.Forces v q Sent.ocaConcl := by
  rw [Sent.ocaConcl, SymmetricSystem.Forces, ForcingQuotient.AtomicData.forceFormula_disj]
  intro c hc
  by_cases hA : ∃ d : PO, d ≤ c ∧ ∃ E : ℕ → CCode, (∀ j, UnaryColor (E j)) ∧
      CovBy (v 1) (v 2) (v 3) d E
  · obtain ⟨d, hd, E, hE, hcov⟩ := hA
    exact ⟨d, hd, Or.inr (cover_case v h hw (hd.trans hc) E hE hcov)⟩
  · obtain ⟨d, hd, C, hC⟩ := clique_case v h hw hc
      (fun d hd E hE hcov => hA ⟨d, hd, E, hE, hcov⟩)
    refine ⟨d, hd, Or.inl ?_⟩
    rw [ForcingQuotient.AtomicData.forceFormula_ex]
    intro e he
    exact ⟨e, le_rfl, C, sys.atomic.forceFormula_mono he hC⟩

end

end OF

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames Fn OF in
/-- `OCA` is forced. -/
theorem forces_OCA (p : PO) : sys.Forces Fin.elim0 p Sent.OCA := by
  simp only [Sent.OCA, SymmetricSystem.Forces, sys.atomic.forceFormula_all sys.atomic_regular,
    sys.atomic.forceFormula_imp sys.atomic_regular, ForcingQuotient.AtomicData.forceFormula_conj]
  intro w q1 hq1 hw R q2 hq2 hR X q3 hq3 hX U q4 hq4 hU
  have hw1 : sys.atomic.EqF q1 w omegaN := (Fn.forces_isOmega_iff _ q1 0).mp hw
  have hw2 : sys.atomic.EqF q2 w omegaN := sys.atomic.eq_mono hq2 hw1
  have hw3 : sys.atomic.EqF q3 w omegaN := sys.atomic.eq_mono hq3 hw2
  have hw4 : sys.atomic.EqF q4 w omegaN := sys.atomic.eq_mono hq4 hw3
  let V : Fin 4 → sys.Name := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 w) R) X) U
  have hdlo := isDLO_of_forces (Fin.snoc (Fin.snoc Fin.elim0 w) R) q2 1 0 hR hw2
  have hcut := cut_of_forces (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 w) R) X) q3 2 0 1 hX hw3
  have hyp : Hyp q4 R X U :=
    { dlo := isDLO_mono (PO.le_def.mp (hq4.trans hq3)) hdlo
      sub := fun x r hr hx => (hcut x).1 r (hr.trans hq4) hx
      cut := fun x => isCut_mono (inf_le_inf_right _ (PO.le_def.mp hq4)) (hcut x).2
      pairs := fun x y => Uv_le_of_forces V q4 3 2 hU.1 x y
      isOpen := fun x y => open_of_forces V q4 3 2 0 1 hU.2 hw4 x y }
  exact oca_core V hyp hw4

end OCA
