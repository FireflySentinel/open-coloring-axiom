import OCA.Final.Basics
import OCA.Final.OCAOrder

/-!
# The hypotheses of `OCA` as Boolean values

For names `R` (an order on `ω`), `X` (a set of reals), `U` (an open graph on `X`), the forced
hypotheses of the sentence `Sent.OCA` are translated into inequalities in `RO ℙ` between the values

* `Lv x k = ⟦k ∈ x⟧`, `Rv R a b = ⟦a R b⟧`, `Xv X x = ⟦x ∈ X⟧`, `Ev x y = ⟦x = y⟧`,
  `Uv U x y = ⟦{x, y} ∈ U⟧`, `IvN R x a b = ⟦a < x < b⟧`,
* `PGv R X U a b c d = ⟦∀ x, y ∈ X, x ≠ y, x ∈ (a, b), y ∈ (c, d) → {x, y} ∈ U⟧`,

so that the order-theoretic core `OCA.Final.OCAOrder` applies.
-/

namespace OCA

namespace OF

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames Tk Fn
open OAI.PartitionConsistency.SetForcingNames.SymmetricSystem (Forces)
open scoped symmDiff

noncomputable section

/-! ## Values -/

/-- `⟦a ∈ b⟧`. -/
def memV (a b : sys.Name) : RO PP := bval ![a, b] (Formula.mem 0 1)

/-- `⟦a = b⟧`. -/
def eqV (a b : sys.Name) : RO PP := bval ![a, b] (Formula.equal 0 1)

theorem memF_iff_le {p : PO} {a b : sys.Name} : sys.atomic.MemF p a b ↔ p.1 ≤ memV a b :=
  forces_iff_le_bval (v := ![a, b]) (φ := Formula.mem 0 1)

theorem eqF_iff_le {p : PO} {a b : sys.Name} : sys.atomic.EqF p a b ↔ p.1 ≤ eqV a b :=
  forces_iff_le_bval (v := ![a, b]) (φ := Formula.equal 0 1)

/-- `⟦k ∈ x⟧`. -/
def Lv (x : sys.Name) (k : ℕ) : RO PP := memV (natN k) x

/-- `⟦a R b⟧`. -/
def Rv (R : sys.Name) (a b : ℕ) : RO PP := appV R (natN a) (natN b)

/-- `⟦x ∈ X⟧`. -/
def Xv (X x : sys.Name) : RO PP := memV x X

/-- `⟦{x, y} ∈ U⟧`. -/
def Uv (U x y : sys.Name) : RO PP := bval ![U, x, y] (Sent.edgeU 0 1 2)

/-- `⟦a < x < b⟧`. -/
def IvN (R x : sys.Name) (a b : ℕ) : RO PP := OrdCore.Iv (Rv R) (Lv x) a b

/-- `⟦every two distinct points of `X` in `(a, b)` and `(c, d)` are `U`-adjacent⟧`. -/
def PGv (R X U : sys.Name) (a b c d : ℕ) : RO PP :=
  ⨅ (x : sys.Name) (y : sys.Name),
    (Xv X x ⊓ Xv X y ⊓ IvN R x a b ⊓ IvN R y c d ⊓ (eqV x y)ᶜ) ⇨ Uv U x y

theorem app_iff_le_Rv {p : PO} {R : sys.Name} {a b : ℕ} :
    App p R (natN a) (natN b) ↔ p.1 ≤ Rv R a b := app_iff_le_appV

/-! ## The order `R` -/

theorem natN_memF_of_eq {p : PO} {w : sys.Name} (hw : sys.atomic.EqF p w omegaN) (k : ℕ)
    (q : PO) (hq : q ≤ p) : sys.atomic.MemF q (natN k) w :=
  (memF_congr_right (sys.atomic.eq_mono hq hw)).mpr (natN_memF_omegaN k q)

/-- Members of a name forced equal to `ω` are densely natural numbers. -/
theorem exists_natN_of_memF {p : PO} {w x : sys.Name} (hw : sys.atomic.EqF p w omegaN)
    {q : PO} (hq : q ≤ p) (hx : sys.atomic.MemF q x w) :
    ∀ r, r ≤ q → ∃ s, s ≤ r ∧ ∃ k : ℕ, sys.atomic.EqF s x (natN k) :=
  memF_omegaN.mp ((memF_congr_right (sys.atomic.eq_mono hq hw)).mp hx)

theorem isDLO_of_forces {n} (v : Fin n → sys.Name) (p : PO) (r w : Fin n)
    (h : sys.Forces v p (Sent.DLO r w)) (hw : sys.atomic.EqF p (v w) omegaN) :
    OrdCore.IsDLO p.1 (Rv (v r)) := by
  have hmem := natN_memF_of_eq hw
  simp only [Sent.DLO, SymmetricSystem.Forces, sys.atomic.forceFormula_rename sys.atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_conj] at h
  obtain ⟨hirr, htrans, htot, hdense, hmax, hmin⟩ := h
  -- the clauses, at natural numbers
  have Irr : ∀ (a : ℕ) (q : PO), q ≤ p → ¬ App q (v r) (natN a) (natN a) := by
    intro a q hq happ
    have hn := (forces_bAll _ _ _ _).mp hirr (natN a) q hq (hmem a q hq)
    rw [SymmetricSystem.Forces, sys.atomic.forceFormula_neg sys.atomic_regular] at hn
    exact hn q le_rfl ((forces_edge _ q 0 2 2).mpr happ)
  have Trans : ∀ (a b c : ℕ) (q : PO), q ≤ p → App q (v r) (natN a) (natN b) →
      App q (v r) (natN b) (natN c) → App q (v r) (natN a) (natN c) := by
    intro a b c q hq hab hbc
    have h1 := (forces_bAll _ _ _ _).mp ((forces_bAll _ _ _ _).mp
      ((forces_bAll _ _ _ _).mp htrans (natN a) q hq (hmem a q hq)) (natN b) q le_rfl
        (hmem b q hq)) (natN c) q le_rfl (hmem c q hq)
    rw [SymmetricSystem.Forces, sys.atomic.forceFormula_imp sys.atomic_regular] at h1
    exact (forces_edge _ q 0 2 4).mp
      (h1 q le_rfl ⟨(forces_edge _ q 0 2 3).mpr hab, (forces_edge _ q 0 3 4).mpr hbc⟩)
  have Tot : ∀ (a b : ℕ) (q : PO), q ≤ p → ∀ s, s ≤ q → ∃ t, t ≤ s ∧
      (sys.atomic.EqF t (natN a) (natN b) ∨ App t (v r) (natN a) (natN b) ∨
        App t (v r) (natN b) (natN a)) := by
    intro a b q hq s hs
    have h1 := (forces_bAll _ _ _ _).mp ((forces_bAll _ _ _ _).mp htot (natN a) q hq
      (hmem a q hq)) (natN b) q le_rfl (hmem b q hq)
    rw [SymmetricSystem.Forces, ForcingQuotient.AtomicData.forceFormula_disj] at h1
    obtain ⟨t, ht, h2 | h2⟩ := h1 s hs
    · exact ⟨t, ht, Or.inl h2⟩
    · rw [ForcingQuotient.AtomicData.forceFormula_disj] at h2
      obtain ⟨t', ht', h3 | h3⟩ := h2 t le_rfl
      · exact ⟨t', ht'.trans ht, Or.inr (Or.inl ((forces_edge _ t' 0 2 3).mp h3))⟩
      · exact ⟨t', ht'.trans ht, Or.inr (Or.inr ((forces_edge _ t' 0 3 2).mp h3))⟩
  have Dense : ∀ (a b : ℕ) (q : PO), q ≤ p → App q (v r) (natN a) (natN b) →
      ∀ s, s ≤ q → ∃ t, t ≤ s ∧ ∃ z : sys.Name, sys.atomic.MemF t z (v w) ∧
        App t (v r) (natN a) z ∧ App t (v r) z (natN b) := by
    intro a b q hq hab s hs
    have h1 := (forces_bAll _ _ _ _).mp ((forces_bAll _ _ _ _).mp hdense (natN a) q hq
      (hmem a q hq)) (natN b) q le_rfl (hmem b q hq)
    rw [SymmetricSystem.Forces, sys.atomic.forceFormula_imp sys.atomic_regular] at h1
    obtain ⟨t, ht, z, hz, hzf⟩ := (forces_bEx _ _ _ _).mp
      (h1 q le_rfl ((forces_edge _ q 0 2 3).mpr hab)) s hs
    exact ⟨t, ht, z, hz, (forces_edge _ t 0 2 4).mp hzf.1, (forces_edge _ t 0 4 3).mp hzf.2⟩
  have Max : ∀ (a : ℕ) (q : PO), q ≤ p → ∀ s, s ≤ q → ∃ t, t ≤ s ∧ ∃ z : sys.Name,
      sys.atomic.MemF t z (v w) ∧ App t (v r) (natN a) z := by
    intro a q hq s hs
    obtain ⟨t, ht, z, hz, hzf⟩ := (forces_bEx _ _ _ _).mp
      ((forces_bAll _ _ _ _).mp hmax (natN a) q hq (hmem a q hq)) s hs
    exact ⟨t, ht, z, hz, (forces_edge _ t 0 2 3).mp hzf⟩
  have Min : ∀ (a : ℕ) (q : PO), q ≤ p → ∀ s, s ≤ q → ∃ t, t ≤ s ∧ ∃ z : sys.Name,
      sys.atomic.MemF t z (v w) ∧ App t (v r) z (natN a) := by
    intro a q hq s hs
    obtain ⟨t, ht, z, hz, hzf⟩ := (forces_bEx _ _ _ _).mp
      ((forces_bAll _ _ _ _).mp hmin (natN a) q hq (hmem a q hq)) s hs
    exact ⟨t, ht, z, hz, (forces_edge _ t 0 3 2).mp hzf⟩
  -- natural-number witnesses
  have nat_of : ∀ {t : PO} {z : sys.Name}, t ≤ p → sys.atomic.MemF t z (v w) →
      ∀ s, s ≤ t → ∃ u, u ≤ s ∧ ∃ k : ℕ, sys.atomic.EqF u z (natN k) :=
    fun ht hz => exists_natN_of_memF hw ht hz
  refine ⟨fun a => ?_, fun a b c => ?_, fun a b hab => ?_, fun a b => ?_, fun a => ?_,
    fun a => ?_⟩
  · by_contra hne
    let d : PO := ⟨_, hne⟩
    exact Irr a d (PO.le_def.mpr inf_le_right)
      ((app_iff_le_Rv (R := v r) (a := a) (b := a)).mpr inf_le_left)
  · apply ro_le_of_forall
    intro d hd
    have hdp : d ≤ p := PO.le_def.mpr (le_trans hd inf_le_right)
    exact (app_iff_le_Rv (R := v r) (a := a) (b := c)).mp (Trans a b c d hdp
      ((app_iff_le_Rv (R := v r) (a := a) (b := b)).mpr (le_trans hd (le_trans inf_le_left inf_le_left)))
      ((app_iff_le_Rv (R := v r) (a := b) (b := c)).mpr (le_trans hd (le_trans inf_le_left inf_le_right))))
  · apply ro_le_of_forall
    intro d hd
    have hdp : d ≤ p := PO.le_def.mpr hd
    apply PO.le_of_dense
    intro e he
    obtain ⟨t, ht, h1 | h1 | h1⟩ := Tot a b d hdp e he
    · exact absurd (Nat.cast_inj.mp (eqF_ordN_iff.mp h1)) hab
    · exact ⟨t, ht, le_sup_of_le_left ((app_iff_le_Rv (R := v r) (a := a) (b := b)).mp h1)⟩
    · exact ⟨t, ht, le_sup_of_le_right ((app_iff_le_Rv (R := v r) (a := b) (b := a)).mp h1)⟩
  · apply ro_le_of_forall
    intro d hd
    have hdp : d ≤ p := PO.le_def.mpr (le_trans hd inf_le_right)
    apply le_iSup_iff_dense.mpr
    intro e he
    obtain ⟨t, ht, z, hz, h1, h2⟩ := Dense a b d hdp
      ((app_iff_le_Rv (R := v r) (a := a) (b := b)).mpr (le_trans hd inf_le_left)) e he
    obtain ⟨u, hu, k, hk⟩ := nat_of (ht.trans (he.trans hdp)) hz t le_rfl
    refine ⟨u, hu.trans ht, k, le_inf ?_ ?_⟩
    · exact (app_iff_le_Rv (R := v r) (a := a) (b := k)).mp
        ((app_congr (sys.atomic.eq_refl _ _) (sys.atomic.eq_refl _ _) hk).mp (app_mono hu h1))
    · exact (app_iff_le_Rv (R := v r) (a := k) (b := b)).mp
        ((app_congr (sys.atomic.eq_refl _ _) hk (sys.atomic.eq_refl _ _)).mp (app_mono hu h2))
  · apply ro_le_of_forall
    intro d hd
    have hdp : d ≤ p := PO.le_def.mpr hd
    apply le_iSup_iff_dense.mpr
    intro e he
    obtain ⟨t, ht, z, hz, h1⟩ := Max a d hdp e he
    obtain ⟨u, hu, k, hk⟩ := nat_of (ht.trans (he.trans hdp)) hz t le_rfl
    exact ⟨u, hu.trans ht, k, (app_iff_le_Rv (R := v r) (a := a) (b := k)).mp
      ((app_congr (sys.atomic.eq_refl _ _) (sys.atomic.eq_refl _ _) hk).mp (app_mono hu h1))⟩
  · apply ro_le_of_forall
    intro d hd
    have hdp : d ≤ p := PO.le_def.mpr hd
    apply le_iSup_iff_dense.mpr
    intro e he
    obtain ⟨t, ht, z, hz, h1⟩ := Min a d hdp e he
    obtain ⟨u, hu, k, hk⟩ := nat_of (ht.trans (he.trans hdp)) hz t le_rfl
    exact ⟨u, hu.trans ht, k, (app_iff_le_Rv (R := v r) (a := k) (b := a)).mp
      ((app_congr (sys.atomic.eq_refl _ _) hk (sys.atomic.eq_refl _ _)).mp (app_mono hu h1))⟩

/-! ## Cuts -/

theorem cut_of_forces {n} (v : Fin n → sys.Name) (p : PO) (X w R : Fin n)
    (h : sys.Forces v p (Sent.realsSub X w R)) (hw : sys.atomic.EqF p (v w) omegaN)
    (x : sys.Name) :
    (∀ q, q ≤ p → sys.atomic.MemF q x (v X) → sys.SubsetF q x omegaN) ∧
    OrdCore.IsCut (p.1 ⊓ Xv (v X) x) (Rv (v R)) (Lv x) := by
  have hmem := natN_memF_of_eq hw
  simp only [Sent.realsSub, SymmetricSystem.Forces,
    sys.atomic.forceFormula_rename sys.atomic_regular] at h
  have hc : ∀ q, q ≤ p → sys.atomic.MemF q x (v X) →
      sys.atomic.ForceFormula (Fin.snoc (v ∘ ![X, w, R]) x ∘ ![3, 1, 2]) q Sent.cutBody := by
    intro q hq hx
    have h1 := (forces_bAll _ _ _ _).mp h x q hq hx
    rw [Sent.cut, SymmetricSystem.Forces, sys.atomic.forceFormula_rename sys.atomic_regular] at h1
    exact h1
  have Sub : ∀ q, q ≤ p → sys.atomic.MemF q x (v X) → sys.SubsetF q x omegaN :=
    fun q hq hx => (sys.subset_congr (sys.atomic.eq_refl q x) (sys.atomic.eq_mono hq hw)).mp
      ((sys.forces_subset _ _ 0 1).mp (hc q hq hx).1)
  have Down : ∀ (k l : ℕ) (q : PO), q ≤ p → sys.atomic.MemF q x (v X) →
      sys.atomic.MemF q (natN k) x → App q (v R) (natN l) (natN k) →
      sys.atomic.MemF q (natN l) x := by
    intro k l q hq hx hk hlk
    have h1 := (forces_bAll _ _ _ _).mp ((forces_bAll _ _ _ _).mp (hc q hq hx).2.2.2.1 (natN k)
      q le_rfl hk) (natN l) q le_rfl (hmem l q hq)
    rw [SymmetricSystem.Forces, sys.atomic.forceFormula_imp sys.atomic_regular] at h1
    exact h1 q le_rfl ((forces_edge _ q 2 4 3).mpr hlk)
  have NoMax : ∀ (k : ℕ) (q : PO), q ≤ p → sys.atomic.MemF q x (v X) →
      sys.atomic.MemF q (natN k) x → ∀ s, s ≤ q → ∃ t, t ≤ s ∧ ∃ l : ℕ,
        sys.atomic.MemF t (natN l) x ∧ App t (v R) (natN k) (natN l) := by
    intro k q hq hx hk s hs
    obtain ⟨t, ht, z, hz, hzf⟩ := (forces_bEx _ _ _ _).mp ((forces_bAll _ _ _ _).mp
      (hc q hq hx).2.2.2.2 (natN k) q le_rfl hk) s hs
    have hzw : sys.atomic.MemF t z omegaN := Sub q hq hx z t (ht.trans hs) hz
    obtain ⟨u, hu, l, hl⟩ := memF_omegaN.mp hzw t le_rfl
    exact ⟨u, hu.trans ht, l, (memF_congr_left hl).mp (sys.atomic.mem_mono hu hz),
      (app_congr (sys.atomic.eq_refl _ _) (sys.atomic.eq_refl _ _) hl).mp
        (app_mono hu ((forces_edge _ t 2 3 4).mp hzf))⟩
  refine ⟨Sub, fun k l => ?_, fun k => ?_⟩
  · apply ro_le_of_forall
    intro d hd
    have hdp : d ≤ p := PO.le_def.mpr (le_trans hd (le_trans inf_le_right inf_le_left))
    have hx : sys.atomic.MemF d x (v X) :=
      memF_iff_le.mpr (le_trans hd (le_trans inf_le_right inf_le_right))
    exact memF_iff_le.mp (Down k l d hdp hx
      (memF_iff_le.mpr (le_trans hd (le_trans inf_le_left inf_le_left)))
      ((app_iff_le_Rv (R := v R) (a := l) (b := k)).mpr
        (le_trans hd (le_trans inf_le_left inf_le_right))))
  · apply ro_le_of_forall
    intro d hd
    have hdp : d ≤ p := PO.le_def.mpr (le_trans hd (le_trans inf_le_right inf_le_left))
    have hx : sys.atomic.MemF d x (v X) :=
      memF_iff_le.mpr (le_trans hd (le_trans inf_le_right inf_le_right))
    apply le_iSup_iff_dense.mpr
    intro e he
    obtain ⟨t, ht, l, hl, hkl⟩ := NoMax k d hdp hx (memF_iff_le.mpr (le_trans hd inf_le_left)) e he
    exact ⟨t, ht, l, le_inf (memF_iff_le.mp hl)
      ((app_iff_le_Rv (R := v R) (a := k) (b := l)).mp hkl)⟩

/-! ## Equality of reals -/

theorem eqV_comm (x y : sys.Name) : eqV x y = eqV y x := by
  apply le_antisymm <;> apply ro_le_of_forall <;> intro d hd <;>
    exact eqF_iff_le.mp (sys.atomic.eq_symm (eqF_iff_le.mpr hd))

theorem eqV_inf_Lv_le (x y : sys.Name) (k : ℕ) : eqV x y ⊓ Lv x k ≤ Lv y k := by
  apply ro_le_of_forall
  intro d hd
  exact memF_iff_le.mp ((memF_congr_right (eqF_iff_le.mpr (le_trans hd inf_le_left))).mp
    (memF_iff_le.mpr (le_trans hd inf_le_right)))

theorem eqV_le_bihimp (x y : sys.Name) : eqV x y ≤ ⨅ k, (Lv x k ⇔ Lv y k) := by
  refine le_iInf fun k => le_inf ?_ ?_
  · rw [le_himp_iff, eqV_comm]
    exact eqV_inf_Lv_le y x k
  · rw [le_himp_iff]
    exact eqV_inf_Lv_le x y k

/-- Two subsets of `ω` which are not equal differ at some natural number. -/
theorem compl_eqV_le {x y : sys.Name} {p : PO} (hx : sys.SubsetF p x omegaN)
    (hy : sys.SubsetF p y omegaN) :
    p.1 ⊓ (eqV x y)ᶜ ≤ (⨆ k, Lv x k ⊓ (Lv y k)ᶜ) ⊔ (⨆ k, Lv y k ⊓ (Lv x k)ᶜ) := by
  apply ro_le_of_forall
  intro d hd
  by_contra hne
  have hne' : d.1 ⊓ ((⨆ k, Lv x k ⊓ (Lv y k)ᶜ) ⊔ (⨆ k, Lv y k ⊓ (Lv x k)ᶜ))ᶜ ≠ ⊥ := by
    intro h0
    apply hne
    rw [← sdiff_eq, sdiff_eq_bot_iff] at h0
    exact h0
  let e : PO := ⟨_, hne'⟩
  have hed : e ≤ d := PO.le_def.mpr inf_le_left
  have hep : e ≤ p := PO.le_def.mpr (le_trans inf_le_left (le_trans hd inf_le_left))
  have key : ∀ {a b : sys.Name}, sys.SubsetF p a omegaN →
      e.1 ≤ (⨆ k, Lv a k ⊓ (Lv b k)ᶜ)ᶜ → sys.SubsetF e a b := by
    intro a b ha hab ν q hq hν
    apply memF_of_dense
    intro r hr
    obtain ⟨s, hs, k, hk⟩ := memF_omegaN.mp (ha ν q (hq.trans hep) hν) r hr
    refine ⟨s, hs, (memF_congr_left hk).mpr ?_⟩
    have hsk : s.1 ≤ Lv a k :=
      memF_iff_le.mp ((memF_congr_left hk).mp (sys.atomic.mem_mono (hs.trans hr) hν))
    have hs2 : s.1 ≤ (Lv a k ⊓ (Lv b k)ᶜ)ᶜ :=
      le_trans (PO.le_def.mp (hs.trans (hr.trans hq)))
        (le_trans hab (compl_le_compl (le_iSup (fun k => Lv a k ⊓ (Lv b k)ᶜ) k)))
    rw [compl_inf, compl_compl] at hs2
    apply memF_iff_le.mpr
    have : s.1 ≤ (Lv a k)ᶜ ⊔ Lv b k := hs2
    calc s.1 ≤ Lv a k ⊓ ((Lv a k)ᶜ ⊔ Lv b k) := le_inf hsk this
      _ ≤ Lv b k := by rw [inf_sup_left, inf_compl_eq_bot, bot_sup_eq]; exact inf_le_right
  have h1 : e.1 ≤ ((⨆ k, Lv x k ⊓ (Lv y k)ᶜ) ⊔ (⨆ k, Lv y k ⊓ (Lv x k)ᶜ))ᶜ := inf_le_right
  rw [compl_sup] at h1
  have hxy := key hx (le_trans h1 inf_le_left)
  have hyx := key hy (le_trans h1 inf_le_right)
  have heq : sys.atomic.EqF e x y := sys.eq_of_same_members fun ν q hq =>
    ⟨hxy ν q hq, hyx ν q hq⟩
  have h2 : e.1 ≤ eqV x y ⊓ (eqV x y)ᶜ :=
    le_inf (eqF_iff_le.mp heq) (le_trans (PO.le_def.mp hed) (le_trans hd inf_le_right))
  rw [inf_compl_eq_bot] at h2
  exact e.2 (le_bot_iff.mp h2)

/-! ## Edges of `U` -/

theorem forces_edgeU_iff {n} (v : Fin n → sys.Name) (p : PO) (U x y : Fin n) :
    sys.Forces v p (Sent.edgeU U x y) ↔ sys.atomic.MemF p ((v x).pair (v y)) (v U) := by
  simp only [Sent.edgeU, SymmetricSystem.Forces, sys.atomic.forceFormula_rename sys.atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_ex, ForcingQuotient.AtomicData.forceFormula_conj,
    ForcingQuotient.AtomicData.forceFormula_mem, forces_unorderedPair]
  constructor
  · intro h
    apply memF_of_dense
    intro q hq
    obtain ⟨r, hr, u, he, hm⟩ := h q hq
    exact ⟨r, hr, (memF_congr_left he).mp hm⟩
  · intro h q hq
    exact ⟨q, le_rfl, (v x).pair (v y), sys.atomic.eq_refl _ _, sys.atomic.mem_mono hq h⟩

theorem le_Uv_iff {p : PO} {U x y : sys.Name} :
    p.1 ≤ Uv U x y ↔ sys.atomic.MemF p (x.pair y) U :=
  (forces_iff_le_bval (v := ![U, x, y]) (φ := Sent.edgeU 0 1 2)).symm.trans
    (forces_edgeU_iff ![U, x, y] p 0 1 2)

theorem eqF_pair_comm (p : PO) (x y : sys.Name) : sys.atomic.EqF p (x.pair y) (y.pair x) := by
  apply sys.eq_of_same_members
  intro ν q _
  rw [sys.mem_pair, sys.mem_pair]
  constructor
  · intro h r hr
    obtain ⟨s, hs, h | h⟩ := h r hr
    · exact ⟨s, hs, Or.inr h⟩
    · exact ⟨s, hs, Or.inl h⟩
  · intro h r hr
    obtain ⟨s, hs, h | h⟩ := h r hr
    · exact ⟨s, hs, Or.inr h⟩
    · exact ⟨s, hs, Or.inl h⟩

theorem Uv_comm (U x y : sys.Name) : Uv U x y = Uv U y x := by
  apply le_antisymm <;> apply ro_le_of_forall <;> intro d hd
  · exact le_Uv_iff.mpr ((memF_congr_left (eqF_pair_comm d x y)).mp (le_Uv_iff.mp hd))
  · exact le_Uv_iff.mpr ((memF_congr_left (eqF_pair_comm d y x)).mp (le_Uv_iff.mp hd))

/-- Edges of `U ⊆ [X]²` join two different points of `X`. -/
theorem Uv_le_of_forces {n} (v : Fin n → sys.Name) (p : PO) (U X : Fin n)
    (h : sys.Forces v p (Sent.pairsSub U X)) (x y : sys.Name) :
    p.1 ⊓ Uv (v U) x y ≤ Xv (v X) x ⊓ Xv (v X) y ⊓ (eqV x y)ᶜ := by
  simp only [Sent.pairsSub, SymmetricSystem.Forces,
    sys.atomic.forceFormula_rename sys.atomic_regular] at h
  -- below `d`: the pair `{x, y}` is a pair `{a, b}` of different points of `X`
  have key : ∀ d : PO, d ≤ p → sys.atomic.MemF d (x.pair y) (v U) →
      ∀ e, e ≤ d → ∃ t, t ≤ e ∧ ∃ a b : sys.Name, sys.atomic.MemF t a (v X) ∧
        sys.atomic.MemF t b (v X) ∧ (∀ s, s ≤ t → ¬ sys.atomic.EqF s a b) ∧
        sys.atomic.EqF t (x.pair y) (a.pair b) := by
    intro d hd hm e he
    obtain ⟨r, hr, a, ha, hab⟩ := (forces_bEx _ _ _ _).mp
      ((forces_bAll _ _ _ _).mp h (x.pair y) d hd hm) e he
    obtain ⟨t, ht, b, hb, hbt⟩ := (forces_bEx _ _ _ _).mp hab r le_rfl
    have hbt' := hbt
    rw [SymmetricSystem.Forces, ForcingQuotient.AtomicData.forceFormula_conj,
      sys.atomic.forceFormula_neg sys.atomic_regular] at hbt'
    exact ⟨t, ht.trans hr, a, b, sys.atomic.mem_mono ht ha, hb, hbt'.1,
      (forces_unorderedPair _ t 2 3 4).mp hbt'.2⟩
  apply ro_le_of_forall
  intro d hd
  have hdp : d ≤ p := PO.le_def.mpr (le_trans hd inf_le_left)
  have hm : sys.atomic.MemF d (x.pair y) (v U) := le_Uv_iff.mp (le_trans hd inf_le_right)
  -- membership of the components
  have hcomp : ∀ z : sys.Name, sys.atomic.MemF d z (x.pair y) → sys.atomic.MemF d z (v X) := by
    intro z hz
    apply memF_of_dense
    intro e he
    obtain ⟨t, ht, a, b, ha, hb, -, hpe⟩ := key d hdp hm e he
    have hz' := (memF_congr_right hpe).mp (sys.atomic.mem_mono (ht.trans he) hz)
    obtain ⟨s, hs, h1 | h1⟩ := (sys.mem_pair a b z t).mp hz' t le_rfl
    · exact ⟨s, hs.trans ht, (memF_congr_left h1).mpr (sys.atomic.mem_mono hs ha)⟩
    · exact ⟨s, hs.trans ht, (memF_congr_left h1).mpr (sys.atomic.mem_mono hs hb)⟩
  refine le_inf (le_inf (memF_iff_le.mp (hcomp x (mem_pair_left d x y)))
    (memF_iff_le.mp (hcomp y (mem_pair_right d x y)))) ?_
  apply le_compl_iff_forall.mpr
  intro e he hxy
  have hxy' : sys.atomic.EqF e x y := eqF_iff_le.mpr hxy
  obtain ⟨t, ht, a, b, -, -, hne, hpe⟩ := key d hdp hm e he
  -- `{a, b} = {x, x}`, so `a = x = b`
  have hpe' : sys.atomic.EqF t (a.pair b) (x.pair x) :=
    sys.atomic.eq_trans (sys.atomic.eq_symm hpe)
      (eq_pair_congr (sys.atomic.eq_refl _ _) (sys.atomic.eq_symm (sys.atomic.eq_mono ht hxy')))
  have h1 := (mem_singleton t a x).mp ((memF_congr_right hpe').mp (mem_pair_left t a b))
  have h2 := (mem_singleton t b x).mp ((memF_congr_right hpe').mp (mem_pair_right t a b))
  exact hne t le_rfl (sys.atomic.eq_trans h1 (sys.atomic.eq_symm h2))

/-! ## Intervals -/

theorem forces_inIv_iff {n} (v : Fin n → sys.Name) (p : PO) (x a b w R : Fin n) (a' b' : ℕ)
    (hw : sys.atomic.EqF p (v w) omegaN) (ha : v a = natN a') (hb : v b = natN b') :
    sys.Forces v p (Sent.inIv x a b w R) ↔ p.1 ≤ IvN (v R) (v x) a' b' := by
  simp only [Sent.inIv, SymmetricSystem.Forces, sys.atomic.forceFormula_rename sys.atomic_regular]
  constructor
  · intro h
    refine le_inf ?_ ?_
    · have h1 : sys.atomic.MemF p (v a) (v x) := h.1
      rw [ha] at h1
      exact memF_iff_le.mp h1
    · apply le_iSup_iff_dense.mpr
      intro q hq
      obtain ⟨r, hr, e, he, hef⟩ := (forces_bEx _ _ _ _).mp h.2 q hq
      obtain ⟨s, hs, k, hk⟩ := exists_natN_of_memF hw (hr.trans hq) he r le_rfl
      have hef' := sys.atomic.forceFormula_mono hs hef
      rw [ForcingQuotient.AtomicData.forceFormula_conj,
        sys.atomic.forceFormula_neg sys.atomic_regular] at hef'
      refine ⟨s, hs.trans hr, k, le_inf ?_ ?_⟩
      · apply le_compl_iff_forall.mpr
        intro t ht hkt
        exact hef'.1 t ht ((memF_congr_left (sys.atomic.eq_mono ht hk)).mpr (memF_iff_le.mpr hkt))
      · have h2 : App s (v R) e (v b) := (forces_edge _ s 4 5 2).mp hef'.2
        rw [hb] at h2
        exact (app_iff_le_Rv (R := v R) (a := k) (b := b')).mp
          ((app_congr (sys.atomic.eq_refl _ _) hk (sys.atomic.eq_refl _ _)).mp h2)
  · intro h
    refine ⟨?_, ?_⟩
    · show sys.atomic.MemF p (v a) (v x)
      rw [ha]
      exact memF_iff_le.mpr (le_trans h inf_le_left)
    · apply (forces_bEx _ _ _ _).mpr
      intro q hq
      obtain ⟨r, hr, k, hk⟩ := le_iSup_iff_dense.mp (le_trans h inf_le_right) q hq
      refine ⟨r, hr, natN k, natN_memF_of_eq hw k r (hr.trans hq), ?_⟩
      show sys.atomic.ForceFormula _ r ((Formula.mem 5 0).neg.conj (SetLanguage.edge 4 5 2))
      rw [ForcingQuotient.AtomicData.forceFormula_conj,
        sys.atomic.forceFormula_neg sys.atomic_regular]
      refine ⟨fun t ht hkt => ?_, ?_⟩
      · exact (le_compl_iff_forall.mp (le_trans hk inf_le_left)) t ht (memF_iff_le.mp hkt)
      · apply (forces_edge _ r 4 5 2).mpr
        show App r (v R) (natN k) (v b)
        rw [hb]
        exact (app_iff_le_Rv (R := v R) (a := k) (b := b')).mpr (le_trans hk inf_le_right)

/-! ## Openness -/

/-- The universal part of the neighbourhood condition is `PGv`. -/
theorem le_PGv_of_forces (v : Fin 10 → sys.Name) (p : PO) (a b c d : ℕ)
    (hw : sys.atomic.EqF p (v 2) omegaN) (ha : v 6 = natN a) (hb : v 7 = natN b)
    (hc : v 8 = natN c) (hd : v 9 = natN d)
    (h : sys.Forces v p (Sent.bAll 1 (Sent.bAll 1
      (((Sent.inIv 10 6 7 2 3).conj ((Sent.inIv 11 8 9 2 3).conj (Formula.equal 10 11).neg)).imp
        (Sent.edgeU 0 10 11))))) :
    p.1 ≤ PGv (v 3) (v 1) (v 0) a b c d := by
  refine le_iInf₂ fun x y => ?_
  rw [le_himp_iff]
  apply ro_le_of_forall
  intro e he
  have hep : e ≤ p := PO.le_def.mpr (le_trans he inf_le_left)
  have hH : e.1 ≤ Xv (v 1) x ⊓ Xv (v 1) y ⊓ IvN (v 3) x a b ⊓ IvN (v 3) y c d ⊓ (eqV x y)ᶜ :=
    le_trans he inf_le_right
  have h2 := (forces_bAll _ _ _ _).mp ((forces_bAll _ _ _ _).mp h x e hep
    (memF_iff_le.mpr (le_trans hH (le_trans inf_le_left (le_trans inf_le_left
      (le_trans inf_le_left inf_le_left)))))) y e le_rfl
    (memF_iff_le.mpr (le_trans hH (le_trans inf_le_left (le_trans inf_le_left
      (le_trans inf_le_left inf_le_right)))))
  rw [SymmetricSystem.Forces, sys.atomic.forceFormula_imp sys.atomic_regular] at h2
  let V : Fin 12 → sys.Name := Fin.snoc (Fin.snoc v x) y
  have hw' : sys.atomic.EqF e (V 2) omegaN := sys.atomic.eq_mono hep hw
  refine le_Uv_iff.mpr ((forces_edgeU_iff V e 0 10 11).mp (h2 e le_rfl ⟨?_, ?_, ?_⟩))
  · exact (forces_inIv_iff V e 10 6 7 2 3 a b hw' ha hb).mpr
      (le_trans hH (le_trans inf_le_left (le_trans inf_le_left inf_le_right)))
  · exact (forces_inIv_iff V e 11 8 9 2 3 c d hw' hc hd).mpr
      (le_trans hH (le_trans inf_le_left inf_le_right))
  · intro t ht hxy
    exact (le_compl_iff_forall.mp (le_trans hH inf_le_right)) t ht (eqF_iff_le.mp hxy.1)

/-- `U` is open: every edge has a `PGv` rectangle around it. -/
theorem open_of_forces {n} (v : Fin n → sys.Name) (p : PO) (U X w R : Fin n)
    (h : sys.Forces v p (Sent.openIn U X w R)) (hw : sys.atomic.EqF p (v w) omegaN)
    (x y : sys.Name) :
    p.1 ⊓ Xv (v X) x ⊓ Xv (v X) y ⊓ Uv (v U) x y ≤
      ⨆ i : ℕ × ℕ × ℕ × ℕ, IvN (v R) x i.1 i.2.1 ⊓ IvN (v R) y i.2.2.1 i.2.2.2 ⊓
        PGv (v R) (v X) (v U) i.1 i.2.1 i.2.2.1 i.2.2.2 := by
  simp only [Sent.openIn, SymmetricSystem.Forces,
    sys.atomic.forceFormula_rename sys.atomic_regular] at h
  apply ro_le_of_forall
  intro dd hdd
  have hdp : dd ≤ p :=
    PO.le_def.mpr (le_trans hdd (le_trans inf_le_left (le_trans inf_le_left inf_le_left)))
  have hx : sys.atomic.MemF dd x (v X) :=
    memF_iff_le.mpr (le_trans hdd (le_trans inf_le_left (le_trans inf_le_left inf_le_right)))
  have hy : sys.atomic.MemF dd y (v X) :=
    memF_iff_le.mpr (le_trans hdd (le_trans inf_le_left inf_le_right))
  have he : sys.atomic.MemF dd (x.pair y) (v U) := le_Uv_iff.mp (le_trans hdd inf_le_right)
  have h2 := (forces_bAll _ _ _ _).mp ((forces_bAll _ _ _ _).mp h x dd hdp hx) y dd le_rfl hy
  rw [SymmetricSystem.Forces, sys.atomic.forceFormula_imp sys.atomic_regular] at h2
  have h3 := h2 dd le_rfl
    ((forces_edgeU_iff (Fin.snoc (Fin.snoc (v ∘ ![U, X, w, R]) x) y) dd 0 4 5).mpr he)
  apply le_iSup_iff_dense.mpr
  intro e0 he0
  have hw0 : ∀ q : PO, q ≤ dd → sys.atomic.EqF q (v w) omegaN :=
    fun q hq => sys.atomic.eq_mono (hq.trans hdp) hw
  obtain ⟨e1, he1, a0, ha0, h4⟩ := (forces_bEx _ _ _ _).mp h3 e0 he0
  obtain ⟨f1, hf1, ka, hka⟩ := exists_natN_of_memF (hw0 e1 (he1.trans he0)) le_rfl ha0 e1 le_rfl
  have h4' := (sys.forces_snoc_congr _ _ hka).mp (sys.atomic.forceFormula_mono hf1 h4)
  obtain ⟨e2, he2, b0, hb0, h5⟩ := (forces_bEx _ _ _ _).mp h4' f1 le_rfl
  have hle2 : e2 ≤ dd := he2.trans (hf1.trans (he1.trans he0))
  obtain ⟨f2, hf2, kb, hkb⟩ := exists_natN_of_memF (hw0 e2 hle2) le_rfl hb0 e2 le_rfl
  have h5' := (sys.forces_snoc_congr _ _ hkb).mp (sys.atomic.forceFormula_mono hf2 h5)
  obtain ⟨e3, he3, c0, hc0, h6⟩ := (forces_bEx _ _ _ _).mp h5' f2 le_rfl
  have hle3 : e3 ≤ dd := he3.trans (hf2.trans hle2)
  obtain ⟨f3, hf3, kc, hkc⟩ := exists_natN_of_memF (hw0 e3 hle3) le_rfl hc0 e3 le_rfl
  have h6' := (sys.forces_snoc_congr _ _ hkc).mp (sys.atomic.forceFormula_mono hf3 h6)
  obtain ⟨e4, he4, d0, hd0, h7⟩ := (forces_bEx _ _ _ _).mp h6' f3 le_rfl
  have hle4 : e4 ≤ dd := he4.trans (hf3.trans hle3)
  obtain ⟨t, ht, kd, hkd⟩ := exists_natN_of_memF (hw0 e4 hle4) le_rfl hd0 e4 le_rfl
  have h7' := (sys.forces_snoc_congr _ _ hkd).mp (sys.atomic.forceFormula_mono ht h7)
  have hwt : sys.atomic.EqF t (v w) omegaN := hw0 t (ht.trans hle4)
  refine ⟨t, ht.trans (he4.trans (hf3.trans (he3.trans (hf2.trans (he2.trans
    (hf1.trans he1)))))), (ka, kb, kc, kd), ?_⟩
  let V : Fin 10 → sys.Name := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
    (v ∘ ![U, X, w, R]) x) y) (natN ka)) (natN kb)) (natN kc)) (natN kd)
  have hn : sys.Forces V t Sent.nbhd := h7'
  rw [Sent.nbhd, SymmetricSystem.Forces, ForcingQuotient.AtomicData.forceFormula_conj,
    ForcingQuotient.AtomicData.forceFormula_conj] at hn
  have hwV : sys.atomic.EqF t (V 2) omegaN := hwt
  refine le_inf (le_inf ?_ ?_) ?_
  · exact (forces_inIv_iff V t 4 6 7 2 3 ka kb hwV rfl rfl).mp hn.1
  · exact (forces_inIv_iff V t 5 8 9 2 3 kc kd hwV rfl rfl).mp hn.2.1
  · exact le_PGv_of_forces V t ka kb kc kd hwV rfl rfl rfl rfl hn.2.2

end

end OF

end OCA
