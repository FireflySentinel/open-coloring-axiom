import OCA.Final.Basics
import OCA.Final.ChainCond
import OCA.Final.Cohen
import OCA.Final.TwoStepFinal

/-!
# `2^ℵ₀ > ℵ₂` in the final model (PROOF.md §7, last paragraph)

Witnesses for `ω ≺ x ≺ y ≺ 𝒫(ω)`: `x = ω₁` and `y = θ` (check names of the ground ordinals).

* `ω ↪ ω₁ ↪ θ`: graphs of the ground inclusions;
* `θ ↪ 𝒫(ω)`: `ξ ↦ c_{{ξ}}`, the Cohen reals of the layer `0` at the nodes `cohen {ξ}`, which are
  pairwise distinct;
* no injection `ω₁ → ω`: `ω₁` is preserved;
* no injection `θ → ω₁` and no injection `𝒫(ω) → θ`: from an injection one gets Boolean values
  `⟦g(x_k) = l⟧`, total in `k` and injective in `k` for fixed `l`, and the `θ`-chain condition of
  `ℙ` bounds the number of `k` (`card_lt_of_values`, `card_le_of_values`): fewer than `θ` when the
  range has size `ℵ₁ < θ`, at most `θ` when the range is `θ`; but there are `θ` ordinals below `θ`
  and `2^θ > θ` Cohen reals.
-/

namespace OCA

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames Tk Fn
open OAI.PartitionConsistency.SetForcingNames.SymmetricSystem (Forces)
open Cardinal
open scoped symmDiff

noncomputable section

namespace Cont

/-! ## `ω₁` is preserved -/

/-- There is no injection of an uncountable ground set into `ω`, in Boolean-value form. -/
theorem omega1_values {K : Type} (hK : ¬ (Set.univ : Set K).Countable) (v : K → ℕ → RO PP)
    {b : RO PP} (hb : b ≠ ⊥) (htot : ∀ k, b ≤ ⨆ l, v k l)
    (hinj : ∀ l k k', k ≠ k' → v k l ⊓ v k' l ⊓ b = ⊥) : False := by
  have hle : #Om1 ≤ #K := by
    have hK' : ¬ #K ≤ ℵ₀ := by
      rw [← mk_univ, le_aleph0_iff_set_countable]
      exact hK
    rw [Om1.mk_eq]
    exact not_lt.mp fun h => hK' (Cardinal.lt_aleph_one_iff.mp h)
  obtain ⟨e⟩ := hle
  refine omega1_Q (fun _ => ⊤) (fun ξ n => v (e ξ) n) hb ?_ (fun ξ => le_trans inf_le_left (htot _))
    (fun n ξ ξ' h => hinj n (e ξ) (e ξ') (fun h' => h (e.injective h')))
  refine le_iInf fun β => ?_
  obtain ⟨k, hk⟩ := Om1.exists_gt (Set.countable_singleton β)
  exact le_trans le_top (le_iSup₂_of_le (f := fun (ξ : Om1) (_ : β < ξ) => (⊤ : RO PP)) k
    (hk β rfl) le_rfl)

/-! ## Ordinals below `o` as a type -/

/-- The ordinal of an element of `o.ToType`. -/
def toOrd {o : Ordinal.{0}} (ξ : o.ToType) : Ordinal.{0} := (Ordinal.ToType.mk.symm ξ).1

theorem toOrd_lt {o : Ordinal.{0}} (ξ : o.ToType) : toOrd ξ < o := (Ordinal.ToType.mk.symm ξ).2

theorem toOrd_injective {o : Ordinal.{0}} : Function.Injective (toOrd (o := o)) :=
  fun a b h => Ordinal.ToType.mk.symm.injective (Subtype.ext h)

theorem exists_toOrd {o a : Ordinal.{0}} (h : a < o) : ∃ ξ : o.ToType, toOrd ξ = a :=
  ⟨Ordinal.ToType.mk ⟨a, h⟩, by simp [toOrd]⟩

/-- `ω₁` and `θ` as ordinals. -/
abbrev ω1o : Ordinal.{0} := (aleph 1).ord
abbrev θo : Ordinal.{0} := θc.ord

theorem omega0_le_ω1o : Ordinal.omega0 ≤ ω1o := by
  rw [← Cardinal.ord_aleph0]
  exact Cardinal.ord_le_ord.mpr (aleph0_le_aleph 1)

theorem aleph1_lt_θc : aleph 1 < θc :=
  lt_of_le_of_lt (by rw [μc, mk_set_nat]; exact aleph_one_le_continuum) CC.μc_lt_θc

theorem ω1o_le_θo : ω1o ≤ θo := Cardinal.ord_le_ord.mpr aleph1_lt_θc.le

theorem mk_ω1 : #(ω1o.ToType) = aleph 1 := by rw [mk_toType, card_ord]

theorem mk_θ : #(θo.ToType) = θc := by rw [mk_toType, card_ord]

/-! ## Reals from Boolean values -/

/-- The name of the subset `{n | A n}` of `ω`. -/
def realN (A : ℕ → RO PP) : sys.Name :=
  coll (fun n : ULift.{1} ℕ => natN n.down) (fun n c => c.1 ≤ A n.down)

theorem memF_realN {A : ℕ → RO PP} {p : PO} {ν : sys.Name} :
    sys.atomic.MemF p ν (realN A) ↔
      ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ n, r.1 ≤ A n ∧ sys.atomic.EqF r ν (natN n) := by
  rw [realN, mem_coll_of_down (fun n : ULift.{1} ℕ => natN n.down) (fun n c => c.1 ≤ A n.down)
    (fun _ _ _ h hba => le_trans (PO.le_def.mp hba) h)]
  constructor
  · intro h q hq
    obtain ⟨r, hr, n, h1, h2⟩ := h q hq
    exact ⟨r, hr, n.down, h1, h2⟩
  · intro h q hq
    obtain ⟨r, hr, n, h1, h2⟩ := h q hq
    exact ⟨r, hr, ⟨n⟩, h1, h2⟩

theorem natN_memF_realN_iff {A : ℕ → RO PP} {p : PO} {k : ℕ} :
    sys.atomic.MemF p (natN k) (realN A) ↔ p.1 ≤ A k := by
  rw [memF_realN]
  constructor
  · intro h
    apply PO.le_of_dense
    intro c hc
    obtain ⟨r, hr, n, h1, h2⟩ := h c hc
    have hnk : (k : Ordinal.{0}) = n := eqF_ordN_iff.mp h2
    rw [Nat.cast_inj.mp hnk]
    exact ⟨r, hr, h1⟩
  · intro h q hq
    exact ⟨q, le_rfl, k, le_trans (PO.le_def.mp hq) h, sys.atomic.eq_refl _ _⟩

theorem realN_subset_omegaN (A : ℕ → RO PP) (p : PO) : sys.SubsetF p (realN A) omegaN := by
  intro ν q _ hν
  apply memF_of_dense
  intro r hr
  obtain ⟨s, hs, n, -, he⟩ := memF_realN.mp hν r hr
  exact ⟨s, hs, (memF_congr_left he).mpr (natN_memF_omegaN n s)⟩

theorem not_eqF_realN {A B : ℕ → RO PP} (h : ⨅ n, (A n ⇔ B n) = ⊥) (p : PO) :
    ¬ sys.atomic.EqF p (realN A) (realN B) := by
  intro he
  have key : ∀ {A B : ℕ → RO PP}, sys.atomic.EqF p (realN A) (realN B) → ∀ n, p.1 ≤ A n ⇨ B n := by
    intro A B he n
    rw [le_himp_iff]
    by_cases h0 : p.1 ⊓ A n = ⊥
    · rw [h0]; exact bot_le
    · let d : PO := ⟨_, h0⟩
      have hd : d ≤ p := PO.le_def.mpr inf_le_left
      have hm : sys.atomic.MemF d (natN n) (realN A) := natN_memF_realN_iff.mpr inf_le_right
      exact natN_memF_realN_iff.mp ((memF_congr_right (sys.atomic.eq_mono hd he)).mp hm)
  have hle : p.1 ≤ ⨅ n, (A n ⇔ B n) :=
    le_iInf fun n => le_inf (key (sys.atomic.eq_symm he) n) (key he n)
  rw [h] at hle
  exact p.2 (le_bot_iff.mp hle)

/-- The Cohen real at the node `cohen i`. -/
def cohenN (i : Dl) : sys.Name := realN (cohenBit i)

/-! ## The non-injections -/

theorem no_injection_of {K L : Type} {X : sys.Name} {o : Ordinal.{0}}
    (enc : L → Ordinal.{0}) (henc : ∀ a < o, ∃ l, enc l = a)
    (xs : K → sys.Name) (b : PO) (hxs : ∀ k, sys.atomic.MemF b (xs k) X)
    (hne : ∀ k k', k ≠ k' → ∀ c : PO, c ≤ b → ¬ sys.atomic.EqF c (xs k) (xs k'))
    (hcard : ∀ (v : K → L → RO PP) (c : RO PP), c ≠ ⊥ → (∀ k, c ≤ ⨆ l, v k l) →
      (∀ l k k', k ≠ k' → v k l ⊓ v k' l ⊓ c = ⊥) → False)
    (g : sys.Name) : ¬ sys.Forces ![g, X, ordN o] b (SetLanguage.injection 0 1 2) := by
  intro hg
  obtain ⟨h1, h2⟩ := injection_values enc henc hg xs hxs hne
  exact hcard _ b.1 b.2 h1 h2

theorem ordN_toOrd_ne {o : Ordinal.{0}} (k k' : o.ToType) (hkk' : k ≠ k') (c : PO) :
    ¬ sys.atomic.EqF c (ordN (toOrd k)) (ordN (toOrd k')) :=
  fun h => hkk' (toOrd_injective (eqF_ordN_iff.mp h))

/-- No injection of `ω₁` into `ω`. -/
theorem no_injection_ω1_ω (g : sys.Name) (b : PO) :
    ¬ sys.Forces ![g, ordN ω1o, omegaN] b (SetLanguage.injection 0 1 2) := by
  apply no_injection_of (K := ω1o.ToType) (L := ℕ) (fun n : ℕ => (n : Ordinal.{0}))
    (fun a ha => (Ordinal.lt_omega0.mp ha).imp fun n h => h.symm)
    (fun k => ordN (toOrd k)) b (fun k => memF_ordN_ordN_iff.mpr (toOrd_lt k))
    (fun k k' h c _ => ordN_toOrd_ne k k' h c)
  intro v c hc htot hinj
  refine omega1_values ?_ v hc htot hinj
  rw [← le_aleph0_iff_set_countable, mk_univ, mk_ω1]
  exact not_le.mpr (aleph0_lt_aleph_one)

/-- No injection of `θ` into `ω₁`. -/
theorem no_injection_θ_ω1 (g : sys.Name) (b : PO) :
    ¬ sys.Forces ![g, ordN θo, ordN ω1o] b (SetLanguage.injection 0 1 2) := by
  apply no_injection_of (K := θo.ToType) (L := ω1o.ToType) toOrd (fun a ha => exists_toOrd ha)
    (fun k => ordN (toOrd k)) b (fun k => memF_ordN_ordN_iff.mpr (toOrd_lt k))
    (fun k k' h c _ => ordN_toOrd_ne k k' h c)
  intro v c hc htot hinj
  have h := card_lt_of_values v hc htot hinj (by rw [mk_ω1]; exact aleph1_lt_θc)
  rw [mk_θ] at h
  exact lt_irrefl _ h

/-- The index of the Cohen node used for `ξ < θ`. -/
def cohenIdx (ξ : θo.ToType) : Dl := ({(ξ : Th)} : Set Th)

theorem cohenIdx_injective : Function.Injective cohenIdx :=
  fun a b h => Set.singleton_eq_singleton_iff.mp h

/-- No injection of `𝒫(ω)` into `θ`. -/
theorem no_injection_P_θ {P : sys.Name} {b : PO} (hP : PowF b P omegaN) (g : sys.Name) :
    ¬ sys.Forces ![g, P, ordN θo] b (SetLanguage.injection 0 1 2) := by
  apply no_injection_of (K := Dl) (L := θo.ToType) toOrd (fun a ha => exists_toOrd ha)
    cohenN b (fun k => (hP (cohenN k)).2 b le_rfl (realN_subset_omegaN _ b))
    (fun k k' hkk' c _ => not_eqF_realN (cohen_distinct hkk') c)
  intro v c hc htot hinj
  have h := card_le_of_values v hc htot hinj
  rw [mk_θ, mul_eq_self (aleph0_le_μc.trans CC.μc_lt_θc.le)] at h
  have h2 : θc < #Dl := by
    show θc < #(Set Th)
    rw [mk_set]
    have : #Th = θc := mk_θ
    rw [this]
    exact cantor θc
  exact absurd h (not_le.mpr h2)

/-! ## The injections -/

theorem forces_inj_ω_ω1 (p : PO) :
    sys.Forces ![gGraph (Ordinal.omega0.toZFSet) id, omegaN, ordN ω1o] p
      (SetLanguage.injection 0 1 2) :=
  forces_injection_gGraph (fun a ha => Ordinal.toZFSet_subset_toZFSet_iff.mpr omega0_le_ω1o ha)
    (fun _ _ _ _ h => h) p

theorem forces_inj_ω1_θ (p : PO) :
    sys.Forces ![gGraph ω1o.toZFSet id, ordN ω1o, ordN θo] p (SetLanguage.injection 0 1 2) :=
  forces_injection_gGraph (fun a ha => Ordinal.toZFSet_subset_toZFSet_iff.mpr ω1o_le_θo ha)
    (fun _ _ _ _ h => h) p

/-- `ξ ↦ c_{cohenIdx ξ}`. -/
def cohenGraph : sys.Name :=
  nGraph (fun ξ : ULift.{1} θo.ToType => ordN (toOrd ξ.down))
    (fun ξ => cohenN (cohenIdx ξ.down))

theorem forces_inj_θ_P {P : sys.Name} {p : PO} (hP : PowF p P omegaN) :
    sys.Forces ![cohenGraph, ordN θo, P] p (SetLanguage.injection 0 1 2) := by
  apply forces_injection_nGraph
  · intro i q _
    exact memF_ordN_ordN_iff.mpr (toOrd_lt _)
  · intro i q hq
    exact (powF_mono hq hP (cohenN _)).2 q le_rfl (realN_subset_omegaN _ q)
  · intro x q _ hx r hr
    obtain ⟨s, hs, a, ha, he⟩ := memF_ordN.mp hx r hr
    obtain ⟨ξ, rfl⟩ := exists_toOrd ha
    exact ⟨s, hs, ⟨ξ⟩, he⟩
  · intro i j q _ he
    have : i = j := ULift.ext (toOrd_injective (eqF_ordN_iff.mp he))
    subst this
    exact sys.atomic.eq_refl _ _
  · intro i j q _ he
    by_cases hij : i = j
    · subst hij
      exact sys.atomic.eq_refl _ _
    · exact absurd he (not_eqF_realN (cohen_distinct
        (fun h => hij (ULift.ext (cohenIdx_injective h)))) q)

end Cont

open Cont in
/-- `2^ℵ₀ > ℵ₂` is forced. -/
theorem forces_contGtAleph2 (p : PO) : sys.Forces Fin.elim0 p Sent.contGtAleph2 := by
  simp only [Sent.contGtAleph2, SymmetricSystem.Forces, ForcingQuotient.AtomicData.forceFormula_ex,
    ForcingQuotient.AtomicData.forceFormula_conj]
  intro q _
  refine ⟨q, le_rfl, omegaN, fun q1 _ => ?_⟩
  obtain ⟨r1, hr1, P, hP⟩ := exists_powF omegaN q1 q1 le_rfl
  refine ⟨r1, hr1, P, fun q2 hq2 => ⟨q2, le_rfl, ordN ω1o, fun q3 hq3 =>
    ⟨q3, le_rfl, ordN θo, ?_⟩⟩⟩
  have hP3 : PowF q3 P omegaN := powF_mono (hq3.trans hq2) hP
  refine ⟨(forces_isOmega_iff _ _ 0).mpr (sys.atomic.eq_refl _ _),
    (forces_powerOf_iff _ _ 1 0).mpr hP3, ?_, ?_, ?_⟩
  · exact forces_cardLt_of _ _ 0 2 _ (forces_inj_ω_ω1 q3)
      (fun g r _ => no_injection_ω1_ω g r)
  · exact forces_cardLt_of _ _ 2 3 _ (forces_inj_ω1_θ q3)
      (fun g r _ => no_injection_θ_ω1 g r)
  · exact forces_cardLt_of _ _ 3 1 _ (forces_inj_θ_P hP3)
      (fun g r hr => no_injection_P_θ (powF_mono hr hP3) g)

end

end OCA
