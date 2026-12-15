import OCA.Construction.API
import OCA.Final.CohenAux
import OAI.SetTheory.PartitionConsistency.Forcing.SymmetricChoice
import OAI.SetTheory.PartitionConsistency.Forcing.EquivariantMixing

/-!
# The final model as an OAI symmetric system

The final forcing is `ℙ = C_θ * S_θ` (`PP`, a preorder of concrete pairs).  For the forcing
interpretation of pure `∈`-sentences we use the OAI set-forcing framework
(`OAI.PartitionConsistency.SetForcingNames`), applied to

* the partial order `PO` of nonzero elements of the regular open algebra `RO ℙ`, with largest
  element `⊤` (forcing with `PO` is forcing with `ℙ`: `c ↦ ι c` is dense), and
* the trivial group, with the filter of all subgroups: every name is hereditarily symmetric, so the
  symmetric extension is the full generic extension.

The conditions are coded injectively by von Neumann ordinals.

Main declarations: `PO`, `sys : SymmetricSystem PO Unit`, `forces_ZF`, the name constructor `coll`
(all names `f i` with every condition `c` satisfying `R i c`), and the absoluteness of check names.
-/

namespace OCA

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames

noncomputable section

/-- `ℙ` is nonempty (its largest condition is `(1, ∅)`). -/
theorem PP_nonempty : Nonempty PP := CohenAux.pp_nonempty

/-- The conditions of the final forcing: nonzero elements of `RO ℙ`. -/
abbrev PO : Type := {b : RO PP // b ≠ ⊥}

namespace PO

theorem top_ne_bot' : (⊤ : RO PP) ≠ ⊥ := by
  have := PP_nonempty
  exact top_ne_bot

instance : OrderTop PO where
  top := ⟨⊤, top_ne_bot'⟩
  le_top b := (le_top : b.1 ≤ ⊤)

@[simp] theorem top_val : (⊤ : PO).1 = ⊤ := rfl

theorem le_def {a b : PO} : a ≤ b ↔ a.1 ≤ b.1 := Iff.rfl

/-- The condition `ι c` of a condition of `ℙ`. -/
def of (c : PP) : PO := ⟨ι c, ι_ne_bot c⟩

/-- Below `b`, the value `v` is dense iff `b ≤ v`. -/
theorem le_of_dense {b : PO} {v : RO PP} (h : ∀ c : PO, c ≤ b → ∃ d : PO, d ≤ c ∧ d.1 ≤ v) :
    b.1 ≤ v := by
  by_contra hb
  have hne : b.1 ⊓ vᶜ ≠ ⊥ := by
    intro h0
    apply hb
    rw [← sdiff_eq, sdiff_eq_bot_iff] at h0
    exact h0
  obtain ⟨d, hdc, hdv⟩ := h ⟨b.1 ⊓ vᶜ, hne⟩ (PO.le_def.mpr inf_le_left)
  have hd : d.1 ≤ v ⊓ vᶜ := le_inf hdv (le_trans (le_def.mp hdc) inf_le_right)
  rw [inf_compl_eq_bot] at hd
  exact d.2 (le_bot_iff.mp hd)

theorem dense_iff {b : PO} {v : RO PP} :
    (∀ c : PO, c ≤ b → ∃ d : PO, d ≤ c ∧ d.1 ≤ v) ↔ b.1 ≤ v :=
  ⟨le_of_dense, fun h c hc => ⟨c, le_rfl, le_trans (le_def.mp hc) h⟩⟩

/-- A nonzero element below both. -/
theorem exists_le_of_inf_ne_bot {a : RO PP} {b : PO} (h : a ⊓ b.1 ≠ ⊥) :
    ∃ d : PO, d ≤ b ∧ d.1 ≤ a :=
  ⟨⟨a ⊓ b.1, h⟩, PO.le_def.mpr inf_le_right, inf_le_left⟩

end PO

/-! ## The coding of conditions and the system -/

/-- An injective code of the conditions by von Neumann ordinals. -/
def poCode (b : PO) : ZFSet.{0} :=
  (Ordinal.typein (WellOrderingRel (α := PO)) b).toZFSet

theorem poCode_injective : Function.Injective poCode :=
  Ordinal.toZFSet_injective.comp (Ordinal.typein_injective _)

/-- The trivial action of the trivial group on the coded conditions. -/
def poAction : ConditionAction.{0} Unit where
  conditions := ZFSet.range poCode
  perm := 1

/-- The coding of conditions. -/
def poCodeEquiv : PO ≃ poAction.conditions :=
  Equiv.ofBijective (fun b => ⟨poCode b, ZFSet.mem_range_self b⟩)
    ⟨fun a b h => poCode_injective (congrArg Subtype.val h), fun x => by
      obtain ⟨x, hx⟩ := x
      obtain ⟨b, rfl⟩ := ZFSet.mem_range.mp hx
      exact ⟨b, rfl⟩⟩

theorem poAction_perm (g : Unit) (x : poAction.conditions) : poAction.perm g x = x := rfl

/-- The final model: the full forcing extension by `PO`. -/
def sys : SymmetricSystem.{0} PO Unit where
  action := poAction
  codeEquiv := poCodeEquiv
  order g p q := by
    simp only [poAction_perm, Equiv.symm_apply_apply]
  filter := Set.univ
  normal := ⟨trivial, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ => trivial⟩

/-- Names of the final model. -/
abbrev Nm : Type 1 := sys.Name

theorem sys_move (g : Unit) (p : PO) : sys.move g p = p := by
  change poCodeEquiv.symm (poAction.perm g (poCodeEquiv p)) = p
  rw [poAction_perm, Equiv.symm_apply_apply]

/-- Every literal name is hereditarily symmetric. -/
theorem hs_univ (σ : sys.action.Name) : ConditionAction.Name.HS sys.filter σ := by
  induction σ using ConditionAction.Name.child_wellFounded.induction with
  | h σ ih =>
    exact ConditionAction.Name.hs_iff.mpr ⟨trivial, fun τ hτ => ih τ hτ⟩

/-- Full ZF in the final model. -/
theorem forces_ZF (p : PO) : ∀ φ ∈ SetLanguage.ZF, sys.Forces Fin.elim0 p φ :=
  sys.forces_ZF p

/-! ## Collected names -/

/-- The name whose entries are `(f i, c)` for all `c` with `R i c`. -/
def coll {ι : Type 1} [Small.{0} ι] (f : ι → Nm) (R : ι → PO → Prop) : Nm :=
  sys.collect f R ⊤ trivial (fun g _ i p hR => ⟨i, by rw [show g = 1 from rfl]; exact (@MulAction.one_smul _ _ _ SymmetricSystem.Name.instMulAction (f i)).symm, by rwa [sys_move]⟩)

theorem edge_coll {ι : Type 1} [Small.{0} ι] (f : ι → Nm) (R : ι → PO → Prop)
    (ν : Nm) (c : PO) :
    ZFSet.pair ν.raw (sys.code c) ∈ (coll f R).raw ↔ ∃ i, R i c ∧ f i = ν := by
  change ZFSet.pair ν.raw (sys.code c) ∈ sys.collectRaw f R ↔ _
  rw [sys.edge_collectRaw]
  constructor
  · rintro ⟨i, p, hR, hν, hc⟩
    obtain rfl := sys.code_injective hc
    exact ⟨i, hR, SymmetricSystem.Name.ext hν⟩
  · rintro ⟨i, hR, rfl⟩
    exact ⟨i, c, hR, rfl, rfl⟩

/-- Membership in a collected name. -/
theorem mem_coll {ι : Type 1} [Small.{0} ι] (f : ι → Nm) (R : ι → PO → Prop)
    (ν : Nm) (p : PO) :
    sys.atomic.MemF p ν (coll f R) ↔
      ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ i a, R i a ∧ r ≤ a ∧ sys.atomic.EqF r ν (f i) := by
  constructor
  · intro hm q hqp
    obtain ⟨r, hrq, τ, a, he, hra, heq⟩ := sys.mem_iff.mp hm q hqp
    obtain ⟨i, hR, rfl⟩ := (edge_coll f R τ a).mp he
    exact ⟨r, hrq, i, a, hR, hra, heq⟩
  · intro h
    apply sys.mem_iff.mpr
    intro q hqp
    obtain ⟨r, hrq, i, a, hR, hra, heq⟩ := h q hqp
    exact ⟨r, hrq, f i, a, (edge_coll f R (f i) a).mpr ⟨i, hR, rfl⟩, hra, heq⟩

/-- Members of a collected name with downward closed activation: the value of membership. -/
theorem mem_coll_of_down {ι : Type 1} [Small.{0} ι] (f : ι → Nm) (R : ι → PO → Prop)
    (hR : ∀ i a b, R i a → b ≤ a → R i b) (ν : Nm) (p : PO) :
    sys.atomic.MemF p ν (coll f R) ↔
      ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ i, R i r ∧ sys.atomic.EqF r ν (f i) := by
  rw [mem_coll]
  constructor
  · intro h q hqp
    obtain ⟨r, hrq, i, a, hRa, hra, heq⟩ := h q hqp
    exact ⟨r, hrq, i, hR i a r hRa hra, heq⟩
  · intro h q hqp
    obtain ⟨r, hrq, i, hRi, heq⟩ := h q hqp
    exact ⟨r, hrq, i, r, hRi, le_rfl, heq⟩

/-! ## Check names -/

/-- The check name of a ground set. -/
abbrev chk (x : ZFSet.{0}) : Nm := SymmetricSystem.Name.check (S := sys) x

/-- Forced equality of check names is equality. -/
theorem chk_eq_of_eqF (x : ZFSet.{0}) : ∀ (y : ZFSet.{0}) (p : PO),
    sys.atomic.EqF p (chk x) (chk y) → x = y := by
  induction x using ZFSet.inductionOn with
  | h x ih =>
  intro y p h
  have h' := AtomicForcing.eq_iff.mp h
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    have hm : sys.atomic.MemF p (chk z) (chk y) :=
      h'.1 (chk z).raw ⊤ (edge_checkName_iff.mpr ⟨z, hz, rfl, rfl⟩) p le_rfl le_top
    obtain ⟨r, -, w, hw, heq⟩ := (sys.mem_check y (chk z) p).mp hm p le_rfl
    rw [ih z hz w r heq]
    exact hw
  · intro hz
    have hm : sys.atomic.MemF p (chk z) (chk x) :=
      h'.2 (chk z).raw ⊤ (edge_checkName_iff.mpr ⟨z, hz, rfl, rfl⟩) p le_rfl le_top
    obtain ⟨r, -, w, hw, heq⟩ := (sys.mem_check x (chk z) p).mp hm p le_rfl
    exact (ih w hw z r (sys.atomic.eq_symm heq)) ▸ hw

theorem eqF_chk_iff {x y : ZFSet.{0}} {p : PO} :
    sys.atomic.EqF p (chk x) (chk y) ↔ x = y :=
  ⟨chk_eq_of_eqF x y p, fun h => h ▸ sys.atomic.eq_refl p (chk x)⟩

/-- Forced membership of check names is membership. -/
theorem memF_chk_iff {x y : ZFSet.{0}} {p : PO} :
    sys.atomic.MemF p (chk x) (chk y) ↔ x ∈ y := by
  constructor
  · intro h
    obtain ⟨r, -, w, hw, heq⟩ := (sys.mem_check y (chk x) p).mp h p le_rfl
    exact (chk_eq_of_eqF x w r heq) ▸ hw
  · intro h
    exact sys.check_mem_of_mem h p

/-! ## Boolean values of formulas -/

/-- The Boolean value in `RO ℙ` of a formula at a tuple of names. -/
def bval {n} (v : Fin n → Nm) (φ : Formula n) : RO PP :=
  ⨆ (b : PO) (_ : sys.Forces v b φ), b.1

/-- Forcing is being below the Boolean value. -/
theorem forces_iff_le_bval {n} {v : Fin n → Nm} {φ : Formula n} {b : PO} :
    sys.Forces v b φ ↔ b.1 ≤ bval v φ := by
  constructor
  · intro h
    exact le_iSup₂_of_le (f := fun (b : PO) (_ : sys.Forces v b φ) => b.1) b h le_rfl
  · intro h
    apply sys.atomic.forceFormula_of_dense sys.atomic_regular
    intro c hc
    have hne : c.1 ⊓ bval v φ ≠ ⊥ := by
      rw [inf_eq_left.mpr (le_trans (PO.le_def.mp hc) h)]
      exact c.2
    rw [bval, inf_iSup_eq] at hne
    obtain ⟨d, hd⟩ := not_forall.mp (fun h' => hne (iSup_eq_bot.mpr h'))
    rw [inf_iSup_eq] at hd
    obtain ⟨hdφ, hd'⟩ := not_forall.mp (fun h' => hd (iSup_eq_bot.mpr h'))
    refine ⟨⟨c.1 ⊓ d.1, hd'⟩, PO.le_def.mpr inf_le_left, ?_⟩
    exact sys.atomic.forceFormula_mono (show (⟨c.1 ⊓ d.1, hd'⟩ : PO) ≤ d from PO.le_def.mpr inf_le_right) hdφ

/-! ## Inequalities in `RO ℙ` through conditions -/

/-- `a ≤ b` in `RO ℙ` iff every condition below `a` is below `b`. -/
theorem ro_le_of_forall {a b : RO PP} (h : ∀ d : PO, d.1 ≤ a → d.1 ≤ b) : a ≤ b := by
  by_contra hab
  have hne : a ⊓ bᶜ ≠ ⊥ := by
    intro h0
    apply hab
    rw [← sdiff_eq, sdiff_eq_bot_iff] at h0
    exact h0
  have hd := h ⟨_, hne⟩ inf_le_left
  have : a ⊓ bᶜ ≤ b ⊓ bᶜ := le_inf hd inf_le_right
  rw [inf_compl_eq_bot] at this
  exact hne (le_bot_iff.mp this)

theorem le_compl_iff_forall {p : PO} {v : RO PP} : p.1 ≤ vᶜ ↔ ∀ q : PO, q ≤ p → ¬ q.1 ≤ v := by
  constructor
  · intro h q hq hv
    have : q.1 ≤ v ⊓ vᶜ := le_inf hv (le_trans (PO.le_def.mp hq) h)
    rw [inf_compl_eq_bot] at this
    exact q.2 (le_bot_iff.mp this)
  · intro h
    rw [le_compl_iff_disjoint_right, disjoint_iff]
    by_contra hne
    exact h ⟨_, hne⟩ (PO.le_def.mpr inf_le_left) inf_le_right

theorem le_iSup_iff_dense {ι : Sort*} {p : PO} {f : ι → RO PP} :
    p.1 ≤ ⨆ i, f i ↔ ∀ q : PO, q ≤ p → ∃ r : PO, r ≤ q ∧ ∃ i, r.1 ≤ f i := by
  constructor
  · intro h q hq
    have hne : q.1 ⊓ ⨆ i, f i ≠ ⊥ := by
      rw [inf_eq_left.mpr (le_trans (PO.le_def.mp hq) h)]
      exact q.2
    rw [inf_iSup_eq] at hne
    obtain ⟨i, hi⟩ := not_forall.mp (fun h' => hne (iSup_eq_bot.mpr h'))
    exact ⟨⟨_, hi⟩, PO.le_def.mpr inf_le_left, i, inf_le_right⟩
  · intro h
    apply PO.le_of_dense
    intro c hc
    obtain ⟨r, hr, i, hi⟩ := h c hc
    exact ⟨r, hr, le_trans hi (le_iSup f i)⟩

theorem le_sup_dense {p : PO} {a b : RO PP} (h : p.1 ≤ a ⊔ b) :
    ∀ q : PO, q ≤ p → ∃ r : PO, r ≤ q ∧ (r.1 ≤ a ∨ r.1 ≤ b) := by
  intro q hq
  have hne : q.1 ⊓ (a ⊔ b) ≠ ⊥ := by
    rw [inf_eq_left.mpr (le_trans (PO.le_def.mp hq) h)]
    exact q.2
  rw [inf_sup_left] at hne
  by_cases ha : q.1 ⊓ a = ⊥
  · rw [ha, bot_sup_eq] at hne
    exact ⟨⟨_, hne⟩, PO.le_def.mpr inf_le_left, Or.inr inf_le_right⟩
  · exact ⟨⟨_, ha⟩, PO.le_def.mpr inf_le_left, Or.inl inf_le_right⟩

end

end OCA
