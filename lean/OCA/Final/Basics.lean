import OCA.Final.Toolkit

/-!
# Basic objects of the final model: `ω`, natural numbers, ordinals, ground graphs

* `ordN o`: the check name of the von Neumann ordinal `o`; `omegaN = ordN ω`, `natN k`;
* the formulas `empty`, `successor`, `inductive'`, `isOmega`: `isOmega w` is forced iff `w` is
  forced equal to `omegaN`;
* graphs of ground maps (`gGraph`), forced to be injections between check names when the map is
  injective.
-/

namespace OCA

namespace Fn

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames Tk
open OAI.PartitionConsistency.SetForcingNames.SymmetricSystem (Forces)

noncomputable section

/-! ## Unfolding lemmas for small formulas -/

theorem forces_empty {n} (v : Fin n → sys.Name) (p : PO) (a : Fin n) :
    sys.Forces v p (SetLanguage.empty a) ↔
      ∀ x : sys.Name, ∀ q, q ≤ p → ¬ sys.atomic.MemF q x (v a) := by
  simp only [SetLanguage.empty, SymmetricSystem.Forces,
    sys.atomic.forceFormula_rename sys.atomic_regular,
    sys.atomic.forceFormula_all sys.atomic_regular, sys.atomic.forceFormula_neg sys.atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_mem]
  rfl

/-- `MemF ∨ EqF`, densely: `x ∈ a ∪ {a}`. -/
def MemOrEq (p : PO) (x a : sys.Name) : Prop :=
  ∀ q, q ≤ p → ∃ r, r ≤ q ∧ (sys.atomic.MemF r x a ∨ sys.atomic.EqF r x a)

theorem forces_successor {n} (v : Fin n → sys.Name) (p : PO) (b a : Fin n) :
    sys.Forces v p (SetLanguage.successor b a) ↔
      ∀ x : sys.Name, (∀ q, q ≤ p → sys.atomic.MemF q x (v b) → MemOrEq q x (v a)) ∧
        (∀ q, q ≤ p → MemOrEq q x (v a) → sys.atomic.MemF q x (v b)) := by
  simp only [SetLanguage.successor, SymmetricSystem.Forces, Formula.iff,
    sys.atomic.forceFormula_rename sys.atomic_regular,
    sys.atomic.forceFormula_all sys.atomic_regular, sys.atomic.forceFormula_imp sys.atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_conj, ForcingQuotient.AtomicData.forceFormula_disj,
    ForcingQuotient.AtomicData.forceFormula_mem, ForcingQuotient.AtomicData.forceFormula_equal]
  rfl

/-- The semantic content of `successor t y` at `s`. -/
def SuccF (s : PO) (t y : sys.Name) : Prop :=
  ∀ x : sys.Name, (∀ q, q ≤ s → sys.atomic.MemF q x t → MemOrEq q x y) ∧
    (∀ q, q ≤ s → MemOrEq q x y → sys.atomic.MemF q x t)

/-- The semantic content of `inductive'`. -/
def IndF (p : PO) (z : sys.Name) : Prop :=
  (∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ e : sys.Name, sys.atomic.MemF r e z ∧
      ∀ x : sys.Name, ∀ s, s ≤ r → ¬ sys.atomic.MemF s x e) ∧
  (∀ y : sys.Name, ∀ q, q ≤ p → sys.atomic.MemF q y z →
    ∀ r, r ≤ q → ∃ s, s ≤ r ∧ ∃ t : sys.Name, sys.atomic.MemF s t z ∧ SuccF s t y)

theorem forces_inductive {n} (v : Fin n → sys.Name) (p : PO) (z : Fin n) :
    sys.Forces v p (Sent.inductive' z) ↔ IndF p (v z) := by
  simp only [Sent.inductive', IndF, SymmetricSystem.Forces,
    sys.atomic.forceFormula_rename sys.atomic_regular,
    sys.atomic.forceFormula_all sys.atomic_regular, sys.atomic.forceFormula_imp sys.atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_conj, ForcingQuotient.AtomicData.forceFormula_ex,
    ForcingQuotient.AtomicData.forceFormula_mem]
  simp only [forces_empty, forces_successor]
  rfl

/-! ## Congruence helpers -/

theorem memF_congr_left {p : PO} {x x' y : sys.Name} (h : sys.atomic.EqF p x x') :
    sys.atomic.MemF p x y ↔ sys.atomic.MemF p x' y :=
  sys.atomic.mem_congr h (sys.atomic.eq_refl p y)

theorem memF_congr_right {p : PO} {x y y' : sys.Name} (h : sys.atomic.EqF p y y') :
    sys.atomic.MemF p x y ↔ sys.atomic.MemF p x y' :=
  sys.atomic.mem_congr (sys.atomic.eq_refl p x) h

theorem memF_of_dense {p : PO} {x y : sys.Name}
    (h : ∀ q, q ≤ p → ∃ r, r ≤ q ∧ sys.atomic.MemF r x y) : sys.atomic.MemF p x y :=
  sys.atomic_regular.2 p x y h

theorem eqF_of_dense {p : PO} {x y : sys.Name}
    (h : ∀ q, q ≤ p → ∃ r, r ≤ q ∧ sys.atomic.EqF r x y) : sys.atomic.EqF p x y :=
  sys.atomic_regular.1 p x y h

/-! ## Ordinals -/

/-- The check name of the von Neumann ordinal `o`. -/
def ordN (o : Ordinal.{0}) : sys.Name := chk o.toZFSet

/-- `ω`. -/
def omegaN : sys.Name := ordN Ordinal.omega0

/-- The natural number `k`. -/
def natN (k : ℕ) : sys.Name := ordN k

theorem memF_ordN {o : Ordinal.{0}} {ν : sys.Name} {p : PO} :
    sys.atomic.MemF p ν (ordN o) ↔
      ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ a < o, sys.atomic.EqF r ν (ordN a) := by
  change sys.atomic.MemF p ν (SymmetricSystem.Name.check o.toZFSet) ↔ _
  rw [sys.mem_check]
  constructor
  · intro h q hq
    obtain ⟨r, hr, y, hy, he⟩ := h q hq
    obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
    exact ⟨r, hr, a, ha, he⟩
  · intro h q hq
    obtain ⟨r, hr, a, ha, he⟩ := h q hq
    exact ⟨r, hr, a.toZFSet, Ordinal.mem_toZFSet_iff.mpr ⟨a, ha, rfl⟩, he⟩

theorem eqF_ordN_iff {a b : Ordinal.{0}} {p : PO} :
    sys.atomic.EqF p (ordN a) (ordN b) ↔ a = b :=
  eqF_chk_iff.trans Ordinal.toZFSet_injective.eq_iff

theorem memF_ordN_ordN_iff {a b : Ordinal.{0}} {p : PO} :
    sys.atomic.MemF p (ordN a) (ordN b) ↔ a < b :=
  memF_chk_iff.trans Ordinal.toZFSet_mem_toZFSet_iff

theorem not_memF_ordN_zero (x : sys.Name) (p : PO) : ¬ sys.atomic.MemF p x (ordN 0) := by
  intro h
  obtain ⟨r, -, a, ha, -⟩ := memF_ordN.mp h p le_rfl
  exact (not_lt_bot (a := a)) (by simpa using ha)

theorem memF_omegaN {ν : sys.Name} {p : PO} :
    sys.atomic.MemF p ν omegaN ↔
      ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ k : ℕ, sys.atomic.EqF r ν (natN k) := by
  rw [omegaN, memF_ordN]
  constructor
  · intro h q hq
    obtain ⟨r, hr, a, ha, he⟩ := h q hq
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp ha
    exact ⟨r, hr, k, he⟩
  · intro h q hq
    obtain ⟨r, hr, k, he⟩ := h q hq
    exact ⟨r, hr, k, Ordinal.natCast_lt_omega0 k, he⟩

theorem natN_memF_omegaN (k : ℕ) (p : PO) : sys.atomic.MemF p (natN k) omegaN :=
  memF_ordN_ordN_iff.mpr (Ordinal.natCast_lt_omega0 k)

theorem natN_succ (k : ℕ) : natN (k + 1) = ordN (Order.succ (k : Ordinal.{0})) := by
  rw [natN, Nat.cast_add_one, Order.succ_eq_add_one]

/-- `MemOrEq` respects equality in the second argument. -/
theorem memOrEq_congr {p : PO} {x y y' : sys.Name} (h : sys.atomic.EqF p y y') :
    MemOrEq p x y ↔ MemOrEq p x y' := by
  constructor
  · intro hm q hq
    obtain ⟨r, hr, hm | he⟩ := hm q hq
    · exact ⟨r, hr, Or.inl ((memF_congr_right (sys.atomic.eq_mono (hr.trans hq) h)).mp hm)⟩
    · exact ⟨r, hr, Or.inr (sys.atomic.eq_trans he (sys.atomic.eq_mono (hr.trans hq) h))⟩
  · intro hm q hq
    obtain ⟨r, hr, hm | he⟩ := hm q hq
    · exact ⟨r, hr, Or.inl ((memF_congr_right (sys.atomic.eq_mono (hr.trans hq) h)).mpr hm)⟩
    · exact ⟨r, hr, Or.inr (sys.atomic.eq_trans he
        (sys.atomic.eq_symm (sys.atomic.eq_mono (hr.trans hq) h)))⟩

theorem memOrEq_mono {p q : PO} {x y : sys.Name} (h : q ≤ p) (hm : MemOrEq p x y) :
    MemOrEq q x y := fun r hr => hm r (hr.trans h)

/-- `succ a` is the successor of `a`. -/
theorem succF_ordN (a : Ordinal.{0}) (p : PO) : SuccF p (ordN (Order.succ a)) (ordN a) := by
  intro x
  constructor
  · intro q _ hx r hr
    obtain ⟨s, hs, b, hb, he⟩ := memF_ordN.mp hx r hr
    rcases (Order.lt_succ_iff.mp hb).lt_or_eq with hb | rfl
    · exact ⟨s, hs, Or.inl ((memF_congr_left he).mpr (memF_ordN_ordN_iff.mpr hb))⟩
    · exact ⟨s, hs, Or.inr he⟩
  · intro q _ hx
    apply memF_of_dense
    intro r hr
    obtain ⟨s, hs, hm | he⟩ := hx r hr
    · refine ⟨s, hs, memF_ordN.mpr fun t ht => ?_⟩
      obtain ⟨u, hu, b, hb, hbe⟩ := memF_ordN.mp hm t ht
      exact ⟨u, hu, b, hb.trans (Order.lt_succ a), hbe⟩
    · exact ⟨s, hs, (memF_congr_left he).mpr (memF_ordN_ordN_iff.mpr (Order.lt_succ a))⟩

theorem succF_congr {p : PO} {t t' y y' : sys.Name} (ht : sys.atomic.EqF p t t')
    (hy : sys.atomic.EqF p y y') (h : SuccF p t y) : SuccF p t' y' := by
  intro x
  constructor
  · intro q hq hx
    rw [← memOrEq_congr (sys.atomic.eq_mono hq hy)]
    exact (h x).1 q hq ((memF_congr_right (sys.atomic.eq_mono hq ht)).mpr hx)
  · intro q hq hx
    rw [← memOrEq_congr (sys.atomic.eq_mono hq hy)] at hx
    exact (memF_congr_right (sys.atomic.eq_mono hq ht)).mp ((h x).2 q hq hx)

/-- Two successors of the same set are equal. -/
theorem eqF_of_succF {p : PO} {t t' y : sys.Name} (h : SuccF p t y) (h' : SuccF p t' y) :
    sys.atomic.EqF p t t' := by
  apply sys.eq_of_same_members
  intro ν q hq
  exact ⟨fun hν => (h' ν).2 q hq ((h ν).1 q hq hν), fun hν => (h ν).2 q hq ((h' ν).1 q hq hν)⟩

/-- Two empty sets are equal. -/
theorem eqF_of_empty {p : PO} {e e' : sys.Name}
    (h : ∀ x : sys.Name, ∀ s, s ≤ p → ¬ sys.atomic.MemF s x e)
    (h' : ∀ x : sys.Name, ∀ s, s ≤ p → ¬ sys.atomic.MemF s x e') : sys.atomic.EqF p e e' := by
  apply sys.eq_of_same_members
  intro ν q hq
  exact ⟨fun hν => (h ν q hq hν).elim, fun hν => (h' ν q hq hν).elim⟩

/-! ## `ω` is the least inductive set -/

theorem indF_omegaN (p : PO) : IndF p omegaN := by
  constructor
  · intro q hq
    refine ⟨q, le_rfl, ordN 0, ?_, fun x s _ => not_memF_ordN_zero x s⟩
    exact memF_ordN_ordN_iff.mpr Ordinal.omega0_pos
  · intro y q _ hy r hr
    obtain ⟨s, hs, k, he⟩ := memF_omegaN.mp hy r hr
    refine ⟨s, hs, natN (k + 1), natN_memF_omegaN _ s, ?_⟩
    rw [natN_succ]
    exact succF_congr (sys.atomic.eq_refl _ _) (sys.atomic.eq_symm he) (succF_ordN _ s)

theorem indF_congr {p : PO} {z z' : sys.Name} (hz : sys.atomic.EqF p z z') (h : IndF p z) :
    IndF p z' := by
  constructor
  · intro q hq
    obtain ⟨r, hr, e, he, hemp⟩ := h.1 q hq
    exact ⟨r, hr, e, (memF_congr_right (sys.atomic.eq_mono (hr.trans hq) hz)).mp he, hemp⟩
  · intro y q hq hy r hr
    obtain ⟨s, hs, t, ht, hsucc⟩ := h.2 y q hq
      ((memF_congr_right (sys.atomic.eq_mono hq hz)).mpr hy) r hr
    exact ⟨s, hs, t, (memF_congr_right (sys.atomic.eq_mono (hs.trans (hr.trans hq)) hz)).mp ht,
      hsucc⟩

theorem indF_mono {p q : PO} {z : sys.Name} (hqp : q ≤ p) (h : IndF p z) : IndF q z :=
  ⟨fun r hr => h.1 r (hr.trans hqp), fun y r hr => h.2 y r (hr.trans hqp)⟩

theorem natN_memF_of_indF {q : PO} {z : sys.Name} (h : IndF q z) (k : ℕ) :
    sys.atomic.MemF q (natN k) z := by
  induction k with
  | zero =>
    apply memF_of_dense
    intro r hr
    obtain ⟨s, hs, e, he, hemp⟩ := h.1 r hr
    refine ⟨s, hs, (memF_congr_left ?_).mp he⟩
    exact eqF_of_empty hemp (fun x t _ => by simpa [natN] using not_memF_ordN_zero x t)
  | succ k ih =>
    apply memF_of_dense
    intro r hr
    obtain ⟨s, hs, t, ht, hsucc⟩ := h.2 (natN k) q le_rfl ih r hr
    refine ⟨s, hs, (memF_congr_left ?_).mp ht⟩
    rw [natN_succ]
    exact eqF_of_succF hsucc (succF_ordN _ s)

theorem omegaN_subset_of_indF {q : PO} {z : sys.Name} (h : IndF q z) :
    sys.SubsetF q omegaN z := by
  intro ν r hr hν
  apply memF_of_dense
  intro s hs
  obtain ⟨t, ht, k, he⟩ := memF_omegaN.mp hν s hs
  exact ⟨t, ht, (memF_congr_left he).mpr (natN_memF_of_indF (indF_mono (ht.trans (hs.trans hr)) h) k)⟩

theorem forces_isOmega_iff' {n} (v : Fin n → sys.Name) (p : PO) (w : Fin n) :
    sys.Forces v p (Sent.isOmega w) ↔
      IndF p (v w) ∧ ∀ z : sys.Name, ∀ q, q ≤ p → IndF q z → sys.SubsetF q (v w) z := by
  simp only [Sent.isOmega, SymmetricSystem.Forces,
    sys.atomic.forceFormula_rename sys.atomic_regular,
    sys.atomic.forceFormula_all sys.atomic_regular, sys.atomic.forceFormula_imp sys.atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_conj, forces_inductive, sys.forces_subset]
  rfl

/-- `isOmega w` is forced iff `w` is forced to be `ω`. -/
theorem forces_isOmega_iff {n} (v : Fin n → sys.Name) (p : PO) (w : Fin n) :
    sys.Forces v p (Sent.isOmega w) ↔ sys.atomic.EqF p (v w) omegaN := by
  rw [forces_isOmega_iff']
  constructor
  · rintro ⟨hind, hmin⟩
    apply sys.eq_of_same_members
    intro ν q hq
    exact ⟨fun hν => hmin omegaN p le_rfl (indF_omegaN p) ν q hq hν,
      fun hν => omegaN_subset_of_indF hind ν q hq hν⟩
  · intro he
    refine ⟨indF_congr (sys.atomic.eq_symm he) (indF_omegaN p), fun z q hq hz => ?_⟩
    exact (sys.subset_congr (sys.atomic.eq_symm (sys.atomic.eq_mono hq he))
      (sys.atomic.eq_refl q z)).mp (omegaN_subset_of_indF hz)

/-! ## Function graphs -/

/-- The semantic content of `functionOn f d`. -/
def FunF (p : PO) (f d : sys.Name) : Prop :=
  (∀ z : sys.Name, ∀ q, q ≤ p → sys.atomic.MemF q z f → ∀ q', q' ≤ q → ∃ r, r ≤ q' ∧
      ∃ a : sys.Name, ∀ q'', q'' ≤ r → ∃ r', r' ≤ q'' ∧ ∃ b : sys.Name,
        sys.atomic.MemF r' a d ∧ sys.atomic.EqF r' z (opair a b)) ∧
  (∀ x : sys.Name, ∀ q, q ≤ p → sys.atomic.MemF q x d → ∀ q', q' ≤ q → ∃ r, r ≤ q' ∧
      ∃ y : sys.Name, App r f x y ∧
        ∀ y' : sys.Name, ∀ q'', q'' ≤ r → App q'' f x y' → sys.atomic.EqF q'' y' y)

theorem forces_functionOn_iff {n} (v : Fin n → sys.Name) (p : PO) (f d : Fin n) :
    sys.Forces v p (SetLanguage.functionOn f d) ↔ FunF p (v f) (v d) := by
  simp only [SetLanguage.functionOn, SymmetricSystem.Forces,
    sys.atomic.forceFormula_rename sys.atomic_regular,
    sys.atomic.forceFormula_all sys.atomic_regular, sys.atomic.forceFormula_imp sys.atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_conj, ForcingQuotient.AtomicData.forceFormula_ex,
    ForcingQuotient.AtomicData.forceFormula_mem, ForcingQuotient.AtomicData.forceFormula_equal,
    forces_edge, forces_orderedPair]
  rfl

/-- Introduction rule for `functionOn` with single density witnesses. -/
theorem funF_intro {p : PO} {f d : sys.Name}
    (h1 : ∀ z : sys.Name, ∀ q, q ≤ p → sys.atomic.MemF q z f → ∀ r, r ≤ q → ∃ s, s ≤ r ∧
      ∃ a b : sys.Name, sys.atomic.MemF s a d ∧ sys.atomic.EqF s z (opair a b))
    (h2 : ∀ x : sys.Name, ∀ q, q ≤ p → sys.atomic.MemF q x d → ∀ r, r ≤ q → ∃ s, s ≤ r ∧
      ∃ y : sys.Name, App s f x y ∧
        ∀ y' : sys.Name, ∀ t, t ≤ s → App t f x y' → sys.atomic.EqF t y' y) :
    FunF p f d := by
  refine ⟨fun z q hq hz q' hq' => ?_, h2⟩
  obtain ⟨s, hs, a, b, ha, he⟩ := h1 z q hq hz q' hq'
  exact ⟨s, hs, a, fun q'' hq'' => ⟨q'', le_rfl, b, sys.atomic.mem_mono hq'' ha,
    sys.atomic.eq_mono hq'' he⟩⟩

/-- The graph of a ground map on the members of `A`. -/
def gGraph (A : ZFSet.{0}) (g : ZFSet.{0} → ZFSet.{0}) : sys.Name :=
  coll (fun x : A => opair (chk x.1) (chk (g x.1))) (fun _ _ => True)

theorem app_gGraph {A : ZFSet.{0}} {g : ZFSet.{0} → ZFSet.{0}} {p : PO} {x y : sys.Name} :
    App p (gGraph A g) x y ↔ ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ a ∈ A,
      sys.atomic.EqF r x (chk a) ∧ sys.atomic.EqF r y (chk (g a)) := by
  rw [app_iff_mem_opair, gGraph, mem_coll_of_down _ _ (fun _ _ _ h _ => h)]
  simp only [true_and, eq_opair_iff]
  constructor
  · intro h q hq
    obtain ⟨r, hr, i, h1, h2⟩ := h q hq
    exact ⟨r, hr, i.1, i.2, h1, h2⟩
  · intro h q hq
    obtain ⟨r, hr, a, ha, h1, h2⟩ := h q hq
    exact ⟨r, hr, ⟨a, ha⟩, h1, h2⟩

theorem memF_gGraph {A : ZFSet.{0}} {g : ZFSet.{0} → ZFSet.{0}} {p : PO} {z : sys.Name} :
    sys.atomic.MemF p z (gGraph A g) ↔ ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ a ∈ A,
      sys.atomic.EqF r z (opair (chk a) (chk (g a))) := by
  rw [gGraph, mem_coll_of_down _ _ (fun _ _ _ h _ => h)]
  simp only [true_and]
  constructor
  · intro h q hq
    obtain ⟨r, hr, i, h1⟩ := h q hq
    exact ⟨r, hr, i.1, i.2, h1⟩
  · intro h q hq
    obtain ⟨r, hr, a, ha, h1⟩ := h q hq
    exact ⟨r, hr, ⟨a, ha⟩, h1⟩

/-- The graph of an injective ground map from `A` to `B` is forced to be an injection. -/
theorem forces_injection_gGraph {A B : ZFSet.{0}} {g : ZFSet.{0} → ZFSet.{0}}
    (hg : ∀ a ∈ A, g a ∈ B) (hinj : ∀ a ∈ A, ∀ a' ∈ A, g a = g a' → a = a') (p : PO) :
    sys.Forces ![gGraph A g, chk A, chk B] p (SetLanguage.injection 0 1 2) := by
  have happ : ∀ {q : PO} {x y : sys.Name}, App q (gGraph A g) x y →
      ∀ r, r ≤ q → ∃ s, s ≤ r ∧ ∃ a ∈ A,
        sys.atomic.EqF s x (chk a) ∧ sys.atomic.EqF s y (chk (g a)) :=
    fun h => app_gGraph.mp h
  rw [forces_injection, forces_mapsTo]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  refine ⟨⟨(forces_functionOn_iff _ _ 0 1).mpr ?_, ?_⟩, ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    refine funF_intro (fun z q _ hz r hr => ?_) (fun x q _ hx r hr => ?_)
    · obtain ⟨s, hs, a, ha, he⟩ := memF_gGraph.mp hz r hr
      exact ⟨s, hs, chk a, chk (g a), memF_chk_iff.mpr ha, he⟩
    · obtain ⟨s, hs, a, ha, he⟩ := (sys.mem_check A x q).mp hx r hr
      refine ⟨s, hs, chk (g a), app_gGraph.mpr fun t ht =>
        ⟨t, le_rfl, a, ha, sys.atomic.eq_mono ht he, sys.atomic.eq_refl _ _⟩, ?_⟩
      intro y' t ht hy'
      apply eqF_of_dense
      intro t' ht'
      obtain ⟨u, hu, a', ha', h1, h2⟩ := happ hy' t' ht'
      have : a' = a := chk_eq_of_eqF a' a u (sys.atomic.eq_trans (sys.atomic.eq_symm h1)
        (sys.atomic.eq_mono (hu.trans (ht'.trans ht)) he))
      subst this
      exact ⟨u, hu, h2⟩
  · intro x y q _ _ r _ hxy
    apply memF_of_dense
    intro s hs
    obtain ⟨t, ht, a, ha, _, h2⟩ := happ hxy s hs
    exact ⟨t, ht, (memF_congr_left h2).mpr (memF_chk_iff.mpr (hg a ha))⟩
  · intro x y z q _ _ r _ _ s _ hxyz
    apply eqF_of_dense
    intro t ht
    obtain ⟨u, hu, a, ha, hx1, hz1⟩ := happ hxyz.1 t ht
    obtain ⟨u', hu', a', ha', hy1, hz2⟩ := happ (app_mono (hu.trans ht) hxyz.2) u le_rfl
    have hgg : g a' = g a := chk_eq_of_eqF _ _ u' (sys.atomic.eq_trans (sys.atomic.eq_symm hz2)
      (sys.atomic.eq_mono hu' hz1))
    have := hinj a' ha' a ha hgg
    subst this
    exact ⟨u', hu'.trans hu, sys.atomic.eq_trans (sys.atomic.eq_mono hu' hx1)
      (sys.atomic.eq_symm hy1)⟩

/-! ## Graphs of families of names -/

/-- The graph `{⟨xs i, ys i⟩ | i}` of a small family of pairs of names. -/
def nGraph {ι : Type 1} [Small.{0} ι] (xs ys : ι → sys.Name) : sys.Name :=
  coll (fun i => opair (xs i) (ys i)) (fun _ _ => True)

theorem memF_nGraph {ι : Type 1} [Small.{0} ι] {xs ys : ι → sys.Name} {p : PO} {z : sys.Name} :
    sys.atomic.MemF p z (nGraph xs ys) ↔
      ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ i, sys.atomic.EqF r z (opair (xs i) (ys i)) := by
  rw [nGraph, mem_coll_of_down _ _ (fun _ _ _ h _ => h)]
  simp only [true_and]

theorem app_nGraph {ι : Type 1} [Small.{0} ι] {xs ys : ι → sys.Name} {p : PO} {x y : sys.Name} :
    App p (nGraph xs ys) x y ↔ ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ i,
      sys.atomic.EqF r x (xs i) ∧ sys.atomic.EqF r y (ys i) := by
  rw [app_iff_mem_opair, memF_nGraph]
  simp only [eq_opair_iff]

/-- A graph of a family of pairs is forced to be an injection from `A` to `B` when every member
of `A` is some `xs i`, the family is functional and one-to-one, and `xs i ∈ A`, `ys i ∈ B`. -/
theorem forces_injection_nGraph {ι : Type 1} [Small.{0} ι] {xs ys : ι → sys.Name}
    {A B : sys.Name} {p : PO}
    (hx : ∀ i q, q ≤ p → sys.atomic.MemF q (xs i) A)
    (hy : ∀ i q, q ≤ p → sys.atomic.MemF q (ys i) B)
    (hdom : ∀ x : sys.Name, ∀ q, q ≤ p → sys.atomic.MemF q x A →
      ∀ r, r ≤ q → ∃ s, s ≤ r ∧ ∃ i, sys.atomic.EqF s x (xs i))
    (hfun : ∀ i j (q : PO), q ≤ p → sys.atomic.EqF q (xs i) (xs j) →
      sys.atomic.EqF q (ys i) (ys j))
    (hinj : ∀ i j (q : PO), q ≤ p → sys.atomic.EqF q (ys i) (ys j) →
      sys.atomic.EqF q (xs i) (xs j)) :
    sys.Forces ![nGraph xs ys, A, B] p (SetLanguage.injection 0 1 2) := by
  rw [forces_injection, forces_mapsTo]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  refine ⟨⟨(forces_functionOn_iff _ _ 0 1).mpr ?_, ?_⟩, ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    refine funF_intro (fun z q hq hz r hr => ?_) (fun x q hq hx r hr => ?_)
    · obtain ⟨s, hs, i, he⟩ := memF_nGraph.mp hz r hr
      exact ⟨s, hs, xs i, ys i, hx i s (hs.trans (hr.trans hq)), he⟩
    · obtain ⟨s, hs, i, he⟩ := hdom x q hq hx r hr
      refine ⟨s, hs, ys i, app_nGraph.mpr fun t ht =>
        ⟨t, le_rfl, i, sys.atomic.eq_mono ht he, sys.atomic.eq_refl _ _⟩, ?_⟩
      intro y' t ht hy'
      apply eqF_of_dense
      intro t' ht'
      obtain ⟨u, hu, j, h1, h2⟩ := app_nGraph.mp hy' t' ht'
      have hle : u ≤ p := hu.trans (ht'.trans (ht.trans (hs.trans (hr.trans hq))))
      have hij : sys.atomic.EqF u (xs j) (xs i) :=
        sys.atomic.eq_trans (sys.atomic.eq_symm h1) (sys.atomic.eq_mono (hu.trans (ht'.trans ht)) he)
      exact ⟨u, hu, sys.atomic.eq_trans h2 (hfun j i u hle hij)⟩
  · intro x y q hq _ r hr hxy
    apply memF_of_dense
    intro s hs
    obtain ⟨t, ht, i, _, h2⟩ := app_nGraph.mp hxy s hs
    exact ⟨t, ht, (memF_congr_left h2).mpr (hy i t (ht.trans (hs.trans (hr.trans hq))))⟩
  · intro x y z q hq _ r hr _ s hs hxyz
    apply eqF_of_dense
    intro t ht
    obtain ⟨u, hu, i, hx1, hz1⟩ := app_nGraph.mp hxyz.1 t ht
    obtain ⟨u', hu', j, hy1, hz2⟩ := app_nGraph.mp (app_mono (hu.trans ht) hxyz.2) u le_rfl
    have hle : u' ≤ p := hu'.trans (hu.trans (ht.trans (hs.trans (hr.trans hq))))
    have hji : sys.atomic.EqF u' (ys j) (ys i) :=
      sys.atomic.eq_trans (sys.atomic.eq_symm hz2) (sys.atomic.eq_mono hu' hz1)
    exact ⟨u', hu'.trans hu, sys.atomic.eq_trans (sys.atomic.eq_mono hu' hx1)
      (sys.atomic.eq_trans (sys.atomic.eq_symm (hinj j i u' hle hji)) (sys.atomic.eq_symm hy1))⟩

/-! ## Power sets, injections, cardinal comparison -/

/-- The semantic content of `powerOf P w`. -/
def PowF (p : PO) (P w : sys.Name) : Prop :=
  ∀ z : sys.Name, (∀ q, q ≤ p → sys.atomic.MemF q z P → sys.SubsetF q z w) ∧
    (∀ q, q ≤ p → sys.SubsetF q z w → sys.atomic.MemF q z P)

theorem forces_powerOf_iff {n} (v : Fin n → sys.Name) (p : PO) (P w : Fin n) :
    sys.Forces v p (Sent.powerOf P w) ↔ PowF p (v P) (v w) := by
  simp only [Sent.powerOf, SymmetricSystem.Forces, Formula.iff,
    sys.atomic.forceFormula_rename sys.atomic_regular,
    sys.atomic.forceFormula_all sys.atomic_regular, sys.atomic.forceFormula_imp sys.atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_conj, ForcingQuotient.AtomicData.forceFormula_mem,
    sys.forces_subset]
  rfl

theorem powF_mono {p q : PO} {P w : sys.Name} (h : q ≤ p) (hP : PowF p P w) : PowF q P w :=
  fun z => ⟨fun r hr => (hP z).1 r (hr.trans h), fun r hr => (hP z).2 r (hr.trans h)⟩

/-- Power sets exist (the power set axiom is forced). -/
theorem exists_powF (w : sys.Name) (p : PO) :
    ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ P : sys.Name, PowF r P w := by
  have h := sys.forces_powerSet p
  simp only [SetLanguage.powerSet, SymmetricSystem.Forces, Formula.iff,
    sys.atomic.forceFormula_all sys.atomic_regular, sys.atomic.forceFormula_imp sys.atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_conj, ForcingQuotient.AtomicData.forceFormula_ex,
    ForcingQuotient.AtomicData.forceFormula_mem, sys.forces_subset] at h
  exact h w

theorem forces_injects_iff {n} (v : Fin n → sys.Name) (p : PO) (a b : Fin n) :
    sys.Forces v p (Sent.injects a b) ↔
      ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ f : sys.Name,
        sys.Forces ![f, v a, v b] r (SetLanguage.injection 0 1 2) := by
  simp only [Sent.injects, SymmetricSystem.Forces,
    sys.atomic.forceFormula_rename sys.atomic_regular, ForcingQuotient.AtomicData.forceFormula_ex,
    forces_injection]
  rfl

theorem forces_cardLt_iff {n} (v : Fin n → sys.Name) (p : PO) (a b : Fin n) :
    sys.Forces v p (Sent.cardLt a b) ↔
      sys.Forces v p (Sent.injects a b) ∧ ∀ q, q ≤ p → ¬ sys.Forces v q (Sent.injects b a) := by
  simp only [Sent.cardLt, SymmetricSystem.Forces, ForcingQuotient.AtomicData.forceFormula_conj,
    sys.atomic.forceFormula_neg sys.atomic_regular]

/-- `|a| < |b|` from an injection and the absence of injections back. -/
theorem forces_cardLt_of {n} (v : Fin n → sys.Name) (p : PO) (a b : Fin n) (f : sys.Name)
    (hf : sys.Forces ![f, v a, v b] p (SetLanguage.injection 0 1 2))
    (hno : ∀ g : sys.Name, ∀ r, r ≤ p → ¬ sys.Forces ![g, v b, v a] r (SetLanguage.injection 0 1 2)) :
    sys.Forces v p (Sent.cardLt a b) := by
  rw [forces_cardLt_iff]
  simp only [forces_injects_iff]
  refine ⟨fun q hq => ⟨q, le_rfl, f, sys.atomic.forceFormula_mono hq hf⟩, fun q hq h => ?_⟩
  obtain ⟨r, hr, g, hg⟩ := h q le_rfl
  exact hno g r (hr.trans hq) hg

/-! ## Boolean values of application -/

/-- `⟦f(x) = y⟧`, i.e. `⟦⟨x, y⟩ ∈ f⟧`. -/
def appV (f x y : sys.Name) : RO PP := bval ![f, x, y] (SetLanguage.edge 0 1 2)

theorem app_iff_le_appV {p : PO} {f x y : sys.Name} : App p f x y ↔ p.1 ≤ appV f x y :=
  forces_iff_le_bval

/-- From an injection into `ordN o` (with an enumeration `enc` of `o`) and pairwise distinct
members `xs k` of its domain: the Boolean values `⟦g(xs k) = enc l⟧` are total and injective. -/
theorem injection_values {K L : Type} {X g : sys.Name} {o : Ordinal.{0}} {b : PO}
    (enc : L → Ordinal.{0}) (henc : ∀ a < o, ∃ l, enc l = a)
    (hg : sys.Forces ![g, X, ordN o] b (SetLanguage.injection 0 1 2))
    (xs : K → sys.Name) (hxs : ∀ k, sys.atomic.MemF b (xs k) X)
    (hne : ∀ k k', k ≠ k' → ∀ c : PO, c ≤ b → ¬ sys.atomic.EqF c (xs k) (xs k')) :
    (∀ k, b.1 ≤ ⨆ l, appV g (xs k) (ordN (enc l))) ∧
    (∀ l k k', k ≠ k' → appV g (xs k) (ordN (enc l)) ⊓ appV g (xs k') (ordN (enc l)) ⊓ b.1 = ⊥) := by
  have hm := injection_mapsTo hg
  constructor
  · intro k
    apply PO.le_of_dense
    intro c hc
    obtain ⟨s, hs, y, hy, happ⟩ := mapsTo_total hm hc (sys.atomic.mem_mono hc (hxs k)) c le_rfl
    obtain ⟨t, ht, a, ha, he⟩ := memF_ordN.mp hy s le_rfl
    obtain ⟨l, rfl⟩ := henc a ha
    refine ⟨t, ht.trans hs, le_trans ?_ (le_iSup _ l)⟩
    exact app_iff_le_appV.mp ((app_congr (sys.atomic.eq_refl _ _) (sys.atomic.eq_refl _ _) he).mp
      (app_mono ht happ))
  · intro l k k' hkk'
    by_contra hne0
    let d : PO := ⟨_, hne0⟩
    have hdb : d ≤ b := PO.le_def.mpr inf_le_right
    have h1 : App d g (xs k) (ordN (enc l)) :=
      app_iff_le_appV.mpr (le_trans inf_le_left inf_le_left)
    have h2 : App d g (xs k') (ordN (enc l)) :=
      app_iff_le_appV.mpr (le_trans inf_le_left inf_le_right)
    exact hne k k' hkk' d hdb (injection_one hg hdb (sys.atomic.mem_mono hdb (hxs k))
      (sys.atomic.mem_mono hdb (hxs k')) h1 h2)

end

end Fn

end OCA
