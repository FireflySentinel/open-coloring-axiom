import OCA.Final.System
import OCA.Final.Sentences

/-!
# Forcing the basic set-theoretic formulas in the final model

Characterisations of the forcing of the `SetLanguage` building blocks (pairs, ordered pairs,
function graphs, injections, choice functions) and of bounded quantifiers.  The lemmas on pairs,
graphs, `functionOn`, `mapsTo`, `injection` and `choiceOn` are taken from openai/math
(`lean/OAI/SetTheory/PartitionConsistency`, files `Models/OrbitNames.lean`,
`Forcing/ProductNames.lean`, `Models/TailGraphs.lean`, `Models/UniformNames.lean`,
`Forcing/RelationCalculus.lean`), specialised to the system `sys`.
-/

namespace OCA

namespace Tk

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames
open OAI.PartitionConsistency.SetForcingNames.SymmetricSystem (Forces)

noncomputable section

/-- The name for the Kuratowski pair. -/
def opair (σ τ : sys.Name) : sys.Name := (σ.pair σ).pair (σ.pair τ)

theorem mem_pair_left (p : PO) (σ τ : sys.Name) : sys.atomic.MemF p σ (σ.pair τ) :=
  (sys.mem_pair σ τ σ p).mpr (fun q _ => ⟨q,le_rfl,Or.inl (sys.atomic.eq_refl q σ)⟩)

theorem mem_pair_right (p : PO) (σ τ : sys.Name) : sys.atomic.MemF p τ (σ.pair τ) :=
  (sys.mem_pair σ τ τ p).mpr (fun q _ => ⟨q,le_rfl,Or.inr (sys.atomic.eq_refl q τ)⟩)

theorem eq_pair_congr {p : PO} {σ σ' τ τ' : sys.Name}
    (hσ : sys.atomic.EqF p σ σ') (hτ : sys.atomic.EqF p τ τ') :
    sys.atomic.EqF p (σ.pair τ) (σ'.pair τ') := by
  apply sys.eq_of_same_members
  intro ν q hqp
  rw [sys.mem_pair,sys.mem_pair]
  constructor
  · intro h r hrq
    obtain ⟨s,hsr,h | h⟩ := h r hrq
    · exact ⟨s,hsr,Or.inl (sys.atomic.eq_trans h (sys.atomic.eq_mono (hsr.trans (hrq.trans hqp)) hσ))⟩
    · exact ⟨s,hsr,Or.inr (sys.atomic.eq_trans h (sys.atomic.eq_mono (hsr.trans (hrq.trans hqp)) hτ))⟩
  · intro h r hrq
    obtain ⟨s,hsr,h | h⟩ := h r hrq
    · exact ⟨s,hsr,Or.inl (sys.atomic.eq_trans h
        (sys.atomic.eq_symm (sys.atomic.eq_mono (hsr.trans (hrq.trans hqp)) hσ)))⟩
    · exact ⟨s,hsr,Or.inr (sys.atomic.eq_trans h
        (sys.atomic.eq_symm (sys.atomic.eq_mono (hsr.trans (hrq.trans hqp)) hτ)))⟩

theorem mem_singleton (p : PO) (σ τ : sys.Name) :
    sys.atomic.MemF p σ (τ.pair τ) ↔ sys.atomic.EqF p σ τ := by
  rw [sys.mem_pair]
  constructor
  · intro h
    apply sys.atomic_regular.1
    intro q hqp
    obtain ⟨r,hrq,h | h⟩ := h q hqp <;> exact ⟨r,hrq,h⟩
  · intro h q hqp
    exact ⟨q,le_rfl,Or.inl (sys.atomic.eq_mono hqp h)⟩

theorem eq_pair_singleton {p : PO} {σ τ ν : sys.Name}
    (he : sys.atomic.EqF p (σ.pair τ) (ν.pair ν)) :
    sys.atomic.EqF p σ ν ∧ sys.atomic.EqF p τ ν := by
  constructor
  · exact (mem_singleton p σ ν).mp
      ((sys.atomic.mem_congr (sys.atomic.eq_refl p σ) he).mp (mem_pair_left p σ τ))
  · exact (mem_singleton p τ ν).mp
      ((sys.atomic.mem_congr (sys.atomic.eq_refl p τ) he).mp (mem_pair_right p σ τ))

/-- Cancellation for unordered pairs with a common first entry. -/
theorem eq_pair_cancel_left {p : PO} {σ τ ν : sys.Name}
    (he : sys.atomic.EqF p (σ.pair τ) (σ.pair ν)) : sys.atomic.EqF p τ ν := by
  apply sys.atomic_regular.1
  intro q hqp
  have hm := (sys.atomic.mem_congr (sys.atomic.eq_refl p τ) he).mp (mem_pair_right p σ τ)
  obtain ⟨r,hrq,h | h⟩ := (sys.mem_pair σ ν τ p).mp hm q hqp
  · have hs := eq_pair_congr (sys.atomic.eq_refl r σ) h
    have h' := sys.atomic.eq_trans (sys.atomic.eq_symm (sys.atomic.eq_mono (hrq.trans hqp) he)) hs
    exact ⟨r,hrq,sys.atomic.eq_trans h (sys.atomic.eq_symm (eq_pair_singleton h').2)⟩
  · exact ⟨r,hrq,h⟩

theorem eq_opair_congr {p : PO} {σ σ' τ τ' : sys.Name}
    (hσ : sys.atomic.EqF p σ σ') (hτ : sys.atomic.EqF p τ τ') :
    sys.atomic.EqF p (opair σ τ) (opair σ' τ') :=
  eq_pair_congr (eq_pair_congr hσ hσ) (eq_pair_congr hσ hτ)

/-- Injectivity of ordered-pair names is a forcing theorem, not an assumption
on the name quotient. -/
theorem eq_opair_iff {p : PO} {σ σ' τ τ' : sys.Name} :
    sys.atomic.EqF p (opair σ τ) (opair σ' τ') ↔
      sys.atomic.EqF p σ σ' ∧ sys.atomic.EqF p τ τ' := by
  constructor
  · intro he
    have hσ : sys.atomic.EqF p σ σ' := by
      apply sys.atomic_regular.1
      intro q hqp
      have hm := (sys.atomic.mem_congr (sys.atomic.eq_refl p (σ.pair σ)) he).mp
        (mem_pair_left p (σ.pair σ) (σ.pair τ))
      obtain ⟨r,hrq,h | h⟩ := (sys.mem_pair (σ'.pair σ') (σ'.pair τ') (σ.pair σ) p).mp hm q hqp
      · exact ⟨r,hrq,(eq_pair_singleton h).1⟩
      · exact ⟨r,hrq,sys.atomic.eq_symm (eq_pair_singleton (sys.atomic.eq_symm h)).1⟩
    refine ⟨hσ,?_⟩
    have h := sys.atomic.eq_trans (sys.atomic.eq_symm (eq_opair_congr hσ (sys.atomic.eq_refl p τ))) he
    have h' := eq_pair_cancel_left h
    exact eq_pair_cancel_left h'
  · rintro ⟨hσ,hτ⟩
    exact eq_opair_congr hσ hτ

/-- The pure first-order unordered-pair formula agrees with the canonical name. -/
theorem forces_unorderedPair {n} (v : Fin n → sys.Name) (p : PO) (a x y : Fin n) :
    sys.Forces v p (SetLanguage.unorderedPair a x y) ↔
      sys.atomic.EqF p (v a) ((v x).pair (v y)) := by
  simp only [SymmetricSystem.Forces,SetLanguage.unorderedPair,Formula.iff,
    sys.atomic.forceFormula_rename sys.atomic_regular,sys.atomic.forceFormula_all sys.atomic_regular,
    sys.atomic.forceFormula_imp sys.atomic_regular,ForcingQuotient.AtomicData.forceFormula_conj,
    ForcingQuotient.AtomicData.forceFormula_mem,ForcingQuotient.AtomicData.forceFormula_disj,
    ForcingQuotient.AtomicData.forceFormula_equal]
  constructor
  · intro h
    apply sys.eq_of_same_members
    intro ν q hqp
    rw [sys.mem_pair]
    exact ⟨(h ν).1 q hqp,(h ν).2 q hqp⟩
  · intro he ν
    constructor
    · intro q hqp hm
      exact (sys.mem_pair _ _ ν q).mp
        ((sys.atomic.mem_congr (sys.atomic.eq_refl q ν) (sys.atomic.eq_mono hqp he)).mp hm)
    · intro q hqp hm
      exact (sys.atomic.mem_congr (sys.atomic.eq_refl q ν) (sys.atomic.eq_mono hqp he)).mpr
        ((sys.mem_pair _ _ ν q).mpr hm)

/-- The pure first-order Kuratowski-pair formula agrees with the canonical name. -/
theorem forces_orderedPair {n} (v : Fin n → sys.Name) (p : PO) (a x y : Fin n) :
    sys.Forces v p (SetLanguage.orderedPair a x y) ↔
      sys.atomic.EqF p (v a) (opair (v x) (v y)) := by
  simp only [SymmetricSystem.Forces,SetLanguage.orderedPair,sys.atomic.forceFormula_rename sys.atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_ex,ForcingQuotient.AtomicData.forceFormula_conj,
    forces_unorderedPair]
  constructor
  · intro h
    apply sys.atomic_regular.1
    intro q hqp
    obtain ⟨r,hrq,A,h⟩ := h q hqp
    obtain ⟨s,hsr,B,hA,hB,hp⟩ := h r le_rfl
    exact ⟨s,hsr.trans hrq,sys.atomic.eq_trans hp (eq_pair_congr hA hB)⟩
  · intro h q hqp
    refine ⟨q,le_rfl,(v x).pair (v x),?_⟩
    intro r hrq
    exact ⟨r,le_rfl,(v x).pair (v y),sys.atomic.eq_refl _ _, sys.atomic.eq_refl _ _,
      sys.atomic.eq_mono (hrq.trans hqp) h⟩

/-- Application is the forcing of the literal internal ordered-pair graph
formula. It does not replace a set function by an external function. -/
def App (p : PO) (f x y : sys.Name) : Prop :=
  sys.Forces ![f,x,y] p (SetLanguage.edge 0 1 2)

theorem forces_edge {n} (v : Fin n → sys.Name) (p : PO) (f x y : Fin n) :
    sys.Forces v p (SetLanguage.edge f x y) ↔ App p (v f) (v x) (v y) := by
  simp only [App, SymmetricSystem.Forces, SetLanguage.edge, sys.atomic.forceFormula_rename sys.atomic_regular]
  have hv : v ∘ ![f,x,y] = ![v f,v x,v y] ∘ ![0,1,2] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]

theorem app_mono {p q : PO} {f x y : sys.Name} (h : q ≤ p) (ha : App p f x y) :
    App q f x y := sys.atomic.forceFormula_mono h ha

theorem app_congr {p : PO} {f f' x x' y y' : sys.Name}
    (hf : sys.atomic.EqF p f f') (hx : sys.atomic.EqF p x x') (hy : sys.atomic.EqF p y y') :
    App p f x y ↔ App p f' x' y' := by
  apply sys.atomic.forceFormula_tuple_congr
  intro i
  fin_cases i <;> assumption

/-- Internal application is literal membership of the Kuratowski-pair name. -/
theorem app_iff_mem_opair (p : PO) (f x y : sys.Name) :
    App p f x y ↔ sys.atomic.MemF p (opair x y) f := by
  simp only [App,SymmetricSystem.Forces,SetLanguage.edge,sys.atomic.forceFormula_rename sys.atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_ex,ForcingQuotient.AtomicData.forceFormula_conj,
    ForcingQuotient.AtomicData.forceFormula_mem,forces_orderedPair]
  constructor
  · intro h
    apply sys.atomic_regular.2
    intro q hqp
    obtain ⟨r,hrq,z,hm,he⟩ := h q hqp
    exact ⟨r,hrq,(sys.atomic.mem_congr he (sys.atomic.eq_refl r f)).mp hm⟩
  · intro h q hqp
    exact ⟨q,le_rfl,opair x y,sys.atomic.mem_mono hqp h,sys.atomic.eq_refl _ _⟩


/-- The totality/uniqueness conjunct of the internal set-function sentence. -/
theorem functionOn_total {n} (v : Fin n → sys.Name) (p : PO) (f d : Fin n)
    (hf : sys.Forces v p (SetLanguage.functionOn f d))
    (x : sys.Name) {q : PO} (hqp : q ≤ p) (hx : sys.atomic.MemF q x (v d)) :
    ∀ r, r ≤ q → ∃ s, s ≤ r ∧ ∃ y : sys.Name, App s (v f) x y ∧
      ∀ z : sys.Name, ∀ t, t ≤ s → App t (v f) x z → sys.atomic.EqF t z y := by
  simp only [SymmetricSystem.Forces,SetLanguage.functionOn,sys.atomic.forceFormula_rename sys.atomic_regular,
    sys.atomic.forceFormula_all sys.atomic_regular,sys.atomic.forceFormula_imp sys.atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_conj,ForcingQuotient.AtomicData.forceFormula_ex,
    ForcingQuotient.AtomicData.forceFormula_mem,ForcingQuotient.AtomicData.forceFormula_equal,
    forces_edge] at hf
  exact hf.2 x q hqp hx

/-- Forced single-valuedness, with three unrestricted HS names as arguments. -/
theorem functionOn_unique {n} (v : Fin n → sys.Name) (p : PO) (f d : Fin n)
    (hf : sys.Forces v p (SetLanguage.functionOn f d))
    (x y z : sys.Name) (hx : sys.atomic.MemF p x (v d))
    (hy : App p (v f) x y) (hz : App p (v f) x z) : sys.atomic.EqF p y z := by
  apply sys.atomic_regular.1 p y z
  intro q hqp
  obtain ⟨r,hrq,a,_,ha⟩ := functionOn_total v p f d hf x le_rfl hx q hqp
  exact ⟨r,hrq,sys.atomic.eq_trans (ha y r le_rfl (app_mono (hrq.trans hqp) hy))
    (sys.atomic.eq_symm (ha z r le_rfl (app_mono (hrq.trans hqp) hz)))⟩

theorem forces_nonempty {n} (v : Fin n → sys.Name) (p : PO) (a : Fin n) :
    sys.Forces v p (SetLanguage.nonempty a) ↔
      ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ x : sys.Name, sys.atomic.MemF r x (v a) := by
  simp only [SymmetricSystem.Forces,SetLanguage.nonempty,sys.atomic.forceFormula_rename sys.atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_ex,ForcingQuotient.AtomicData.forceFormula_mem]
  rfl

/-- Unpacking a choice function retains exactly the original graph formula. -/
theorem forces_choiceOn {n} (v : Fin n → sys.Name) (p : PO) (c a : Fin n) :
    sys.Forces v p (SetLanguage.choiceOn c a) ↔
      sys.Forces ![v c,v a] p (SetLanguage.functionOn 0 1) ∧
      ∀ x : sys.Name, ∀ q, q ≤ p → sys.atomic.MemF q x (v a) →
        ∀ r, r ≤ q → ∃ s, s ≤ r ∧ ∃ y : sys.Name,
          App s (v c) x y ∧ sys.atomic.MemF s y x := by
  simp only [SymmetricSystem.Forces,SetLanguage.choiceOn,sys.atomic.forceFormula_rename sys.atomic_regular,
    sys.atomic.forceFormula_all sys.atomic_regular,sys.atomic.forceFormula_imp sys.atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_conj,ForcingQuotient.AtomicData.forceFormula_ex,
    ForcingQuotient.AtomicData.forceFormula_mem,forces_edge]
  have hv : v ∘ ![c,a] = ![v c,v a] := by
    funext i
    fin_cases i <;> rfl
  simp [hv,Fin.snoc]


/-- Unpacking an internal map leaves its full set-function conjunct intact. -/
theorem forces_mapsTo {n} (v : Fin n → sys.Name) (p : PO) (f a b : Fin n) :
    sys.Forces v p (SetLanguage.mapsTo f a b) ↔
      sys.Forces ![v f,v a] p (SetLanguage.functionOn 0 1) ∧
      ∀ x y : sys.Name, ∀ q, q ≤ p → sys.atomic.MemF q x (v a) →
        ∀ r, r ≤ q → App r (v f) x y → sys.atomic.MemF r y (v b) := by
  simp only [SymmetricSystem.Forces,SetLanguage.mapsTo,sys.atomic.forceFormula_rename sys.atomic_regular,
    sys.atomic.forceFormula_all sys.atomic_regular,sys.atomic.forceFormula_imp sys.atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_conj,ForcingQuotient.AtomicData.forceFormula_mem,
    forces_edge]
  have hv : (v ∘ ![f,a,b]) ∘ ![0,1] = ![v f,v a] ∘ ![0,1] := by
    funext i
    fin_cases i <;> rfl
  simp only [SetLanguage.functionOn,sys.atomic.forceFormula_rename sys.atomic_regular,hv]
  rfl

/-- Unpacking the graph-surjection sentence keeps all witnesses internal. -/
theorem forces_surjection {n} (v : Fin n → sys.Name) (p : PO) (f a b : Fin n) :
    sys.Forces v p (SetLanguage.surjection f a b) ↔
      sys.Forces ![v f,v a,v b] p (SetLanguage.mapsTo 0 1 2) ∧
      ∀ y : sys.Name, ∀ q, q ≤ p → sys.atomic.MemF q y (v b) →
        ∀ r, r ≤ q → ∃ s, s ≤ r ∧ ∃ x : sys.Name,
          sys.atomic.MemF s x (v a) ∧ App s (v f) x y := by
  simp only [SymmetricSystem.Forces,SetLanguage.surjection,sys.atomic.forceFormula_rename sys.atomic_regular,
    sys.atomic.forceFormula_all sys.atomic_regular,sys.atomic.forceFormula_imp sys.atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_conj,ForcingQuotient.AtomicData.forceFormula_ex,
    ForcingQuotient.AtomicData.forceFormula_mem,forces_edge]
  have hv : (v ∘ ![f,a,b]) ∘ ![0,1,2] = ![v f,v a,v b] ∘ ![0,1,2] := by
    funext i
    fin_cases i <;> rfl
  simp only [SetLanguage.mapsTo,sys.atomic.forceFormula_rename sys.atomic_regular,hv]
  rfl

/-- The injection sentence, with its full maps-to conjunct retained. -/
theorem forces_injection {n} (v : Fin n → sys.Name) (p : PO) (f a b : Fin n) :
    sys.Forces v p (SetLanguage.injection f a b) ↔
      sys.Forces ![v f,v a,v b] p (SetLanguage.mapsTo 0 1 2) ∧
      ∀ x y z : sys.Name, ∀ q, q ≤ p → sys.atomic.MemF q x (v a) →
        ∀ r, r ≤ q → sys.atomic.MemF r y (v a) → ∀ s, s ≤ r →
          App s (v f) x z ∧ App s (v f) y z → sys.atomic.EqF s x y := by
  simp only [SymmetricSystem.Forces,SetLanguage.injection,sys.atomic.forceFormula_rename sys.atomic_regular,
    sys.atomic.forceFormula_all sys.atomic_regular,sys.atomic.forceFormula_imp sys.atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_conj,ForcingQuotient.AtomicData.forceFormula_mem,
    ForcingQuotient.AtomicData.forceFormula_equal,forces_edge]
  have hv : (v ∘ ![f,a,b]) ∘ ![0,1,2] = ![v f,v a,v b] ∘ ![0,1,2] := by
    funext i
    fin_cases i <;> rfl
  simp only [SetLanguage.mapsTo,sys.atomic.forceFormula_rename sys.atomic_regular,hv]
  rfl



/-- Convenient semantic consequences of the full internal function formulas. -/
theorem mapsTo_function {f X Y : sys.Name} {p : PO}
    (h : sys.Forces ![f,X,Y] p (SetLanguage.mapsTo 0 1 2)) :
    sys.Forces ![f,X] p (SetLanguage.functionOn 0 1) := (forces_mapsTo _ _ _ _ _).mp h |>.1

theorem mapsTo_value {f X Y x y : sys.Name} {p q : PO}
    (h : sys.Forces ![f,X,Y] p (SetLanguage.mapsTo 0 1 2)) (hq : q ≤ p)
    (hx : sys.atomic.MemF q x X) (hxy : App q f x y) : sys.atomic.MemF q y Y :=
  (forces_mapsTo _ _ _ _ _).mp h |>.2 x y q hq hx q le_rfl hxy

theorem mapsTo_total {f X Y x : sys.Name} {p q : PO}
    (h : sys.Forces ![f,X,Y] p (SetLanguage.mapsTo 0 1 2)) (hq : q ≤ p)
    (hx : sys.atomic.MemF q x X) :
    ∀ r, r ≤ q → ∃ s, s ≤ r ∧ ∃ y : sys.Name, sys.atomic.MemF s y Y ∧ App s f x y := by
  intro r hrq
  obtain ⟨s,hsr,y,hy,_⟩ := functionOn_total ![f,X] p 0 1 (mapsTo_function h) x hq hx r hrq
  exact ⟨s,hsr,y,mapsTo_value h (hsr.trans (hrq.trans hq))
    (sys.atomic.mem_mono (hsr.trans hrq) hx) hy,hy⟩

theorem mapsTo_unique {f X Y x y z : sys.Name} {p q : PO}
    (h : sys.Forces ![f,X,Y] p (SetLanguage.mapsTo 0 1 2)) (hq : q ≤ p)
    (hx : sys.atomic.MemF q x X) (hy : App q f x y) (hz : App q f x z) :
    sys.atomic.EqF q y z :=
  functionOn_unique ![f,X] q 0 1
    (sys.atomic.forceFormula_mono hq (mapsTo_function h)) x y z hx hy hz

theorem surjection_mapsTo {f X Y : sys.Name} {p : PO}
    (h : sys.Forces ![f,X,Y] p (SetLanguage.surjection 0 1 2)) :
    sys.Forces ![f,X,Y] p (SetLanguage.mapsTo 0 1 2) := (forces_surjection _ _ _ _ _).mp h |>.1

theorem surjection_onto {f X Y y : sys.Name} {p q : PO}
    (h : sys.Forces ![f,X,Y] p (SetLanguage.surjection 0 1 2)) (hq : q ≤ p)
    (hy : sys.atomic.MemF q y Y) :
    ∀ r, r ≤ q → ∃ s, s ≤ r ∧ ∃ x : sys.Name, sys.atomic.MemF s x X ∧ App s f x y :=
  (forces_surjection _ _ _ _ _).mp h |>.2 y q hq hy

theorem injection_mapsTo {f X Y : sys.Name} {p : PO}
    (h : sys.Forces ![f,X,Y] p (SetLanguage.injection 0 1 2)) :
    sys.Forces ![f,X,Y] p (SetLanguage.mapsTo 0 1 2) := (forces_injection _ _ _ _ _).mp h |>.1

theorem injection_one {f X Y x y z : sys.Name} {p q : PO}
    (h : sys.Forces ![f,X,Y] p (SetLanguage.injection 0 1 2)) (hq : q ≤ p)
    (hx : sys.atomic.MemF q x X) (hy : sys.atomic.MemF q y X)
    (hxz : App q f x z) (hyz : App q f y z) : sys.atomic.EqF q x y :=
  (forces_injection _ _ _ _ _).mp h |>.2 x y z q hq hx q le_rfl hy q le_rfl ⟨hxz,hyz⟩


/-! ## Bounded quantifiers -/

theorem forces_bAll {n} (v : Fin n → sys.Name) (p : PO) (a : Fin n) (φ : Formula (n + 1)) :
    sys.Forces v p (Sent.bAll a φ) ↔
      ∀ x : sys.Name, ∀ q, q ≤ p → sys.atomic.MemF q x (v a) → sys.Forces (Fin.snoc v x) q φ := by
  simp only [Sent.bAll, SymmetricSystem.Forces, sys.atomic.forceFormula_all sys.atomic_regular,
    sys.atomic.forceFormula_imp sys.atomic_regular, ForcingQuotient.AtomicData.forceFormula_mem,
    Fin.snoc_last, Fin.snoc_castSucc]

theorem forces_bEx {n} (v : Fin n → sys.Name) (p : PO) (a : Fin n) (φ : Formula (n + 1)) :
    sys.Forces v p (Sent.bEx a φ) ↔
      ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ x : sys.Name,
        sys.atomic.MemF r x (v a) ∧ sys.Forces (Fin.snoc v x) r φ := by
  simp only [Sent.bEx, SymmetricSystem.Forces, ForcingQuotient.AtomicData.forceFormula_ex,
    ForcingQuotient.AtomicData.forceFormula_conj, ForcingQuotient.AtomicData.forceFormula_mem,
    Fin.snoc_last, Fin.snoc_castSucc]

end

end Tk

end OCA
